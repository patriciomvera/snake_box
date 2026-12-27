import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29104 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918820095219302428) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 981894682009878600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 104465953628222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 936836693758705690) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 106507) (lf 1008916276754251848) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 8412616117599299239990) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573325) (lf 6494019600652427411464) (lf 123709085573325) (lf 123709085573325)) (node (lf 140204243271870) (lf 972886382303821862) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812111379) (lf 139646432968728) (lf 1812111379) (lf 1812111379)) (node (lf 16711622839) (lf 1026930672914726976) (lf 16711622839) (lf 16711622839)) (node (lf 15101272277) (lf 8781316788803793485836) (lf 15101272277) (lf 15101272277)) (node (lf 3244331) (lf 972888583474593862) (lf 3244331) (lf 3244331))) (node (node (lf 10805813403) (lf 7822239236948668891180) (lf 10805813403) (lf 10805813403)) (node (lf 55531042021443) (lf 9150666036628746534988) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 972868788909555732) (lf 15369789635) (lf 15369789635)) (lf 3391845))) (node (node (node (lf 1335431) (lf 12080734272) (lf 1335431) (lf 1335431)) (node (lf 12416491657) (lf 981901279079645268) (lf 12416491657) (lf 12416491657)) (node (lf 44535388921925) (lf 720657313366704136) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 747687708834709540) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 14630838362) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686383) (lf 9150566945342316298294) (lf 16174686383) (lf 16174686383)) (node (lf 8265082710607389065360) (lf 891813890416492552) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3383707) (lf 972888581998198832) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670547) (lf 98966516006940) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532077) (lf 1117018059967332416) (lf 1532077) (lf 1532077)) (node (lf 1558295504352788506) (lf 118757994364940) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277119) (lf 130856380121192) (lf 3277119) (lf 3277119))) (node (node (lf 12819112095) (lf 8855392013067104190508) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 9150666041026793046100) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369535652) (lf 972885281584218132) (lf 15369535652) (lf 15369535652)) (lf 3457393))) (node (node (node (lf 2483200005) (lf 139650057461886) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 15033860192) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 972859992011096072) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 104465953980478) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (node (lf 6863008549520194945170) (lf 954865381221597242) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531287650685304852) (lf 8191237149027105013768) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293455) (lf 936859785516154954) (lf 3293455) (lf 3293455))) (node (node (lf 10671546515) (lf 8265042150715703230492) (lf 10671546515) (lf 10671546515)) (node (lf 105015911309471) (lf 8855419050058031251528) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195679) (lf 972886380558991372) (lf 123710025195679) (lf 123710025195679)) (lf 3293515)) (node (node (lf 1335331) (lf 900819993112412214) (lf 1335331) (lf 1335331)) (node (lf 1468216364241534982) (lf 9371972933313251541088) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131407411765419) (lf 972862191973908502) (lf 131407411765419) (lf 131407411765419)) (lf 3441021))) (node (node (node (lf 188423) (lf 12483354682) (lf 188423) (lf 188423)) (node (lf 11611234445) (lf 1144046258828066928) (lf 11611234445) (lf 11611234445)) (node (lf 14966972619) (lf 882793497022201864) (lf 14966972619) (lf 14966972619)) (node (lf 16712122584) (lf 936857584882286662) (lf 16712122584) (lf 16712122584))) (node (node (lf 3288473609) (lf 123157382692888) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 9371900854828492554298) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054487) (lf 5534689831825006821388) (lf 14967054487) (lf 14967054487)) (node (lf 3326235) (lf 972891881472655422) (lf 3326235) (lf 3326235))) (node (node (lf 120409073885339) (lf 136349911810076) (lf 120409073885339) (lf 120409073885339)) (node (lf 1597507) (lf 9372026963314640552008) (lf 1597507) (lf 1597507)) (node (lf 23623114846) (lf 747685509006147604) (lf 23623114846) (lf 23623114846)) (lf 3359067)) (node (node (lf 10773348923200854310916) (lf 12483723322) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125765) (lf 136355548954736) (lf 119310502125765) (lf 119310502125765)) (node (lf 140203907735787) (lf 7674701301061115166742) (lf 140203907735787) (lf 140203907735787)) (lf 9060220952)))) (node (node (node (node (lf 155659) (lf 10469212171) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 1080973873812209736) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509478091) (lf 5682227753418909384712) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657386792661942320) (lf 891813891624452122) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1155211) (lf 1117002668079775816) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 9371846809433940754486) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353743) (lf 7453250292487068925960) (lf 132506252353743) (lf 132506252353743)) (node (lf 3187075) (lf 7305766430581369323562) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 1053962166686400536) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1117002666804314176) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711950553) (lf 972859992279531532) (lf 16711950553) (lf 16711950553)) (node (lf 3522861) (lf 999917877820375110) (lf 3522861) (lf 3522861))) (node (node (lf 10805813389) (lf 9150422824656682041388) (lf 10805813389) (lf 10805813389)) (node (lf 55531042086981) (lf 125358553464916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1053967672365564066) (lf 7674638249566820237332) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 3309929))) (node (node (node (lf 1597579) (lf 116560313278548) (lf 1597579) (lf 1597579)) (node (lf 96768164659336) (lf 1053958873117704276) (lf 96768164659336) (lf 96768164659336)) (node (lf 1495239061920104516) (lf 7453151213295266594824) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 891803996422455334) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 1117012563684425818) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 8855464076158700388406) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6107603027) (lf 101164197412872) (lf 6107603027) (lf 6107603027)) (node (lf 3260681) (lf 118760007991358) (lf 3260681) (lf 3260681))) (node (node (lf 810733704834072708) (lf 1008905283047260188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1417373) (lf 17046683712) (lf 1417373) (lf 1417373)) (node (lf 122060489244826) (lf 7453250294686092181516) (lf 122060489244826) (lf 122060489244826)) (lf 3440961)) (node (node (lf 14966579355) (lf 9150566939844758159404) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 8855446081551400173658) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642313) (lf 891794097059708948) (lf 66528037642313) (lf 66528037642313)) (lf 3375481))) (node (node (node (lf 10000343173) (lf 12214919222) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695816810634) (lf 15302295652) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 6493947543058389352456) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 122058140024926) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695883) (lf 1117021359777448042) (lf 1695883) (lf 1695883)) (node (lf 12148170901) (lf 12482773050) (lf 12148170901) (lf 12148170901)) (node (lf 117112149942421) (lf 7674737322161552801800) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162391) (lf 122060287705182) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 8855355975473992138780) (lf 13745439023113) (lf 13745439023113)) (node (lf 140200551833775) (lf 8855446071655795523656) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862863) (lf 972891878117212172) (lf 140202833862863) (lf 140202833862863)) (lf 3457357)) (node (node (lf 11208532131) (lf 1008906384169500726) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 9150666047623862812768) (lf 1646665) (lf 1646665)) (node (lf 130857655943338) (lf 101165808402454) (lf 130857655943338) (lf 130857655943338)) (lf 3359103))) (node (node (node (lf 1237127) (lf 1080966174479351866) (lf 1237127) (lf 1237127)) (node (lf 792728653582860428) (lf 8264979114614571089974) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 87970057879560) (lf 16040845519) (lf 16040845519)) (node (lf 3113076) (lf 114359947558992) (lf 3113076) (lf 3113076))) (node (node (lf 10805715085) (lf 131953475846168) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 9150593969139103825978) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005383) (lf 6124985642184786214924) (lf 14967005383) (lf 14967005383)) (node (lf 3490077) (lf 118760007335998) (lf 3490077) (lf 3490077))) (node (node (lf 6862900449933387776138) (lf 9372062967922403770396) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13356277955) (lf 9150539935839179931724) (lf 13356277955) (lf 13356277955)) (node (lf 123710025179345) (lf 855771900063236116) (lf 123710025179345) (lf 123710025179345)) (lf 3490139)) (node (node (lf 125905692565667) (lf 109963242963008) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013061) (lf 9372063014101892137072) (lf 119311039013061) (lf 119311039013061)) (node (lf 140203907735727) (lf 891795196571336726) (lf 140203907735727) (lf 140203907735727)) (lf 116557292929048)))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 548899) (lf 548899)) (node (lf 11879637157) (lf 981896881033134156) (lf 11879637157) (lf 11879637157)) (node (lf 129207314800843) (lf 6272523563778688778248) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175186096) (lf 7674728324857902694426) (lf 16175186096) (lf 16175186096))) (node (node (lf 1155085) (lf 1053954472319729740) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 8265096208204882935862) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 7010555456314998652936) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260675) (lf 7674737340853250474026) (lf 3260675) (lf 3260675))) (node (node (lf 14161207443) (lf 17046683672) (lf 14161207443) (lf 14161207443)) (node (lf 12819325107) (lf 1008922871206674496) (lf 12819325107) (lf 12819325107)) (node (lf 136903762026697) (lf 747685508469276684) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309873) (lf 936859780147445834) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 8265042159511796252716) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 9371972926716181774420) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604255219359170596) (lf 936849887495585812) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3457387))) (node (node (node (lf 7158066364012550996100) (lf 1474695) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 1008926175378800730) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082829) (lf 666607518621007880) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 855777398426681386) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 1117015862219309152) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 131953610063926) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 7674701293364533772296) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 909834889216999492) (lf 3195149) (lf 3195149))) (node (node (lf 7822230220957683957892) (lf 1116991674104348700) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356244527) (lf 112163608428616) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826911) (lf 882806691430170636) (lf 1826911) (lf 1826911)) (lf 3342661)) (node (node (lf 123705863954589) (lf 8855464070661142249516) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 131956025983066) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925227) (lf 936830093333495828) (lf 1925227) (lf 1925227)) (lf 3473785))) (node (node (node (lf 11074117765) (lf 1144014370239397942) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131685) (lf 1144039661758300260) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 7674539163777948139528) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 936853186835775550) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 98967589584920) (lf 1433759) (lf 1433759)) (node (lf 101716973625493) (lf 8855337977568157040698) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 7674755336560062316552) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293463) (lf 7674728344649111994430) (lf 3293463) (lf 3293463))) (node (node (lf 50031738724379) (lf 8634058096983858167836) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019321196298398) (lf 9150611991234194735176) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 14967070879) (lf 1071975467966119948) (lf 14967070879) (lf 14967070879)) (lf 3293521)) (node (node (lf 11476983971) (lf 1116992775226589238) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 139653278580836) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574827) (lf 118757994446870) (lf 69826572574827) (lf 69826572574827)) (lf 3539327))) (node (node (node (lf 9739988966106397196292) (lf 125353654517824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228259887) (lf 900819985864589366) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 6494001586253917896712) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884563640414) (lf 792723701350400036) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456905) (lf 100059853537304) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322663) (lf 9371972912422530613306) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716375) (lf 7010429357724455305228) (lf 16577716375) (lf 16577716375)) (node (lf 3162407) (lf 972886384317087812) (lf 3162407) (lf 3162407))) (node (node (lf 8043618172539877081226) (lf 954862088592457772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13624729795) (lf 8634103159368411021388) (lf 13624729795) (lf 13624729795)) (node (lf 123709958062288) (lf 936836693356052500) (lf 123709958062288) (lf 123709958062288)) (lf 3375457)) (node (node (lf 15369347237) (lf 123157382692928) (lf 15369347237) (lf 15369347237)) (node (lf 936859236700815496) (lf 104464343015486) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1144046262788374702) (lf 1071975468637208598) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1105944)))) (node (node (node (node (lf 1204357) (lf 1053936880133685292) (lf 1204357) (lf 1204357)) (node (lf 11879637129) (lf 1053954475071193164) (lf 11879637129) (lf 11879637129)) (node (lf 8634058124478226456714) (lf 7674476113383164837896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 958563) (lf 972891879056736282) (lf 958563) (lf 958563))) (node (node (lf 81000833945388945089052676) (lf 1080980468130512980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62126769446957) (lf 9371900852629469298742) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085524113) (lf 972874285662470152) (lf 123709085524113) (lf 123709085524113)) (node (lf 3416479) (lf 1071950177185366058) (lf 3416479) (lf 3416479))) (node (node (lf 1220629) (lf 7379472334386467536924) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 14630469696) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 882793497290637324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3440955) (lf 1071975472529522768) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 8412634126500250615852) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 139652204838996) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369781444) (lf 7674701299961603538964) (lf 15369781444) (lf 15369781444)) (lf 3285391))) (node (node (node (lf 2483101701) (lf 136351522545784) (lf 2483101701) (lf 2483101701)) (node (lf 129204361732267) (lf 1080983769416859738) (lf 129204361732267) (lf 129204361732267)) (node (lf 936861435992506508) (lf 7231799291609604079624) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 891809493980594224) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 9150666024534118629430) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 7305793433487435923464) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 909835988728627270) (lf 3162383) (lf 3162383))) (node (node (lf 10256524826167014998022) (lf 9150422815860589019164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823350956063) (lf 116561655005256) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357382577569822) (lf 118759604977676) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3260743)) (node (node (lf 123156108132508) (lf 9150638997438796218412) (lf 123156108132508) (lf 123156108132508)) (node (lf 12027628456416746422278) (lf 9372063002007264231514) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545428901930) (lf 1071975468502990868) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3219847))) (node (node (node (lf 13221798021) (lf 954865384912748602) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458404) (lf 17047126142) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027448519) (lf 765699906710355976) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583272) (lf 891820489096872004) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187857) (lf 12080119832) (lf 1187857) (lf 1187857)) (node (lf 34638307680295) (lf 9150503897146556252218) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564352199) (lf 8191291192222633558024) (lf 14564352199) (lf 14564352199)) (node (lf 3522841) (lf 7674737351848366751806) (lf 3522841) (lf 3522841))) (node (node (lf 87421711769747) (lf 125354795368476) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028272) (lf 139651399532616) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 720660612706942996) (lf 17114587295) (lf 17114587295)) (lf 3424597)) (node (node (lf 15235113123) (lf 954865387664212026) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 9372026978707803340900) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143666798638) (lf 6494019608349008805910) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 12080701464))) (node (node (node (lf 13490004101) (lf 136348770959424) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 12214337590) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 7674593206973476683784) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140204310388959) (lf 891802893152731172) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14027202705) (lf 1053944574500093976) (lf 14027202705) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 9150666026733141884986) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568621060246) (lf 7674512144379207122956) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3309863) (lf 8191291225207982391364) (lf 3309863) (lf 3309863))) (node (node (lf 156132597514252) (lf 1053941280394788908) (lf 156132597514252) (lf 156132597514252)) (node (lf 15235375299) (lf 131955086458956) (lf 15235375299) (lf 15235375299)) (node (lf 123709555343520) (lf 6493992585651732906004) (lf 123709555343520) (lf 123709555343520)) (lf 3490145)) (node (node (lf 125905692565637) (lf 136351522422848) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 792727000757698602) (lf 1663051) (lf 1663051)) (node (lf 1144045712696787118) (lf 855771900465889306) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 774704907143184412))))) (node (node (node (node (node (lf 155653) (lf 981870490002604060) (lf 155653) (lf 155653)) (node (lf 1324083581831888902) (lf 1008916279774150728) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 99740291233317385855918090) (lf 1071961172771455038) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454063665) (lf 118757994479642) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 221195) (lf 13422878792) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 109963377180726) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 7010528434717234380808) (lf 132505178595533) (lf 132505178595533)) (node (lf 140204243140798) (lf 891803992664358950) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1812127763) (lf 1117002666804314136) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 13422362688) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 6051207673089068548108) (lf 14564368585) (lf 14564368585)) (node (lf 3260715) (lf 972891882009526342) (lf 3260715) (lf 3260715))) (node (node (lf 10537361557) (lf 8855256905078282829868) (lf 10537361557) (lf 10537361557)) (node (lf 46734412161093) (lf 9372062994310682837068) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 6494019607249497178132) (lf 15369789603) (lf 15369789603)) (lf 3424613))) (node (node (node (lf 1597575) (lf 109963243479112) (lf 1597575) (lf 1597575)) (node (lf 12416589961) (lf 1008922876843917396) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921869) (lf 828743704423596040) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 891802896910827556) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 14630871130) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686381) (lf 8412724203990356328502) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 909828288926007304) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3178761) (lf 972891880533131312) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 900818891990171676) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532061) (lf 1144039658134208576) (lf 1532061) (lf 1532061)) (node (lf 122610245066955) (lf 87970326315020) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 14966595743) (lf 9150539918246993887276) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 9372026969911710318676) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 7674737328758622568468) (lf 66528037642341) (lf 66528037642341)) (lf 3482023))) (node (node (node (lf 4630683653) (lf 837769595577647158) (lf 4630683653) (lf 4630683653)) (node (lf 129205167022243) (lf 1053965470187470944) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 675614717875765256) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 108864000491590) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 16644137080) (lf 1695889) (lf 1695889)) (node (lf 12416622771) (lf 981886979388473402) (lf 12416622771) (lf 12416622771)) (node (lf 12544308434414017740820) (lf 882780300735184904) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326223) (lf 118760813297738) (lf 3326223) (lf 3326223))) (node (node (lf 12282159251) (lf 109961632350236) (lf 12282159251) (lf 12282159251)) (node (lf 140200551866551) (lf 9150566955237920948296) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321423) (lf 891789699013197836) (lf 15101321423) (lf 15101321423)) (lf 3342667)) (node (node (lf 2617548835) (lf 918834391621926966) (lf 2617548835) (lf 2617548835)) (node (lf 13490512067) (lf 128657893703776) (lf 13490512067) (lf 13490512067)) (node (lf 129207851638955) (lf 738678309885607958) (lf 129207851638955) (lf 129207851638955)) (lf 3473789))) (node (node (node (lf 319495) (lf 12482723851) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 1144050656874578040) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 891800696276959240) (lf 16040714443) (lf 16040714443)) (node (lf 16712122552) (lf 118760544665670) (lf 16712122552) (lf 16712122552))) (node (node (lf 5435957257) (lf 125356405981208) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957911) (lf 119859250413626) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577667271) (lf 5682263784414951669772) (lf 16577667271) (lf 16577667271)) (node (lf 3375389) (lf 8191291221909447508030) (lf 3375389) (lf 3375389))) (node (node (lf 120407194820755) (lf 139648446742556) (lf 120407194820755) (lf 120407194820755)) (node (lf 4765294659) (lf 9372062992111659581512) (lf 4765294659) (lf 4765294659)) (node (lf 193520556818512) (lf 765699907515662356) (lf 193520556818512) (lf 193520556818512)) (lf 3391835)) (node (node (lf 1315106069256880132) (lf 1080966177230815290) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 110514274869385) (lf 139654083887216) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192090831) (lf 972881983183503382) (lf 132507192090831) (lf 132507192090831)) (lf 9328656408)))) (node (node (node (node (lf 286731) (lf 10470121500) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 1117002670831239240) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 720652915320127496) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792259289136) (lf 118759605092378) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1269899) (lf 1144024265575612488) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 8412634131997808754742) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 7674611221371986198536) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 7453340383171314171946) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1117012562409111576) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1144024264971190336) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16711885001) (lf 720660612170072076) (lf 16711885001) (lf 16711885001)) (node (lf 3178801) (lf 118760544206918) (lf 3178801) (lf 3178801))) (node (node (lf 10537312397) (lf 900814488306450476) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 8634103163766457532500) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 972874286467776532) (lf 1876069) (lf 1876069)) (lf 3342697))) (node (node (node (lf 1335443) (lf 119858848129114) (lf 1335443) (lf 1335443)) (node (lf 101166211170440) (lf 1080980470881976404) (lf 101166211170440) (lf 101166211170440)) (node (lf 1495239061920104460) (lf 7674512142180183867400) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13651122103079349665842) (lf 936839992696242214) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046286980976582794) (lf 1026943869671735392) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1466419) (lf 9150611981338590085174) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 7231979435594699227144) (lf 1745107) (lf 1745107)) (node (lf 3293449) (lf 104465953521726) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 1026919681556774940) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102266662387868) (lf 1117021358502264896) (lf 102266662387868) (lf 102266662387868)) (node (lf 122060489179290) (lf 765688909446594572) (lf 122060489179290) (lf 122060489179290)) (lf 3506497)) (node (node (lf 12819095703) (lf 8412724198492798189612) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 125358956118106) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361844068098148) (lf 972888580119150612) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3408249))) (node (node (node (lf 11074084997) (lf 12214951990) (lf 11074084997) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 1053967669210726500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 828747002958528520) (lf 5302214727) (lf 5302214727)) (node (lf 2040055) (lf 12349341800) (lf 2040055) (lf 2040055))) (node (node (lf 1302663) (lf 1117024658312331376) (lf 1302663) (lf 1302663)) (node (lf 99517816152213) (lf 1116994970222854202) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307415701) (lf 972886380290555912) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211543) (lf 14497022056) (lf 3211543) (lf 3211543))) (node (node (lf 153933305790484) (lf 9150503880653881835548) (lf 153933305790484) (lf 153933305790484)) (node (lf 140200551833759) (lf 9150593976835685220424) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862815) (lf 8781587004781436207116) (lf 140202833862815) (lf 140202833862815)) (lf 3490125)) (node (node (lf 11476967587) (lf 1026920782679015478) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 9372063005305799114848) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207784521898) (lf 855771900197453846) (lf 129207784521898) (lf 129207784521898)) (lf 3383707))) (node (node (node (lf 1368199) (lf 1116994971498381370) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 8412553067204515938358) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 6272631650169745866760) (lf 1712209) (lf 1712209)) (node (lf 2089087) (lf 14496825448) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 136351522422808) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 125356808634426) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005335) (lf 6272559594774731063308) (lf 14967005335) (lf 14967005335)) (node (lf 3522845) (lf 1071975471321563198) (lf 3522845) (lf 3522845))) (node (node (lf 8043492070650799079562) (lf 819754099771097132) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13624713411) (lf 9150566957436944203852) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179297) (lf 882793497827508244) (lf 123710025179297) (lf 123710025179297)) (lf 3277151)) (node (node (lf 125906229436579) (lf 112162266251328) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455598217) (lf 666609718516678668) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485263) (lf 972891878788300822) (lf 140203773485263) (lf 140203773485263)) (lf 119855827861528)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764098019508268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508069) (lf 1008918478797406284) (lf 12416508069) (lf 12416508069)) (node (lf 129207314768067) (lf 6493884492663606050824) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507124760752) (lf 882790196339834906) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 42333143932933) (lf 1117004867103031372) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040583343) (lf 116560447045686) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 7305703361494888349704) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293443) (lf 891806191687614506) (lf 3293443) (lf 3293443))) (node (node (lf 12013756563) (lf 1117021358502264856) (lf 12013756563) (lf 12013756563)) (node (lf 12819325099) (lf 14227767360) (lf 12819325099) (lf 12819325099)) (node (lf 1117015867454554312) (lf 765699906978791436) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3359031) (lf 999917878088810570) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 8412616112101741101100) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 128657088397396) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604253569890156580) (lf 118759605043220) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539307))) (node (node (node (lf 1089541) (lf 1474571) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1026940573888315482) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 720658412878348296) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 891806195445710890) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 15301927012) (lf 253963) (lf 253963)) (node (lf 12148170915) (lf 136351656640566) (lf 12148170915) (lf 12148170915)) (node (lf 1794259) (lf 972881982243979272) (lf 1794259) (lf 1794259)) (node (lf 3244301) (lf 936856486981271620) (lf 3244301) (lf 3244301))) (node (node (lf 954862087519248516) (lf 1144013271868620828) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356244511) (lf 8855355999663247949896) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825498701915) (lf 891813890684928012) (lf 69825498701915) (lf 69825498701915)) (lf 3162439)) (node (node (lf 123705863938193) (lf 9150611975841031946284) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 136354072559706) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 8781587009179482718228) (lf 61030076604459) (lf 61030076604459)) (lf 3506553))) (node (node (node (lf 13221601413) (lf 102263910039610) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 15704948842) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 972862191034384392) (lf 7449731143) (lf 7449731143)) (node (lf 2023607) (lf 118760007794750) (lf 2023607) (lf 2023607))) (node (node (lf 1695903) (lf 1116987273641295896) (lf 1695903) (lf 1695903)) (node (lf 12148056213) (lf 9150485882748046737466) (lf 12148056213) (lf 12148056213)) (node (lf 117112082825364) (lf 972888579313844232) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326231) (lf 972885284402790462) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 8412724189696705167388) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019321196232862) (lf 128656283091016) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 140202699612367) (lf 7674521155976508391444) (lf 140202699612367) (lf 140202699612367)) (lf 3342673)) (node (node (lf 12013854883) (lf 1144014372990861366) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 8855491123045232099428) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856929871) (lf 87970997403670) (lf 62129856929871) (lf 62129856929871)) (lf 9059893259))) (node (node (node (lf 9740205138888510980100) (lf 1105984) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 954863182198341686) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395921) (lf 7231871349203642138632) (lf 53331750395921) (lf 53331750395921)) (node (lf 1720444884563640382) (lf 7674701308757696561188) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940553) (lf 1116992771199516696) (lf 14026940553) (lf 14026940553)) (node (lf 7010591510958326464662) (lf 131953878499386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 7231790286609372577804) (lf 16577519767) (lf 16577519767)) (node (lf 3211559) (lf 891820485338775620) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 1008905284121002028) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 123709958062240) (lf 118757994430484) (lf 123709958062240) (lf 123709958062240)) (lf 3408225)) (node (node (lf 12148056197) (lf 125356405981248) (lf 12148056197) (lf 12148056197)) (node (lf 972888033719779464) (lf 108862389526598) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080995317913600174) (lf 747685509408800794) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 131950724382744)))) (node (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 1335429) (lf 1335429)) (node (lf 12416508041) (lf 1080976072835465292) (lf 12416508041) (lf 12416508041)) (node (lf 8634058123378647646346) (lf 972854494452875272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 958547) (lf 936833391868379162) (lf 958547) (lf 958547))) (node (node (lf 81000834017446539126980612) (lf 1117009264881107028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 8412697182392592056374) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178546321) (lf 8781442887394336833544) (lf 132505178546321) (lf 132505178546321)) (node (lf 3449251) (lf 7674737344151785357360) (lf 3449251) (lf 3449251))) (node (node (lf 46731190542357) (lf 9150359765465805717532) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 1117012562409111616) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 891800696545394700) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3473723) (lf 999913473465630800) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 112161729380396) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 8855491114249139077204) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369781412) (lf 972881983049285652) (lf 15369781412) (lf 15369781412)) (lf 3309935))) (node (node (node (lf 4630585349) (lf 136351522578552) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 1117012566435889242) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260748) (lf 7305586267904576503816) (lf 114362968260748) (lf 114362968260748)) (node (lf 991349) (lf 909823892490108976) (lf 991349) (lf 991349))) (node (node (lf 1187979) (lf 15704612970) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 9372026953419035902006) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 7453367386077380771848) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 936857586492899398) (lf 3211535) (lf 3211535))) (node (node (lf 10256632912558071889926) (lf 900805692213428252) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 69823216705591) (lf 8855392028460266979400) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 972881982512414732) (lf 15101321435) (lf 15101321435)) (lf 3293511)) (node (node (lf 1008894837821505680) (lf 9372062976718496792620) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12027628456416746422278) (lf 125359358771296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630361895557480490) (lf 999880488116797460) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 981886982677020730) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510458380) (lf 1117021362528911466) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966989007) (lf 792721504474628104) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 936856485370658884) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1140957193) (lf 109963242962968) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 8412670162993851039802) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352151) (lf 936823496263729160) (lf 14564352151) (lf 14564352151)) (node (lf 3195163) (lf 891817186803892286) (lf 3195163) (lf 3195163))) (node (node (lf 120407194837147) (lf 9150611967044938924060) (lf 120407194837147) (lf 120407194837147)) (node (lf 21475369022) (lf 8855491107652069310536) (lf 21475369022) (lf 21475369022)) (node (lf 9371954918371161129118) (lf 7674539170375017906196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3473749)) (node (node (lf 8338730055520019054755) (lf 981886985428484154) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 9372063007504822370404) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567638062) (lf 855785094336987158) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 12080734232))) (node (node (node (lf 13490069641) (lf 139647305891904) (lf 13490069641) (lf 13490069641)) (node (lf 4228243495) (lf 1080963973643763766) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 972868788104249352) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140204310388927) (lf 118759605190694) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7674638256168252833928) (lf 1116994970222805016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651826838) (lf 9372062984415078187066) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004269683425430) (lf 972858892767887372) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3326247) (lf 936856481612562500) (lf 3326247) (lf 3326247))) (node (node (lf 1279038238836817932) (lf 1116991675178090540) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8338874188302428700867) (lf 136353133035596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 828752501322055700) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 125906229436549) (lf 139650057355328) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979623499) (lf 855777395541000234) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 882793498230161434) (lf 1974385) (lf 1974385)) (lf 98966516588572))))) (node (node (node (node (node (lf 286725) (lf 1026906486276390940) (lf 286725) (lf 286725)) (node (lf 1324087979878400006) (lf 1026930678283665480) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99740291233317385788735498) (lf 5460866824533992112136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662138960) (lf 87971265839130) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 352267) (lf 13422911560) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 8855337975369133785142) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 7231889363602151653384) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203706269886) (lf 792726999885283370) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10134659219) (lf 1117004865827602456) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475188) (lf 1053952271081603136) (lf 136351858475188) (lf 136351858475188)) (node (lf 16711885013) (lf 6272568601973985820684) (lf 16711885013) (lf 16711885013)) (node (lf 3309867) (lf 8191291226307494019142) (lf 3309867) (lf 3309867))) (node (node (lf 10537361549) (lf 9150404810258172526636) (lf 10537361549) (lf 10537361549)) (node (lf 55530505183301) (lf 123159530176596) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442819) (lf 7674611227969055965204) (lf 15772442819) (lf 15772442819)) (lf 3457381))) (node (node (node (lf 1204363) (lf 112162266767436) (lf 1204363) (lf 1204363)) (node (lf 828759099600830600) (lf 1026937275353432148) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 7010429355525432049672) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 118758262964260) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 1053962168901124186) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030833297) (lf 123157516910646) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855446076609906933904) (lf 936849886690279432) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3211529) (lf 118759067811888) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 954862087518715932) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482925) (lf 16107044928) (lf 1482925) (lf 1482925)) (node (lf 122610245001371) (lf 738667311682322444) (lf 122610245001371) (lf 122610245001371)) (lf 3375425)) (node (node (lf 10671579287) (lf 9371900847131911159852) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 9372062998708729348180) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129454227529) (lf 972886381095862292) (lf 62129454227529) (lf 62129454227529)) (lf 3359091))) (node (node (node (lf 4630814725) (lf 100064886784054) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 1117015864970772576) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 720660611901636616) (lf 5436465223) (lf 5436465223)) (node (lf 8121147447) (lf 114361558630480) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 17046757502) (lf 1302667) (lf 1302667)) (node (lf 101716973740181) (lf 1008908577555349562) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531287650685190164) (lf 8781532959386884407304) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3195157) (lf 118761215950928) (lf 3195157) (lf 3195157))) (node (node (lf 12282224791) (lf 9150485866255372320796) (lf 12282224791) (lf 12282224791)) (node (lf 140200551866543) (lf 8412724213885960978504) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603743) (lf 7674755338759085572108) (lf 17114603743) (lf 17114603743)) (lf 3375437)) (node (node (lf 2885984291) (lf 954863188640956470) (lf 2885984291) (lf 2885984291)) (node (lf 13893165251) (lf 136354475212896) (lf 13893165251) (lf 13893165251)) (node (lf 130857656139978) (lf 747685509140365334) (lf 130857656139978) (lf 130857656139978)) (lf 3506557))) (node (node (node (lf 581639) (lf 12483387450) (lf 581639) (lf 581639)) (node (lf 11879686285) (lf 7379535399074901999670) (lf 11879686285) (lf 11879686285)) (node (lf 14966972615) (lf 936836692550746120) (lf 14966972615) (lf 14966972615)) (node (lf 136905708208312) (lf 108862389420102) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5436219409) (lf 1474584) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 9150566947541339553850) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564253847) (lf 720657313635139596) (lf 14564253847) (lf 14564253847)) (node (lf 3391773) (lf 936853183077679166) (lf 3391773) (lf 3391773))) (node (node (lf 120409073901723) (lf 9371999917527620468764) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033730115) (lf 116561923440716) (lf 5033730115) (lf 5033730115)) (node (lf 193520556818512) (lf 792721505279934484) (lf 193520556818512) (lf 193520556818512)) (lf 3440987)) (node (node (lf 12148056227) (lf 1116994974249844794) (lf 12148056227) (lf 12148056227)) (node (lf 119311039013063) (lf 139654620758136) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192090799) (lf 7674737329858134196246) (lf 132507192090799) (lf 132507192090799)) (lf 109960223064088)))) (node (node (node (node (lf 548875) (lf 1053928084040663068) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 1144024268595511368) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 6051162634893771505672) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507191877809) (lf 7674701303260138422298) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1400971) (lf 981896878281670732) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 112162400469046) (lf 16040452267) (lf 16040452267)) (node (lf 132505178579145) (lf 972870987127537672) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227907) (lf 972881984525680682) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 16107044888) (lf 10403111059) (lf 10403111059)) (node (lf 1414164371814629402) (lf 1026932871938015296) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709622493385) (lf 6272586616372495335436) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211569) (lf 999907975907491910) (lf 3211569) (lf 3211569))) (node (node (lf 720662262378037388) (lf 1116987273641459756) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713432342723) (lf 8855464092651374805076) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731139018789) (lf 855785094202769428) (lf 57731139018789) (lf 57731139018789)) (lf 3359083))) (node (node (node (lf 1597587) (lf 119858848161882) (lf 1597587) (lf 1597587)) (node (lf 101166882275464) (lf 1117009267901005908) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 972858892499451912) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 118758397181990) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 15033491552) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 9371972910223507357750) (lf 3959873587) (lf 3959873587)) (node (lf 14698586323) (lf 7305766411889671651336) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 1071961177267748926) (lf 3326217) (lf 3326217))) (node (node (lf 954862087519248530) (lf 12080873500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 1117024657037197376) (lf 1564735) (lf 1564735)) (node (lf 120410617757850) (lf 972874285930905612) (lf 120410617757850) (lf 120410617757850)) (lf 3522881)) (node (node (lf 14966579351) (lf 9150593961442522431532) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 9150612001129799385178) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621357445551784008) (lf 972891878654083092) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3424633))) (node (node (node (lf 13221568645) (lf 1080963975456096310) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1080989266974998628) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 7231817306008113594376) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 891817190561988670) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 1144050654123114616) (lf 1433735) (lf 1433735)) (node (lf 12416622757) (lf 8412616119798322495546) (lf 12416622757) (lf 12416622757)) (node (lf 118761551708356) (lf 8191246156226359771144) (lf 118761551708356) (lf 118761551708356)) (node (lf 3227927) (lf 130856380727406) (lf 3227927) (lf 3227927))) (node (node (lf 153933305774088) (lf 9150539909450900865052) (lf 153933305774088) (lf 153933305774088)) (node (lf 860289795624386718) (lf 125357748158536) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070927) (lf 999917873928060940) (lf 14967070927) (lf 14967070927)) (lf 3178833)) (node (node (lf 12013838499) (lf 12215287862) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 131956697071716) (lf 57729259987013) (lf 57729259987013)) (node (lf 1071985919098699946) (lf 891800697216483350) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408255))) (node (node (node (lf 1630343) (lf 1144016569262653498) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 102266795671606) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 6493992579054663139336) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975096895) (lf 130856380530798) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 14026940557) (lf 139650057355288) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841239) (lf 8855464078357723643962) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716423) (lf 6493920523659648335884) (lf 16577716423) (lf 16577716423)) (node (lf 3195173) (lf 1071961172301643838) (lf 3195173) (lf 3195173))) (node (node (lf 8043618172539944263818) (lf 98967589748780) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14161584323) (lf 9150593979034708475980) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 891800697082265620) (lf 123710025113761) (lf 123710025113761)) (lf 3318163)) (node (node (lf 12148121765) (lf 116560312827968) (lf 12148121765) (lf 12148121765)) (node (lf 119310502109321) (lf 87970326421516) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203773485231) (lf 936831192845123606) (lf 140203773485231) (lf 140203773485231)) (lf 123154362794008)))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 1106053) (lf 1106053)) (node (lf 11208532105) (lf 1026932877306921036) (lf 11208532105) (lf 11208532105)) (node (lf 8043708269824413548682) (lf 7305541231908302716936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507124760752) (lf 972886381498515482) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 42334217805837) (lf 1026937272601968724) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 8855392018564662329398) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 7453277314084833198088) (lf 132505178579089) (lf 132505178579089)) (node (lf 3318163) (lf 999917875941326890) (lf 3318163) (lf 3318163))) (node (node (lf 14161240211) (lf 1117024657037197336) (lf 14161240211) (lf 14161240211)) (node (lf 12819325083) (lf 1117009263874179136) (lf 12819325083) (lf 12819325083)) (node (lf 1794139) (lf 101165808320524) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 1071975472126869578) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 109962706092076) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 131955623329876) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604255219358924836) (lf 101165002719252) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3162479))) (node (node (node (lf 872488965) (lf 1474699) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 14631207002) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 6272568599774962565128) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 909820593955225642) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 15301959780) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 139650191573046) (lf 12148170899) (lf 12148170899)) (node (lf 1728707) (lf 855758702970912776) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 118760410644548) (lf 3293453) (lf 3293453))) (node (node (lf 30238650343447) (lf 8855256896282189807644) (lf 30238650343447) (lf 30238650343447)) (node (lf 69823350956091) (lf 9150503904843137646664) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701855) (lf 909828289194442764) (lf 69825498701855) (lf 69825498701855)) (lf 3211591)) (node (node (lf 88521290514576) (lf 131952938975276) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172895966150788) (lf 139652607492186) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098570) (lf 999917874464931860) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539321))) (node (node (node (lf 11074183301) (lf 900822189115768890) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 16107602032) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 693629116385280008) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 999903581619077182) (lf 2039929) (lf 2039929))) (node (node (lf 1695919) (lf 100067638165528) (lf 1695919) (lf 1695919)) (node (lf 828761849185206420) (lf 9371846811632964010042) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 118761551593620) (lf 909801898499457032) (lf 118761551593620) (lf 118761551593620)) (node (lf 3424537) (lf 882809987549134910) (lf 3424537) (lf 3424537))) (node (node (lf 85232590831888008332066826) (lf 8634085118581622439964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019320927797406) (lf 131954818023496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612319) (lf 972859992816402452) (lf 140202699612319) (lf 140202699612319)) (lf 3375445)) (node (node (lf 15235080355) (lf 102266661503034) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 9150639028225121796196) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 6272631657866327261206) (lf 69826572574767) (lf 69826572574767)) (lf 85771235328024))) (node (node (node (lf 9740205143287027277830) (lf 1138752) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3154468903) (lf 1008906378532094006) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 7305658325498614562824) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563509310) (lf 972881984123027492) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879587985) (lf 1144014369366392856) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621060294) (lf 7305577262904345001996) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3227943) (lf 7674755369545411149892) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 1026919682630516780) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 9371972922318135263308) (lf 15235342531) (lf 15235342531)) (node (lf 123709957996704) (lf 87970863185940) (lf 123709957996704) (lf 123709957996704)) (lf 3440993)) (node (node (lf 15369412773) (lf 1474624) (lf 15369412773) (lf 15369412773)) (node (lf 972891882211819656) (lf 14496825461) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9372026984762365821102) (lf 765699907918315546) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 136348502523928)))) (node (node (node (node (lf 1597573) (lf 100067638829110) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 1117004869854494796) (lf 12416589989) (lf 12416589989)) (node (lf 8634058124478159274122) (lf 630578721601978376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958515) (lf 999917874867585050) (lf 958515) (lf 958515))) (node (node (lf 112709673787525) (lf 1144030862645379156) (lf 112709673787525) (lf 112709673787525)) (node (lf 11216124826914795126800) (lf 119858981978166) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 855785093397463048) (lf 132506252353681) (lf 132506252353681)) (node (lf 3482023) (lf 972886382974910512) (lf 3482023) (lf 3482023))) (node (node (lf 83418980732527781374738436) (lf 819754098697355292) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855786745484361882) (lf 1117015860944044096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275482) (lf 909815095054909452) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506491) (lf 122060287049822) (lf 3506491) (lf 3506491))) (node (node (lf 10805829787) (lf 9150503889449974857772) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 9150639019429028773972) (lf 112713432342661) (lf 112713432342661)) (node (lf 125909249589412) (lf 855765300040679444) (lf 125909249589412) (lf 125909249589412)) (lf 3342703))) (node (node (node (lf 1409392645) (lf 139650057429118) (lf 1409392645) (lf 1409392645)) (node (lf 102816082649251) (lf 1144034164200161370) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713499443340) (lf 7453160220494521352200) (lf 112713499443340) (lf 112713499443340)) (node (lf 958565) (lf 96767761514544) (lf 958565) (lf 958565))) (node (node (lf 1187975) (lf 16107233392) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 9372062982216054931510) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 7674728314962298044424) (lf 1744981) (lf 1744981)) (node (lf 3244303) (lf 118760544862278) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856606773254) (lf 1008892084880932892) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 96114251522628260181950494) (lf 9150539933640156676168) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025195727) (lf 8781505939988143390732) (lf 123710025195727) (lf 123710025195727)) (lf 3342663)) (node (node (lf 123156108132496) (lf 837769598329110582) (lf 123156108132496) (lf 123156108132496)) (node (lf 1468213065706651654) (lf 8634103170363527299168) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 131407411962059) (lf 720660612841160726) (lf 131407411962059) (lf 131407411962059)) (lf 3391869))) (node (node (node (lf 1105927) (lf 1008908580441292858) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 1144042960293183594) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 101165808287752) (lf 16040730831) (lf 16040730831)) (node (lf 206716307144808) (lf 118760410447940) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3288473613) (lf 112162266251288) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 8855392020763685584954) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967054535) (lf 118756383457288) (lf 14967054535) (lf 14967054535)) (node (lf 3244315) (lf 8781541996272953114686) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 9371972895929856196636) (lf 102814874558611) (lf 102814874558611)) (node (lf 175926223028272) (lf 9371999941716876279880) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 972862191839690772) (lf 1843297) (lf 1843297)) (lf 3490133)) (node (node (lf 1351717) (lf 1008908583192756282) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 131957099724906) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584177088541343790) (lf 891813891356016662) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 100064886702104))) (node (node (node (lf 900799099506311300) (lf 954873081225707592) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 1116992771199598646) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 747672311913824264) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773386943) (lf 7674701309857208188966) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1204243) (lf 1144016568389681176) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 981894675969933376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568620961942) (lf 8191020978444014092300) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3162411) (lf 118760409989188) (lf 3162411) (lf 3162411))) (node (node (lf 156132597465100) (lf 1144013272942362668) (lf 156132597465100) (lf 156132597465100)) (node (lf 1613893) (lf 139651667968076) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 7674584206371291693076) (lf 7181475939) (lf 7181475939)) (lf 3539297)) (node (node (lf 8412526040113556504708) (lf 918844287226576968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979639883) (lf 93466340950058) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913489) (lf 891800697484918810) (lf 62129856913489) (lf 62129856913489)) (lf 98966516621340))))) (node (node (node (node (node (lf 548869) (lf 10470088732) (lf 548869) (lf 548869)) (node (lf 1324087980348203014) (lf 13423247432) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 120410416455883) (lf 5534653800828964536328) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662138928) (lf 972874286870429722) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 614411) (lf 1117002667811340360) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 9150485880549023481910) (lf 16040468655) (lf 16040468655)) (node (lf 132505178595529) (lf 7305676339897124077576) (lf 132505178595529) (lf 132505178595529)) (node (lf 1148553160883421374) (lf 118759605223466) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10403094675) (lf 1144030862041055256) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1080973869248479296) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 6493929530858903093260) (lf 15101272265) (lf 15101272265)) (node (lf 3326251) (lf 936857581124190278) (lf 3326251) (lf 3326251))) (node (node (lf 10805813397) (lf 7379535393577343860780) (lf 10805813397) (lf 10805813397)) (node (lf 55531042054213) (lf 9150593983432754987092) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442787) (lf 828759098391920660) (lf 15772442787) (lf 15772442787)) (lf 3228009))) (node (node (node (lf 1335435) (lf 116560313245780) (lf 1335435) (lf 1335435)) (node (lf 101166882275492) (lf 14228553812) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388872717) (lf 7305577260705321746440) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 882796797167697958) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 1080983766665396314) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686353) (lf 125356540198966) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 118759604944904) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227913) (lf 882809992917844030) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 981883685282988060) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482909) (lf 16643981376) (lf 1482909) (lf 1482909)) (node (lf 122060489244874) (lf 7010528436916257636364) (lf 122060489244874) (lf 122060489244874)) (lf 3408193)) (node (node (lf 12819095707) (lf 119858310889516) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 123159932829786) (lf 117111747289221) (lf 117111747289221)) (node (lf 66527500738633) (lf 8191246162823429537812) (lf 66527500738633) (lf 66527500738633)) (lf 3252619))) (node (node (node (lf 9463472261) (lf 954863185621057590) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 1144037462735044704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 6272586614173472079880) (lf 6376005711) (lf 6376005711)) (node (lf 8523800631) (lf 14497022112) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433739) (lf 17046790270) (lf 1433739) (lf 1433739)) (node (lf 12148170917) (lf 1026922976333267002) (lf 12148170917) (lf 12148170917)) (node (lf 119311307530437) (lf 7453376393276635529224) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227925) (lf 114361558171728) (lf 3227925) (lf 3227925))) (node (node (lf 819742003734659206) (lf 8265060165114212745244) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551866527) (lf 123158724870216) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321375) (lf 8781559983183671934988) (lf 15101321375) (lf 15101321375)) (lf 3391821)) (node (node (lf 2886000675) (lf 981884786405228598) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 139653010145376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857656139946) (lf 792721505414152214) (lf 130857656139946) (lf 130857656139946)) (lf 3539325))) (node (node (node (lf 1122439) (lf 1053944576715079738) (lf 1122439) (lf 1122439)) (node (lf 11611185293) (lf 7822257256844736544822) (lf 11611185293) (lf 11611185293)) (node (lf 16040714439) (lf 118757994332168) (lf 16040714439) (lf 16040714439)) (node (lf 16711876792) (lf 118760813101130) (lf 16711876792) (lf 16711876792))) (node (node (lf 9731940489) (lf 128654940913688) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 8412724206189379584058) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667223) (lf 6051198665889813790732) (lf 16577667223) (lf 16577667223)) (node (lf 3440925) (lf 8781587032269226901566) (lf 3440925) (lf 3440925))) (node (node (lf 120409073868947) (lf 9150666010240467468316) (lf 120409073868947) (lf 120409073868947)) (node (lf 5033746499) (lf 8855392030659290234956) (lf 5033746499) (lf 5033746499)) (node (lf 23623114832) (lf 101165808386068) (lf 23623114832) (lf 23623114832)) (lf 3473755)) (node (node (lf 15369281699) (lf 1144016572014116922) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125705) (lf 9372063010803357253738) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735759) (lf 972886381230080022) (lf 140203907735759) (lf 140203907735759)) (lf 109960491499544)))) (node (node (node (node (lf 286739) (lf 1080949681804935196) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 954875283268862028) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 6124949611188743929864) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175186128) (lf 972881983451938842) (lf 16175186128) (lf 16175186128))) (node (node (lf 1663115) (lf 13691314252) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 9150503894947532996662) (lf 12819226791) (lf 12819226791)) (node (lf 114912724066449) (lf 765686710423339016) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 8781505956480817807402) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 16643981336) (lf 12013723795) (lf 12013723795)) (node (lf 1414162721943142426) (lf 1117004865827602496) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930389) (lf 972862191302819852) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244337) (lf 972891882277961802) (lf 3244337) (lf 3244337))) (node (node (lf 1302559) (lf 8043681230626878980140) (lf 1302559) (lf 1302559)) (node (lf 117111478853827) (lf 9150611997831264501844) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604255219359170628) (lf 891813891221798932) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391851))) (node (node (node (lf 1597603) (lf 123157383045216) (lf 1597603) (lf 1597603)) (node (lf 101166882259080) (lf 1144030865665278036) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724082885) (lf 8191020976244990836744) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 792727003643379754) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 15033524320) (lf 253969) (lf 253969)) (node (lf 12282405043) (lf 128655075131446) (lf 12282405043) (lf 12282405043)) (node (lf 14295916739) (lf 7453340364479616499720) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 891820490707484740) (lf 3178765) (lf 3178765))) (node (node (lf 954862087049461892) (lf 1080962877085319196) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244535) (lf 1144050653250650176) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 792710507210866700) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 14966841503) (lf 125355869110316) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 128657491050586) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1621361844068098120) (lf 8191291198819703324692) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 1116992772475125814) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 1117018063994028132) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7305604282303086018568) (lf 7449731147) (lf 7449731147)) (node (lf 2089207) (lf 909831589071503422) (lf 2089207) (lf 2089207))) (node (node (lf 1695879) (lf 98966515712024) (lf 1695879) (lf 1695879)) (node (lf 12416622741) (lf 109963645616186) (lf 12416622741) (lf 12416622741)) (node (lf 118761551708308) (lf 891787499989942280) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277079) (lf 7305793463174249873470) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 1144019321196298414) (lf 8855464086054305038408) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 17114587355) (lf 118756651892748) (lf 17114587355) (lf 17114587355)) (lf 3244369)) (node (node (lf 15235063971) (lf 1080963978207559734) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 136354743648356) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 936836693490270230) (lf 1957999) (lf 1957999)) (lf 3506559))) (node (node (node (lf 1122313) (lf 109960223064128) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 9150422830154240180278) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 6272640657369000624136) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438225983) (lf 765702103586127908) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715081) (lf 837769590141796376) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 9150611983537613340730) (lf 105015642742935) (lf 105015642742935)) (node (lf 14966907031) (lf 828743704692031500) (lf 14966907031) (lf 14966907031)) (node (lf 3227941) (lf 7674737355146901635140) (lf 3227941) (lf 3227941))) (node (node (lf 8043618171440365453450) (lf 900818893063913516) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15235326147) (lf 125358016593996) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 909815095591780372) (lf 123709622460577) (lf 123709622460577)) (lf 3342687)) (node (node (lf 11611185285) (lf 119858847760448) (lf 11611185285) (lf 11611185285)) (node (lf 119311039013001) (lf 87970863292436) (lf 119311039013001) (lf 119311039013001)) (node (lf 1144046262788374734) (lf 118757322981398) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 125353654517784)))) (node (node (node (node (lf 1138821) (lf 11543863340) (lf 1138821) (lf 1138821)) (node (lf 12416589991) (lf 13691682892) (lf 12416589991) (lf 12416589991)) (node (lf 8634004080183119200394) (lf 7453115184498247565320) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16174940336) (lf 972888580521803802) (lf 16174940336) (lf 16174940336))) (node (node (lf 80999653353768227677749252) (lf 14228185172) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416622125) (lf 9150539923744552026166) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353737) (lf 7674638242969750470664) (lf 132506252353737) (lf 132506252353737)) (node (lf 3350935) (lf 1071975469979385898) (lf 3350935) (lf 3350935))) (node (node (lf 7748434236364146507923) (lf 810742501396021276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550758555) (lf 1144030862041055296) (lf 12550758555) (lf 12550758555)) (node (lf 52232909840411) (lf 855771899526365196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391803) (lf 118761215295568) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 9150485875051465343020) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 136353669906516) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 7305766418486741418004) (lf 125909316706469) (lf 125909316706469)) (lf 3244399))) (node (node (node (lf 1409359877) (lf 128654941184106) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1053962171652587610) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 6493929528659879837704) (lf 114362968260804) (lf 114362968260804)) (node (lf 1728691) (lf 118758665617450) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1080989264223535204) (lf 647215) (lf 647215)) (node (lf 12550856883) (lf 9150639002936354357302) (lf 12550856883) (lf 12550856883)) (node (lf 1728659) (lf 8781505937789120135176) (lf 1728659) (lf 1728659)) (node (lf 3326221) (lf 107764488405060) (lf 3326221) (lf 3326221))) (node (node (lf 84022336846697872777953286) (lf 9371765730346996776988) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956087) (lf 8412670170690432434248) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357932668928030) (lf 936849886958714892) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227975)) (node (node (lf 1008894837821505680) (lf 136350985551916) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167501956) (lf 9150666044325327929434) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545429098538) (lf 118757188763668) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 918836587893719098) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 16644472952) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 747685508200841224) (lf 14027448523) (lf 14027448523)) (node (lf 1693419988264583272) (lf 104464342908990) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 102266661453848) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499191) (lf 8412634134196832010298) (lf 1499191) (lf 1499191)) (node (lf 14967054547) (lf 972891877848776712) (lf 14967054547) (lf 14967054547)) (node (lf 3490073) (lf 8781532989073698357310) (lf 3490073) (lf 3490073))) (node (node (lf 85232590957989897410068490) (lf 8855446047466539712540) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9371806279240076607646) (lf 136352864600136) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 17114587343) (lf 675621314945531924) (lf 17114587343) (lf 17114587343)) (lf 3391829)) (node (node (lf 12013887651) (lf 900822192135667770) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 9150666049822886068324) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584177088541573166) (lf 6493992586751244533782) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 94567060045848))) (node (node (node (lf 9731907717) (lf 131950724382784) (lf 9731907717) (lf 9731907717)) (node (lf 4228243499) (lf 1026920777310011446) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 7453232278088559411208) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884026638398) (lf 7674737337554715590692) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14027071633) (lf 102258876825624) (lf 14027071633) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 139650460008506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917878626533526) (lf 7453151215494289850380) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3260711) (lf 909834883848290372) (lf 3260711) (lf 3260711))) (node (node (lf 156132597514260) (lf 12081004588) (lf 156132597514260) (lf 156132597514260)) (node (lf 14161633475) (lf 128656551526476) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 6272631656766815633428) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3473761)) (node (node (lf 15369281669) (lf 131953475846208) (lf 15369281669) (lf 15369281669)) (node (lf 972891882211803272) (lf 10738376808) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1144046262788145326) (lf 101165808435226) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 139647305891864)))) (node (node (node (node (lf 1204359) (lf 102266662117434) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 1144026467618766924) (lf 11879620745) (lf 11879620745)) (node (lf 1679437) (lf 5682263782215928414216) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 1071975468905644058) (lf 974947) (lf 974947))) (node (node (lf 112710479126669) (lf 1026940571136852058) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333678096) (lf 8855419040162426601526) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906966728) (lf 882806691161735176) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3514795) (lf 891809490222497840) (lf 3514795) (lf 3514795))) (node (node (lf 10182981046450943836164) (lf 837768497206870044) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1532085) (lf 15301640256) (lf 1532085) (lf 1532085)) (node (lf 1558297154224209946) (lf 936836692819181580) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522875) (lf 1071978771601277022) (lf 3522875) (lf 3522875))) (node (node (lf 10805829783) (lf 8412670155297269645356) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 9371999948313946046548) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909249589412) (lf 7674728321559367811092) (lf 125909249589412) (lf 125909249589412)) (lf 3408241))) (node (node (node (lf 2483134469) (lf 139650057355275) (lf 2483134469) (lf 2483134469)) (node (lf 129204361715875) (lf 1026943872423198816) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968211596) (lf 7674521149379438624776) (lf 114362968211596) (lf 114362968211596)) (node (lf 958549) (lf 1071953479075741744) (lf 958549) (lf 958549))) (node (node (lf 1302673) (lf 16107266160) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 900822184887844922) (lf 12550824083) (lf 12550824083)) (node (lf 1531287650685304900) (lf 972885280778911752) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3260687) (lf 108864000032838) (lf 3260687) (lf 3260687))) (node (node (lf 100615985488019) (lf 1116978477548437532) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309487) (lf 119860189937736) (lf 105015911309487) (lf 105015911309487)) (node (lf 140202833862875) (lf 7674737324360576057356) (lf 140202833862875) (lf 140202833862875)) (lf 3195211)) (node (node (lf 123156108116112) (lf 100067638247478) (lf 123156108116112) (lf 123156108116112)) (node (lf 1468216364308684806) (lf 9150612004428334268512) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 131407411962027) (lf 7010456384819777716246) (lf 131407411962027) (lf 131407411962027)) (lf 3416479))) (node (node (node (lf 73735) (lf 1026922978950807610) (lf 73735) (lf 73735)) (node (lf 11611234469) (lf 1117024661063794800) (lf 11611234469) (lf 11611234469)) (node (lf 13893198023) (lf 855771899257929736) (lf 13893198023) (lf 13893198023)) (node (lf 136905775325369) (lf 107762877792324) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 119858847760408) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 9150539925943575281722) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716441) (lf 999873891047030792) (lf 16577716441) (lf 16577716441)) (node (lf 3277083) (lf 972888582937722942) (lf 3277083) (lf 3277083))) (node (node (lf 120407060603027) (lf 131951865233436) (lf 120407060603027) (lf 120407060603027)) (node (lf 21475369008) (lf 9150666034429723279432) (lf 21475369008) (lf 21475369008)) (node (lf 193520556818512) (lf 693635713455046676) (lf 193520556818512) (lf 193520556818512)) (lf 3539285)) (node (node (lf 1315075282931302404) (lf 1026922981702271034) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 114912455614661) (lf 136355146301546) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538449985582) (lf 118759605059606) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 102263909990424))) (node (node (node (lf 1138699) (lf 981894678989979720) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 8265042165009354391606) (lf 7449600047) (lf 7449600047)) (node (lf 114912858317001) (lf 8781397851398063046664) (lf 114912858317001) (lf 114912858317001)) (node (lf 140204243271902) (lf 7674737338654227218470) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1543675923) (lf 136347495432216) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 1008916274136809536) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568218308758) (lf 666609717644263436) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195179) (lf 999906876395864132) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397525) (lf 7379517379178834346028) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336097181763) (lf 9150639015030982262860) (lf 42336097181763) (lf 42336097181763)) (node (lf 15772459235) (lf 7674593213570546450452) (lf 15772459235) (lf 15772459235)) (lf 3375461)) (node (node (lf 1368103) (lf 954873084245606472) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1071950177655177258) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 909815095994433562) (lf 62129856913457) (lf 62129856913457)) (lf 837755301926486044))))))
set_option maxRecDepth 524288 in
private def p29104 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be639187428d27004c34986f8a0bf00b41da505d811606a482c4fbb833e035a37fc6ff046d3cd60468f349e8301347a040b9817218047dd420380c6080a35fc6bf0171416e07c845901ad416607c905788b6035a7f1cfe30135415615080d6a0a7125c30b50518ad613ea827c3671fb9413604286bca0971ccc35150498e5e1cb41af50478db61cd2822c10303221af2811c36720453f967f280b89f8309d47e050438e6a1cfe3dc873ea083023414080d68833023c20c46b980be02e435c87b70d4601cc0028fc4883b023c20e503f80d60a0c06b503d8922185a81bc193010640da81dc0f50af140e616d8200a06f040c81ac2db0d7940ce01a809aa0631a9c380502f81c2112c81043bb8886017c1b383baa05b017c1ddc3d3077540ae0708451204140a63a68478a00f09d480346c38d8602e2813c66f0a71409605c86b90f6e1a8c03950238b661012810c3d50e6f017c39b4fef8d7202e27ddcfbb053d3f167e282029f9f017c7e7407580be01d27e7c03900e1080602f8fef0eda1be4100800f000a3f3a7f7c05f0d561b447f74fe59fca081a390c7990e411c163b68704a03f06ac17a501d850e17e280dc0d509491cf6391873c9fc73f8c05c46bb8d7602e27ecc30901723f640a94f4d817211f47a686b8a0330a1c30750178e520d7a80ac1a720270a141a94233810a08ca3b1c63b0ec540463e687178f7e1c5a35ac7050eda1ad27ffc08901d6098c7ff47298f5a1ca234ac6950ea51a4e3b686928cb319643dec6690f561efc3de465b8c7612a432d44a7894e15823b1c6430cb11c563df87628e271c4c38a47ad8f5e1eb2360c6c101711d5e3df87568e4b0d643928714a01f0ab419d830ca01b117406b500b88d2156a34bc0e70d2d3f5e03481ab05ce051a37fc0b91fae1bfa37ec7b70df940262b484faa00f02e47f28fc08deb1e9c37a46a78f4e1a9a79bc0631e6d1af603086bca00b1f2c38a46cd81ee15bc0de46bd81721af4347c68f0d9a04f2386c6ff0e1a0a727dec0491ed53cde01b80708d631ee435847a59f7a0a72315c62b0cd23cdc3d247c98f9219d2801c63b1f6d40067b085909fff01440524ffd8f721bfa7f2cfe50de93fce0318ff29fc71ae43db86ae8de3037412b829c8d2f022402380a48d2b02e434b86c28d131bc437c86890d2a1a8c39d8fe29ff71af405c473781721ae435e86890d1e1a8c39b8fe39fc601ca7fcc7a70e6d3fde2ad84f49feb1be43b6873a9fe7071c1014ff186ce0f027f7c071000604da7f6c6b10e1b1ee43864feb811e3fa622b80d69fcf1e9c3664fe58f4e1af2388c6950e213f8e00383ba8d931edc3644fd580c23f5236fc7990dbd3f367e686f09fc30a3c17c4fdf8f6e1bc236dc7b90db51cce3db87329fbb02e435e868f0e6e0ee27edc0b91fb31b6c7ebc7b90d7505b6045816c9fab040c7e9c0b90d7a1a3c36681389fa304140a346cf8d9e1e6437b4fcf826e01c43648fcd8f6e1a8a362c7b90d893f0e0468fc29ebf023c7af4fcb8d2a1be27e4c57d1f8f16d4350c6a10f191e3e3df878e9f8b1be405c86950d813f0e14582489f83071c1004fbf85363ef605c8fbb8e161edc35c47a18c0e1a7634e87a09f731f24339435188d610da0b8c08b02e10d3e1a880d1069d1a7e1cc84cc83ab141433241d383a6075431c465b89821d7432d869f0f6518a618686290a393ede3e48f3c9f6b027c21f4fb3854e18427d8c15102ed3cf632186748d331a643de8f3c9f133e2438a4faf852a0d627cec0f70375158e33485631f3a1ef27d6c64d0cc11f263e486a18d421eee3dd86689f573e5c3b94fa9839e00c2392c6a10e493e9e3bc869f0e560d6a7d2c4a90a393e8e32386748eb3049426747138d421c941ad42df86b60b7c39287cb0e251a6e3ac869b0f831f043344fa18abe3e7e3ab8f9d8f7e1dca7cdc35b1f331c9c7cbc6990f7a19a27cac46b0c1d3e4e31d865a8dcf1b9c7c8c7af0eb13e3e32486809f1b045408986388daf1a7c36b4f8b8eaa1d863e587609f131f2c3d44f878c723e16015802d0b113e0e0ec828d048d3e0614582449eff0a241234f7d881e10da253c7ad0f5e1dd224fc49f0186129a7bdc019005a0eba12fc1cb04be09127bcc4ef09d2045a165c2cb021204a27a5c3711e953dde047845f06e210727bac10502513dce5bc85a316f53dc666b83d119953dbe14e8f6d8de21edc38543c780da0f1a7b5c06701de01f27b4c7391ecf1e643674f658192033c0184f638c7a16547b0c6690f061ebc3e041cf839a073c31c44f789ee01b422f83c69ebf118420e4f5d8c9619827adc06701ee0fbc03e4f5981de067c0da4f5788d2035a7aac62d0c6613e27a9c0ef00ce0fb403e4f51820a04aa0dfc0bd019606ea0dcc1bf017e06e27a7c6490cc93d363db874c9e97023c22f841489fb13f431784f69e9307d42d04f479e8a13da79fc08f06d63cfa7a2c45900da0f7c1b483c69e87068c2b6845b0ab53d0603380f307d601f279fc42f08ae10520fdc66906b21ef43df872683d707ec0f580309e7b18ec3344f3b8a363ce633487611e6f1f2c3dd4f35851a0922799c1d104893cc63d587818f7e1e0224cc4850932035a797c7a91e5b1f2c3e44f2b822a05aa794c63b0c8a196a793c4af096200c2792c2ad065e0c2a791c1d10512083a32bc63b0cad2db6237847516d9) (ReplayFast.packedGroup 6 0x17128a0c40f0a4d44fe2c08598a27b1dcc2af513b873e166289cc583006144de3ae87b31f2544d63b291339f221302898c6431f2544be1458352a25b1dcc3ba875722571eb426086211f2544a630f858ea24f160c2c08030a24b3ce428f51238c463e4a890c4ad0a4d447e0b0911d896614a288dc5450ae944662f485e701ae444424e8574a22f17a406b51158a0215c2889c72906b544460d981b101ad443e07a81b4a21b0a4c2f9510b8c9e1a0a884c37d086d43f6196835a90c7401437148098476171a187c30f1012218a419c6eb0cd1202618f88328e3b15fc2cd430f81060214884861d061e20cc38e83270dd243f440451098cd21bac87e8809064e20ca883c54f0d0544167ca842aa207178430751018396091a87bc087010a43da87fc7bd1f2543f6041808102f143ee3d68f92a1f3116c24e80d6a1ef15f42dd50f589521482879c0630e763fe47e58ffb0016080a878c087089e1dea877c08901d2035a876c053014d0cf6184833ca1d7106420e836b087d06ee07b81baa1c70d9c1ea904b8772326e82580729923438c648827f1935415e0d180f720ad43a603087a31ed204f2873c03b01c243961ed8072a1c709cc1388cb6a1c3043483450df8a9a43762598526a1b7069408681688e1b17f42ec46ef8c9e1a02363c639039e00c42c081fc826f065c16d81368d1b12cc29d852682ff041c0ce817f02d1078e12881c50e19047e36386ef0d1a078c08f50d9834206f2836c58720d9435e2c48638a1ab15142b8437386ea0dcc31c4fd9810a09dc7ec46ff810a09dc18486fe9f9b3f3410150d3a0b60eba868c459078d433e0c381b4a19b12ac26650cb8bce19fa864c4a90a35431e31686629feb3fd41024d478892351a862c6a3088e1dea861c0690356035a860c56d037942fe32785450d0542f60d68146a17717ac33f50b98afe1662849c1ab050a424a85bc5e10b9142d630682a8a12309d40e3808500c63fec36086f50e0a4242859c6d11f963f027ddc0691f7542c620f8098a15f035425041bb8ada06ea856c1af0699054e184819302a542ae14281af20b13d5e0d78f56a153140c255869ea14f178c06b50a580b20eba838c1ab00d241c2851d05b0765428613785ff0bb13d5e1498f56870315fc2e541e38702078a7facff5077d427e16b834c812f094c04b509d861a40143dd509b805e0ec284cc00707713dbe13785ff1ede080a814c77b2051425e01581fca12b062c052509385ce0d32841d08306994246104823705ae41e2847c1a1037a06d41918327069e0d3418282930c9219fc2b58660a11b41e411b508b839e07f2844c467210f0da41e35085869e0d343279083852619fa840c64f0cfd41fe0c88103027141f624686168e1b09b43868234a0f719f41498354a0f30c1c1a650778d4e01c283ac0ed086a02a2818c36907651ad68188070812f025c35a8234a0e71cb41ad505b86de0db431c5037831206d2819c34d069e0a4c817c64f205b151433f47018d461b2409c41df83be1bbc380502b8ef2157a813c74b0f85408e7f3813c9fe31bdc7b3813c9fdf194c17a42fb83120292179c2f30c620bea7f2c2071fc73fd41dc4fc5820604f23e5c0811fc51f1e0318fc48f8b018c7f247bf810e40ba3dcc26f20551a2603286888f6f021c81147af88aa409a3d3c27b206d1e8e2268ff08f3b01b482d479b888a40b23ccc081206501ce02f807280e3017c03845938c7a164a0a9c08302a5026e040809a846b021411a4155810605520abc08302ad0ef603283bc812f020404b4401810e10021dcc06507710f0603283c0877f01941df420580c60812104c0630411081e0318206827b018409e413980c204e209dc061027504de030813687ff021c1ff4403810e100a04cc08101311e562388428898b18fc26244c38c7e130a260c63f098108de0428236880b021c202465d8c76197225fc63f097d165631e85948b1f18f42c745918c7a164236ac7af0da91e0e3d787828e8f1efc3a346e58f7e1b92346c7a70d191e1e3d387868ddf1e9c37746c78f4e1b1a3bdc7b71fdd1cbe3db87948e5b1cbc396471f8e5e1c7a384c72f0e111bae39786ea8db31cbc36c47798ef61de23b4c77b0ed11d763bd875c8e971dec3a546e98ef61ba23c8c7a30f211d263d187488f0b1e8c3c2478d8f961e32391c7230f391e2e391878a8edf1c8c3b747538e461d4a398c7230e611db63b6879a8f131db43c4476b8f321daa345c7b90d151bb63dc86ec8cd31f1c33447c38f8a19a2348c7c30cd1004e34880128d1b1a34009468b8d16004a7e0c0631f81075632581d49f0702347c14f7f811a3dfa7c0c08d1f010b2e02a82ca84bf023412f4415811e1052056c089015902a604480a8882f023c20b441b811e106a107c06b041d0936046824c848b02341224247811a091a124c08d04913cce0468f3284970234125414780d2051a03ec06700f9029e04480a6814b022405240ab811202aa795c08b1e5505ae045816a82d3022c0b4416f811605ba7a9c04d1ea53c8e0358f22a0e30a4c806506f833e3f460348fd0a0db16140184f3781c23cda835c0e9036941a6034819f028d419e2858f5c9adf34740ba8d6e8d1f020c0c983090206018c13d81c705b61a3a0dbc1a30ad606da832c62d0b951a3e11b868f0e01418e2ad9061896614b23a1c5e10d09)) (q (ReplayFast.packedGroup 6 0x1b40348827110205246e68dd307aa0c0c4114881a4b61f6428580cf0a0a02f4933926b24ca209c25285fb0caa01b46b68d7507aa21f444085650ee61df443785af0eae1cb43c584c506be1ab48734827a4d6499c0338c2124ce0334065806b00d2019c0108c57186603fc181882706520c8c122835318b2317c13a81c7032e0b6c7f8cff1041149b64188327100d4996033926518c949ae00f8015059e04ba932c069003e00546e7814924ca35c2934c12b064e04ba933c0cb017a06f2932c303025d40ae81586748fb31f6490f502ba0561f3a931c3371f4649861ac925f8e5a1f423ecc3030fb1497614a8228a4b7493c92cc3031061495e0c69255864605c2929c3d51bd9494641387d8a49f1924331524d80d601a415782f8a49709bc3e352498d12080a923c6330c6e076a922c24d0642091a921c1c3248309f41015213808e039c03e51db9eca0f1a84ec467078d3f1e1b584149f8b19443404741880217643b6874097bb145c0ab4b7983223f1254fc06103321b0253dc4b506f218e24c1c197027924d6889865c8bd7060c09940a381462bcc85f864506862ac224cc5070ae2464424c40a3a17e40bc14985450c8a1904310863b01462ac41a588bf117a2f742f580d7126a257c888923d0ae615d45ca850709262d549098b78926b42fc84e8bb1065a188c8ed40a3a13a42fc19686450c4618ec8e380a3153e260c53d893502a21c4c18640a3a17e0d2c311863b065a471c84e902f0b9e151492080c308ba118c2ba89b517623f1c0da8b79014610ea920d0bf0b624436886902ea13b42fc19685450c4618ec88e814f213948fe23185bd06f2105a91ec5450a0215c425584f51e8a13327e3c61f07f63f1a3b3c7910ecd24d6194893491c7238c495811b1449209e3fd811b104d1e063d587810b1d48ee3248660a47312ac91bc6530c71199618086648d3f144434f52358afa163a919c4b30a4e45ac27f5231870a169c2c7522f881e10f28b2c59b0b3201648b2522d8ca613d2915c0311e4e133c09081b4a04f14cc28d4795a04e1e52914c391074600c282fc01920bd489e19b835aa44b014c05652239f9a01ca832c08f011a4192910c63f055a0cec8e3521f8c96198a90ec63309fd486e2858666a433023c045852aa42f09d43bd521588e2158a909c383239948467d58560a41f1424333520d867645ca905c63b21fd1a766b191e506121a72904c1f104d1481e2809148a40b113c2ee876d0d81480e31d86688d3b022c34e91e4a403023c0448491087547fe1188d62a3e3023c045853f0a55358e04691f123fe05d46b151ff8112023468951fd8c7644ae3e187c10eba44aa8fdc3fb0a3547e625484c0a3e7023c04591f2a3ef1ff43ed811b105147d62be823107f616ea8f9c4ad0a591a7634e82db1b7937ce0628025028d1a760458df28c0b1a4434e86048e371e4438d47a18f421a428f8c08d011637d28f7c7910b6d47b68f68851066a21128f6c32f10f70cec43d50e38896438a350c6a10b6d47ae047808b23d312cc2a7852ea3cf023c04690b6a3cb02240458d179a2e37e28f1cd9b02ea34ea68bcd6902ea345a8f0c4a923bf3ce428e51dd811637da8edc63b02a242728ecc4a50875475e047808b20c1475619a900285bf1914156832f05bd474e1978f9aa3a3023c044843aa39f12a4899d1330f81473634d84be8c1318247cb879e9a4315142b946598c761962315c1751a41146628c857b0c55472e299885aa393014c05451c784621eec802830aa38b075c0ec8638a3871c548e0c7730ac146fe042826d0d8146f68b48329014d46ee22583670782410c20251b9889e0d9c1e051b7a23a10728dac087089a1dea8d9c27b03363fea8d8c0dd181546be0d3831b02d146b607a91ab8342035a8d4c0f50346035a12ec28104ba072c12251a7809601f2798c5a70b462d522cac5a30b2a3cc432b51a5864e06d28d1c3c30061464603491908eb314042558758a34315f42c9519f88461084679519d8c76466e3de8f28a3330a640fd47b18d3a1ec28cbd1131e5146560de91938c96462a8c8c06d09f9352e233867e9a8f03dc0748cf8993711141e98c9b077d35166a38d4b089e35128c7c375078d46362d981e29a8f110c6a347078e461c1a816c055025d0c4631881a105ae40b416b81a1037a0304188502da05a0ac4182918b8a121982858c0db006a06ec2b684a102e642c28c4c5b30bb5461e046828b01ad4616089831902e2153c1a7518381fe040c671431186220d327e9c0611fa5460612981c7046545fe02c8030a2fb071412a8232a05b0d341a78293205908d613681c504a208d27f6c4530771026e04d8fed053945ee300829ea2d7117c8b55179834e0c6c145834ca2ef140428383aea2eb03ac05451738462174474751718ac21de43e7516f8c9a198a32dc6430cb504ce0838168825b04cc00c812ca2db0e6c2cc46e58dca1dca8b5c371078d0ede34d84c4875b0eb400e83b6a2d303b4054516780a610cc8b2c36b075d458e330862d0b3545862998560a2bf12b4267515da04e10b28adc6990f5644c28acc625097d455e1d284d28b731eec3c685b8a2ab194c27f51538ca60bda8a8c4970af1453e34887910b754536319859b0b3201641b683aea297079c01851498956133a8a3c2af05a945161d2859e8e333e4438c51438afe) (ReplayFast.packedGroup 6 0x1ac7148f370d4a1b1435880e1006e0f2408e84bd199639847e98e5907b639927e9c06d004600541d7841f086a026468d4ccb80da0f747324ca39bca0f746f44c9f806e41da613c06d00ce04c46508c6324ce01b40338ccb0ade01a461d856b199a06646138cc9088e328c193830505ae327a651c0cb017a06d264fc06b00da019c63a80cd019602f402e8021036a06241918329182a091404080df200e321a613c06700da33242b58ccd088e01ac63a83c9019a032c05e805d00460054010850f1c120ebc20f81b502e606241918329182a0914040803d01be026464392170d5d0ffe31984d2826301b40338fd302620ffc6518c9f212a309c62c850524d54256033909524ce318284ac067079a4aa2781cdb70a25327e1ff813100da019c64f4eb998c231941e58c629c1301b40338eb91c1232e275ccc2919860f2c66d4ca387fe04c47e9806d00ce328c65c8c630ade382666483d7199d328e0338ca318c215bc6148cc29947019c1e68ca30ade31a2651c3cd0796019c66d4c9f993e3282618cc2f212930a61e892aa90570f2c66143ff90560f6c1ff8fd3185230c42b7806d1cc930c641583db07fe4a8a614c82b07b60f641ff8f0290570ffc098806d1056307e77783dd1de520ae036813107fe4a94036813107fe3f4c2b78e5887ff0f541e983cf02623bec7e983cf02620f541ff86d58ade397a1ffc3d5079e4a84098cfd30792033c05e8023002a20ac09883af09961b541e983d507fe36c236ac0670792008c00a83af0996033c05e927b18560ffe8bb84a082630f240988fd307fe132c00f8015025e0b4401183b30daa14c465143ff90563f4c61883ff183e0f546d8856f1ae9307e0338c2b0ade30821ffcc310daa20ac94e8067083e114402e8c2b085e30a41b387a30e6a1cfc1ff85150a2e495460f4c319056019c1e983d118611a5634a847a905701b4033882b1c12368c94c8c269c1304c47e986d50a620f24011801f002a132c1d9812f05a2328e651859a9b2b08c47924ca380da01a4319862d09fd20ae7e9882b253601b42b78d6c98970c8c0b5482b9fa601b494d929682630f2436a806d0046005493e928b075e0ecc2178c4b1b1e04c4033806d1d7214c40358e090a56145c11581f51055312e93e83c92516019c36a8d951846019c0118015075e10bc651841f06ce019c228805d0f461cd439f83ff0a2e04c46254d959fa64a6c6ca528b80ce3f4c03684cb252a308a93ec067251649f49578ca4a4fb4a2c1e9927ca517019c0368ca125163aea958c6370c6213fa7e9c6d51e1714c48c84efd81c209bc3bd8fd30d46000c0384e63879e0f5477e4c2f803e005419292b08dab4acc73183d3185e1b5478592b91d8a4ad42bc52bb838e1f1a95ccc2f0daa3c2c9598e6325720f5473552b98ada4ad476452b787aa0f4c78b4e639e164acc0368da70daa3c2c95b806d0ada398a7f9c2751fe54ade0368f08a5673c2c959806d00ce3dc466e52b5803e0054167818702514ace36a8f0b2322019c2b68c66997f32fc6655095817a005484a52b1865204a2957c3d51d8d3c2e6178f0b0da94ab672c83d31cb54a6e2658c589e17140462c4c9f99520f3464f4cbf997e0f3466e4ef19de20f6c7854f0380da3c1a36ac6d51159369e78183dd1e1530be0368067185e309c6d38da325330f746d44da7985e1b546d34db78956134a6d3c06d1b4e36942b488ac985f30bc1e983d51b6e36c46dd8569253530be61791930fb130be0338c2f00ce30b494c856925594a660338c2d25324ab693d8c2aa5330f2406780bd0942144c8ab806718624a9c46046d58aba1b52935c06b00da019c63a80691876033400f801500420b3c094830506460ca40c182d7048a313c64390b316f11b5694c926b0da94aae1e68cbc8dab15943ba86d5029a1fc2954d26718d14a9e2d388b2a53f18cc31684faa07309ec81c5299a5320f24036929f25460f6c95392671cc54a9e3ec806d250e4a969338e58a54701b49338e64a53f0f3c1ea929f2543499c72f529f87aa4a641e487d9250e499c7355299a5324a761ea929ba4ce35d294cc06d252f499c6b651fda3fa225a94acd8f1b2b0f546ca52939d7a0f5476545eb8bd60f6c1e78ebe8bd73abc1ea8eb68263032c00f8015030617ac18f8130a5170f7475f4dfd9bfa05d468d526ba5120f6494583c90fb201b4949926724d64a1c72c52938fe24a241ee928b00da01a494981491bd14a4e945928907ba01b46d4529180da01a46e681491ad91e062be87810cb9455e2559156a51f15ec2c7528d8386492a945c3d32513499c93952878996144a942c64321fd4a0e1b383fe9fab06447ea52558196007c92a816a904f193c41352818c7649fe3de865c9817308460581751889372606580bd037a37223eccf5d0fb2142c4419277819602f40de9276a4fb01b40338ca107a232a293dc06d00ce49ea93bd27724e549ee61883d1184d45be180916e9f3f3e7c262504b80220014825527980da01a40338c4307a230ea93bc06d07ba49d61e98e64a4e701b40338c6907a2318a938c6a30e660ee2937c3d307a2337a935c06d07a6398a932c06d00ce0fd23ecc64b0fb21982413c06d00d212ac27d47d98fb21414933882724b731646e4c0691102019c62e4c59803e005493448819ace05246e448278fb2496c28592670a0a))) (q (q (ReplayFast.packedGroup 6 0xe6c1f84fcf8c7618fc5164fab833a035a7c1cf970f561d8a411c02110453dfe0f885a09ee307c42cd4f51851a184a43ec02110f93d3623a87009e6f0a3430846e58dca05da799c1d105120932797c6490d053c7615186169e1711543e54f09a02219ca780c63d1de315f48a74741889e1d0274fc63b1065025e06e80969d3b064c7ec46ff83261bfa74dc0e522f53a4e03191b29937038c64d4e91835e4612741c19921d10cf613b833c8e1b114c3864da78c6a369a64fc46b193d30a61ea8c289cc7398c7784bdd832a2f72740c28523591ede22587b68f5f066c3d747a380ca1e8a3e9c1a90fa539fe327923c9cf303848d84e778522083a721c3371f4538e60d7907a9c6703b48de41bb834606ea3ccc0db0f31097e145825e9c470a247994e0980a207f26f7c419082e12b46f6c36b09a537a631285209bcf140c8664de582c21fd26eec53b0a0e15c26d3c31d06423e0a17dc0e905f5361e0708d3e9af718dc17c43bd86c60ef26a1c0ed01553506231828d0b8217ca69fd04b249134ce32784b30a9e13d268dc54f22392bae2d18aea99970e248d04cb3a3c6383a315c62b1c05328e2d285a9179d327e1e9868a991f2d64646c5d116a531ee63d8f7098fb337463dd2b71b4d309e5cb838916f5308e2d285a316ad307e0e1827b041130760248f508feb12b429447ed835204ca3f5c0df08921f2a3f4c1d11efd1f4e23085250ab51cae0868fd68d8b161420685c48be3041417181468bdf06ac1aa41398392083a098c5ef01aa17c208fcd871846087c6bd411d84e203943018f4c8133014c05240818086047a010c069023a0084040809907aa37ba04cc06900ce3102040c08124ce01a40338021023a30cc03483d307aa37b41ea80690d8a374a040c021023a020404c83d50ade01a46e94099810215bc0348067004230ca040c0690042019c0409279187d020608e802100d20f4c9294021823a02041e783d307aa008477d81390d8a020408e83d5079e008472f4081804204e4098811d00ce1fc404c872b08d615bc040472b80423822040c081079a318204cc11907923c0c2828098826f12a425f402180420f2409c81310232033c05e80670fe2052404080990a0a04dc63288c1254e0e9490384a0826f481c9334099912e046c936408180ce336c3628c6880bb1dcc2b3403d8ce23cbc7c940218042047401e811d07a20f4c0338137183900f61e99272804349dc098811d0272008408c9206804300f41e483d3004600541d79289083e037c04083d1088a033406580bd00d6019c02e802124e631f42b5926f033206d40b983290646026412286af242e323a380cfab0acd097e189825e8d6308cc38291be8d4b0b5c8bc41bf89ae18e209cc6a5026206fc0a4811d079e03fc08c8f0b0d62481c29d87e90fd612a425f87550ec2146c28e844b06ce064409c86d30e7a0f02358c11d07aa3c72352cf0b0d4a06fc09881490fb21fd2352c6a5026206fc0a487ec8d4b04740df83d507a619742f5c7b30ef2159a1bfc35f0ace09963bc872a837f0474033813118ce06fc66b80cb017a06d40b9844500d6019c63d80ff019a032c02e80210312060419483231836314c122808101be064464682751fb2411484f8cb2837f1f5c933411d80da309c13285eb06fe309c098806900da09946ee8149023a00dc1e480cf017a3afc1ee8ebb0ade128420f84351a66036c03886a50d6202640b981be86ff309c036929304cb0474613813100da0dfc3808e9d0e02307c08e8131184e1f4c03680bd002a09948de8da68fa71f4c08c83c900da369c6a08ca30292038406780cb017a01b4035805d1d023c041378f370d461a9435890b1193e3c22651c023002a10bc79f915f075d327e0cc91b48fa701b40348de68e0304c4613811d0d8a0dfc036806b193e052407f87d324ce15ac65183dd1cfe3a6c7828f3703321c02651c14900da01ac02e8e831e0e3a7c786826f01c63cdc0cc90c4993f01b40348ca2983f0474613806d1de21b143454bf385320d7a3ebc56d23211b162b792668d17307c1ec83db1e0d0dfe03681190792008c00a868b06fe3bc41d783b1099e18cc35ac21d0b351a2e06580bd06fe06d4194806d1b4e033405e82a90922499a1bfc13700da033406580bd00d2008493381b50ade0c8c1948245043a1a2c1ee8de51cee34fc1bf8e908d1701b40348de91cf23a4c6a1837f829209543eb42659b4e10d47784137819602f481b411d984e04c40368e43026e38e408e826500da02f400a80a91fa6399208ec06d00d2373407f806b1c52046494880370792017401180151a36020406d86b517e61acc04c841f043a388c7e781c30d4a1a2c362837f023a396425e83ae97e701b468d80db02324a4464f46b580da346c06d80691b9a01ac7148119252200dc0b98dfd0d6a39340cb90388d6b007c0658169060e01b48d78e330d6a095410e8e228d6b01ac0368e29038e09d406d86b5046504de098806d00d2373407f806b1c52046461392910196007c79b826f0d461bf436481371c9a332c0b98bf31a3637f48d781691c660c1c8c04bf38262309c0368ccb02e601a46e680ff02324a440358e291e6e1a8c36481370d561c4413780e1017a0054052824f05360d6c3968bf29fa70f741ed8e61086a39625f9c06d17e619a2665c06d00d2373407f81192522) (ReplayFast.packedGroup 6 0x16e26f7c07d045d379606a9292946700b400e81288f270fe40bd8a3725ae28cc31d8fc90f861de43c9846b0ace2902519c63b1466294484f8a3e92e711b42af44a7894e3e4a4b6c2b7247110b625684cd22be0dac02b83b082f705ec52b425b8b06079c2cd417b82f6096c04983a5095a134c08c8de50a5218ec0a787c30dd205dc496425b84b605ea0f4c58303d2166a0bdc0931bca0c84256852902f6053c1fc897b1262293c94887c10f864aa43c186e902ee05e408c825509a60df48d0417b81263794496832101263794256852902ca4af418383f902f610b44b689e913e6169c31d8fc90b9e3cdc94e496d873249fc24684d30e0f013c21f442d8c7612b429481651bca0fe43e087ad085a1c1c7e485cf1e6e25b42488615221e15d24b6d131148d1c1e51f8491222910b631d87c30dd21f043c184ad0a52053c1fc81770232134c1be839914923f2491a85cf25b2169c79b8a0c82f718ec0a785fb07f225cc3e087c30f061ba43a5842d02f605e40bb8f3902323f2478084d31bde09e41be844125b246842ee870722f905ee4f5817b12d925ce4b98417005e008c00e8dec92e7030c22b81b50ae910b64b98a1302f70254216817b06fa04642694f39942a02544ba4979895a016402a84d292cb46cc20d494f856e0c72049ca2714a6253c04992d6929f253c31f83f9229629223c7c78f0b69255631f8f9692a31db439d494f812628dc049894f12f20fe44b283230c7e255479c895092cb0c8c4b24a37864228da4aec3892399254e1c384be929f25e4049832125ae28dc1fc8323129e4564490494f8c7e254c4ae8f39129d297602c83b2948712a48e6497981264b5c4bc4a37a58628dc248841892f34414049832112f128de9619095083125e631f83f9146e29744bc87bb0ec2409c5218491212b15d4961841d25b64252965c11b11d941ce80c9072a20b024c31f83f90f823e4496b92cb1f9244144fa52db803a0bea96bd1b325861072965c173146612a447184c0a2974b2c7e451398f121cea7e9c165068e14a431786828127024c3278d1b062a1a0a79bc6850cfe18bc18a852890fb0a9c30b45b99e522732049c09325ae447c49240938b724b5c047832101264af47e9887d081628a479b842f0b3218cc31a862d03ee1b1a79bc87d145205cc30b8fff229610fa514c5a10b360ea489c45b9a5ae024c79b849107f227b451485b914493cde96b83f914522894511863d1f92173c79b47878f0e3fea96cc5cf0f861de4334872d0ace4844235866f1f5e184a80cd0190c2d4b5e96b832312593f4e1918fd2a5af024c96b84910aea05cc96c911d02ca06d296cc0f50c2d4b5e0498a410c7e101c380846b203b183c80e86169fa70e6c246843f0b321a5c31a8fd300da4b5a8a5c3a922954b5e1cd843f0b321684319862d00a21b1a96ac0d1036916e62be85b8a39b18fc8e652d3854e035a2dcc60f0c2e173c14a85b8a5a312442ba52c58ebe1b640a6526d8c6e0c72882c63f220941561539054a2b318fc7e491058cd2173c396926d0c2140de246860e9f2b12443074f379f2a1c02778c6490cfd1e4e2e7860e8b731e4c2da40938646024c49280931452096c04983210b71332e02880ac8b730fe44b88a0f144a025431e8fc90f86173c3a5910481270c8c049892c88571f0c3e0875d0f0645642c940938642024c1fc825b12f1024e049825ba3664b120efc2170c21024e19083f904b60c1c2158a17071218fc3e187c11f921d2c3c18279085a332c04a8093038a077c8be442b8c7e28544ba80950cd21bac95f817884b718fc77885b90cd21f0c50a89750b9e1c243a5809504b610ac14a903694970a5495b4a199e6e091a4bcc63f12f2292c50c838922bb02548ae52cf8b9e0a5430852cd866e3e6a965c5cf21014b268cd89d2a58f0de42c452c5882e4b0e22b904988c6183a3c9d0490f254b068d98416a57f053c88e504588ae411295ec4bb02ce14a295cc457082d4ade2358616a56b0d0c3288682a56735ac6b683cd1ae94abe2368700a5570dc422f8416a553293c7808a5aa0e7118c2fc47d1a0e61f42953d09f14754a962be9000a5470a4c30a52a1812205e294ec9fb1f0627e294dc64f0c714a660478f27099a133c1b5812100614a5e2d185a714114a5620e8457087d37b60478031025237b2949c0d306a94a4631d863d149d05fe0bf8572a4ff0e6493f810709a54a2e1979196910f0084443486f804221ba944c337232d49fe1cc812909a549f60698146a4f7069c1a9527984ca0d7a89ec715227949de016801d025d123e24780d6a4a7008c9295273896a00c2936c29506bd49ae80b8f92a4cf12442b852558c8e0cdc3395253819e1072924c379083937a632584f48b7737a430c861b0b761d9c2904de98f76453c3b08de8a47b10748d9c37923653cde1408f36a42f0df47bf51e3834a04340b551bda2263e4a8dac0f7094946ce1b58598a363168c93f51af94f610728d6c4b7020a13fa8c2c83302f93ce679c9026a303083c115517b8c9618e28bcc5d116a9409e2549026a1d700c415f90e9896e18e2862c649219531f628984f498f731ec63e50b1896e050c8aa509f8a664842814c0e52051425624890eaa0ef120c822c4630c2940e606881bc991b32345ad503788d61852808c0cd0061401e839875e9fb30e7421f4fd3891a)) (q (ReplayFast.packedGroup 6 0x35a4d6c9ad24161c229d8c2a10b3618d4316858321a6083c026830504554ebe9d2860f0a4e115c25049ada41626b29b5cf930f561d5c9b553ad8c6a18b49a253ab818240e2998c0d326664cc29d4c057025d4e9e8eb936d00614e969a8860f08d217e29bdd37b165d4e8e0d0818ca74302f406784a0a5df194c9775387944604dc518532da2d61f4c27e4c5d8a764472440c88118b94bb61cb84af09a5296e9ba92ed18ce072c9c347c9a6ea1c72384cfcf265a2b9451d8a45066a1f2212ccfcf0cd21c2452d82589797023c5e5539fa29a149c82292c0a0ef46cc20d907708394e769a99236a73727b409b89eea7331c5c4ea900f137d4e5e19789d2a653057c99453958502092291bc4b3246d4e4e289922ca7230a0414385c6a71f0c8c9c5d38b0e392f9e1408244974b2f9c5d252f7817e4bda99fd34b17734d6c3084ae595be4cfc5218ae4974b2e945218bb8a71b072c12541a5834a04340a3538b8afe45949ba5389834e05c23f2d3370fc92f2e1b58030935b2e944d68bcaa70f0354122533795d235ca976c57f0b8e172c2f18c67a36610525f3d33717052ba66e8814918cd26b65f38b6317064b5c5dc47c9935a14cc57487c90c46471c5ef49ad933a26a44d189ad25d94e163ab936b145e28341c18a1ea7070ddc20a52eda5da265a9c0c49122d14dfe14985f8a6fb11941e35367a6ce26ea9bdcafb065e2af263ec62d0c6631f29bcc1af0ab603541a95377866a0d6a9bac57f2286172c0e59360a6e70abc91b4ff781a203541e38ff6a6e3434484e8612a6df12dc08b4ecd9d9219bc766536d8976057c9b692dd0a594db62938529082e057c7b2535782b614a29a5c61726ae184264dc03919354cee99d934a94cb0cd453247419d9a3a1c75e8ec306ce16cc3a0536b945e04dc51e5369818202fc1a94a5b93ca08c452d536797ce08c457d4f0d9e1a49bc78d536587a20f74650536389ae137c0e750e98ca643a29b0c5cb0bca09129a7d34f08d206a40af855aa6bf0acc15a8030a1ff18ec93f90fea6a70ae49a9532b80d60334995507580a641d2171c2e30c714d7627384db0c714d6e06080c30bf14d662a38574935b26b429989a8a6af117425053558ca60ebc1b48c7ca6a70aec018535188b612829a7c46920c603442fc403d8c8600f277ec0631df94d3631084bea6972b2c19d8a7ca69311b42b3534585ea4d1417c534782be14b29a2c1ab06a54d0e32984b7057618e29a0cf2700620484267532da65a2c7299fcadf15b20e0c569533796c60e0c5d2532da66e4cb247ec32f11f94cf602b83af025e0abc82d4ac195820cec539533b866e0cd45375339828a4552574cadf15ca2b6457492ed15a54cde58d853316394cd6084810b0c714cce06180d303794cc60b8818ca65f06f40c6532d961e2c6c58a92ed16111bfe0e386fea65701a4065835305e54ca625d8528a64f151c0a284fea64b26fc19d89d49437286c2368a08a64713ec85e84f49577190c3228abaa643168c52a531f818202fc1aa531d94be169450545b58afa16d298dc22d234e089a2c8c5910f814c6619b8358a62f18f48d852f187124bc298ac50722a14c4e92f86728fa30cdc3e89254a6230cdc8cc52f1870e2cd288cc3450bd21a02249d1190cfd1206249848101ad452e978914aa61f18f490847678b6a1d9c28f530d8726134a8cdc63d23354c2e31e9284a5d3140c8a452a5865a3e6a87dc1e503e600c23cfc48d087d16463c190fb0c3e1642303c63d1f2e1eec952879f0f1a181c12892e88d6309b4358530981ca180413987a496670e241c38b32a4c30a6493053078c7a46628b8d1710ce9425e02a9096a60b192c2828660a60711c438053019f2e1c9c5f952ff8c7a3e5a974c57d0b6d1b6636c877c9e6f0a648cc8f97065a1e7c79b8f8ea3df1a442be91ee891f18fc908447f88fe123a7d2d2e91f494bf6181924ea5f7185c10f83f0a5f313e427d84650ab54bde06984a0a5eb173c2988ef08c130a6430481fb0b9e0cb47c752f3896a4a6a1a8c3f906a10dee25a83c306f544f689e851aa5e3118420c52ef896a18e27c1c63b1f051e8614c87a08c130a643044f9f9f3e157a976c38308da4bae7d08136a5d31d947c88136a5cf14c4972c32d1e5d4b8e9148598a5c3174492a46658c9a142c33252dfa3664b762308416a5b7179c243860ea5b314c434152d789520fec1c1846d097e10a43a4875aa26f191489b8136a587006c01783aea553013411445bb87f616ea3a5c7c308da0fec3a552a783ee168294ec54f223d4a563228a78a5271914549506fa0de3d1a8ecc089011e02ec06491d8a4ff190c3228ab4a4fb11c423a89fca4a711842318ef0a46b16a4503517d8a0a48ea3a5c74b08514566255929a857f0af415f8030a2973ddc20c927d09fd445694a843ca20b10f407684a4a13f0a641ac509586d6105a813c2bd0b0618e279cd2610ce53cde2e786069e033e641af4ded86d6106a2dcc4ab0b7137a602780a48127024c5294a3788ae4b0234fce9f02ed05ee2c18598812705ec049925306464b0c20e802f005a00741bb8dec82f7024c256817b0d3e4aac2dc469f812605ec256869f22d616e62828de882f705ec51b85b902f60fe478092d72522452c5274f018b7229140bd8a6325ae4a449534793809e03ac05245b98c761e4c95a8f970f56) (ReplayFast.packedGroup 6 0x4140a1810d01fa0c141a78eb51d963a1c75e8e0b1b263aa41b183cd02a6010c1c5409f81ce05642cc85810afe1f2488a809f04b10e2e1c587310dc11d067318cbe84b3096c2cc85810afe445404480310d1e18b431985a10a263fdc63e8ba5253e3d7c09c82590282416421b468fa2d6434421b41598a26039c3e4825b072a41240ac85970d1e1d04994937d174b050c94f47418c5a18cc82485130e811a3e182868f01820a846f747419fee1a3c384c14309f64df427c468f860a083c38482a7044d056612d80e70f920c8c1ca904902b212ec0af852d081e092c073825b0f920e5482484bb02be14b42179167265205cc07e802526fa4e742898305069e3b147058e871a723af475484450106064c0a9827701be01947ed467585ee084c17e41598646096c33a824b02b2039c3e48395209203f4289841f02e612dc3478143021e2e94182834f1d86382c7438ea90c72054c27884f30dc23b2475e86f9089a145c941468f8b3603f4012896504b6092c2fd8305069e382c7438ddf1d5209dc0a986dd1fce260c16d8e7b0422083c83b937105221d0233ac1590b36096c07383230b624dd421784090cea09143474965a6a643a2347c0e7085e096c3e483952092144c01284b70d1e050443e80d68d1f45ac27d84f70ca64de4182820f1c163a1c7548ddf0d1e39ea0acc32304b64a1412580e70f920e54824837d083e17ec08a810d02b2144c97c86410ca60c141a7932d1d0e3aa44b282771d9a4df49a787409d9b13f484e8ecca50b096c07387c906460e54824810d0b36144c9969374a09300c49d490118116022405d80c5265d3e66045808f018a418c90c4e33844631ea5d2c42f209210724d6c62f0c62045a4b2d36b14c51f261d492a68ceb0a842f2861282b71b747f38b7881cf0ca40ad40a981ce02a20c0c581072e16620adc15b0d8e19d412d87c90c22185c24481810b3218cc2c0857f09a617e409080c7202106063e486750c2e1224308815b0d8e096c1cb8965030217e406380cd268125963e4850102b506060ad83970d8e1f2433a86172702127424486110646096c2bf93610bca060463347c982b61b1c33a832304b64cfc3088617269615fc9b08e33274203dc2cc8f3f25322f2c265815f03191b1e1d592a68ceb0c8c36393950f9219d43d4c58303ce082c15c81da8ceb0c8c15087c9135a056c4b283ab072e2e9409084cb0992476c0c385730a6219d401880690ca613ea33ac83b1082190c89887a91e5a19d4410833510c92e9619182a10f9226b44b2920702b526b62d08599042208749d649658f920c8c363939505420a9c0ad89ad07560e5c15080c9019e034c9a9835312ca033c1cb83ab01924d4c7b286530286454c572c21705f9296e17982110b3618d431682f692cb160c0f3820b03b51f260ad87c912ca16643198501099925964b2815b072e087c10e87c9054e07dc054821103ce0c8c3639395240e04842658f6523b64b049d747c992ca079c0fb86c705420a9c0ad87c90b3218cc2c084d302423d944d647c992ca0874108821f03ce07dc19186c7272a0a84153829502b60e5c41180a90f92048426591db17964eba3e4c0a90f924ccc4d6c5f92765259615082a702b616842cd83ab0b06083c384c30500fa08aa363c2a1054e056c191857f0b32166c1cb83ab2392079c52d93750822060641191f326822f2c06b84cb2652057c0d1818c82b70c8c8a6938b02b605ec95385a10b3218d4316858103021c244b286110c2e12242fc937f018e033410682fd02861b1a4b2c3232716060499f47098e12184430b935b091217e41488259860a4c6a0c0c15b0b3218b431a85a106460a84108821d268a056c2cc8323229a4e2c0bd92a70b4207742c082950e120a9c054821d0422087c150862d049606040978105030e4db44b282590af243449d7425984b2183c2ba85430bf10966868856909fd06063e4818118ba09623e4c18d034a4b22384c823274e2e944d6927f0e11056e7bd93a902b63e643e486171e8a4534572856f0ada48b2572c15b06464e2c3e48617091218442fc907501a23dec572818c9f331f240ad861709121844191938b1e820c1411682910bf12b960b8853b273d056e19187c9054e472498c82a11ef64e2c8a693a91f324cac572815b030214b496f852882b70634045815a95cb0c8c5724f999ef64ea419187c9054e4724150914d043a166c31a862d21a6005c00a8ae502b644440c0853d0a51056e0ad818c95cb0a547e78ae51f324cc2572cfcf250a2b944fc9355866a07ea12cc259270a1c9c998c35f165109667e7928504b14c663e4832327164ec40ee859722ca0a541be868d174a4c6412cc25912f54c6689887ab0f6a1d5c396835f27354b260c68881029e23ac47691310f561ed49cc872d06b24c64477c33511dd056e0ad80d7091214f42ba4ba59f9e4b245d247c986464e2c99f87c906460a9c9c791c905420a9c8a6933103ee4e949aa53b5835e0d4a9d7cecb1d7a3a1c69c8ca71d8639ec22583d501b609d469f533185420a9c7bd914d0b3618d431690d300ae4ebc2fc923f274a149c99853afa7664ebc99853b38942183a3e4d3b306464ed42cb91650f924cfa9dac59b0afe4cfa9d9cf7b229a0c8c153938f05424ec40fb859703ce0ebc8b282c10052416c3208823135a149c29690df0352)))) (q (q (q (ReplayFast.packedGroup 6 0x23c046808b198e321c6278c75187609d40e382530322040c40c82330d621c0c1fe86df02ad303661c81be92a331ac4a88c0d04a2304a4a8c25304aa31b20dfc1bf118522fe18f8820837f06fc4a88864916b031c06485f9117e231c42588bb0ba20cdc65b41bf8bbe22d418381bf0bbe4f1c61e88ba837f3e3c797923b0c920c1c9e380c9018e02ec012802722260b0465085f30c2e15a40df8597013e419c2504ca1818e009c642c20f045131de05d801718ed31fe110859a98ef088403e916307da1682639c089011a48222efc5df116b22d44614c6f818e03141a64c39818e03141aa48b5802e02ec833807c8b1b339c2c68cf2910b02340458343129d177e2ef8797a2de230a2efcca10bbe1e5c44288bb116a254618f8834916b031c062835718792216047808d0b911e5e463884b0c8e031c06480c5011a022c2e785f9192e18d41aa831d10ea4c4c43245df818e009c107808f011a19ac61c888518de31dc6578c7f08960d9c13c85df116a22ec3cb90b71ff222fc2d283b8910b230c91d88b5011e00a400b808d20ce141444283b3079a16946428cbb198a09d422583670b66254261cc0c5011e01fc0148025002e02340458c73116a230c91d90670a0a22141d98147079a16946428cbb1852313461c88bf04ea071c225860d0322037c3e34c73818e009c10788c3247600a400b90670a0a22141d983cd18e539e628283b2992f023c04685ca987b37cc06380c9011a16c42fc8c3d192e212c463833b10c932be63785b318fd325e64185b3196d30f60638027041e023c6578c3d18ee0b6c4254c5b8956140427d4c19819203148c9855a8f471e8c8238bdc81bf031404480df182639e407286cd1831037e06e80df192e1b3462d4c6b982231ac12b8c809943230c06380c501760094013916f041e212c63a8ca1028e30ec16d8cad211e318a9e7c48d073610fc2d08fff20f94f368b590d108754f2e017802d05810ffe1d283ff22894f2601684b9265714b499585268a7b101c29e8526a78f02340478380a78b153c8405313866a4c4c9bb53c38a0e435209dc0ff02754f060e1826f040543b621a90eca77f083c11253bd839640929ddc6e7205d1cc63228730a773155c86553b78bd218429d9c38b0c1d4ec624d86168173039405c476787f61d9a9d7c4ff09f2140c84e53ad8bc24e9e30780a90c210dde1bb852308391fb629687ed0a4d4e968e28246a137006c84d53a1809e02b29cfc3a5099925964b28030871711a41c5539b8c9e1564341539980be4e624bbc97713c208c4529539980c2019461d40a99de242ac7c74047808e02a28b4c05122d14e3e2559149099a015c7ba538ba40e14049c2c0570999381619d82ad061534567028d14a703124421b4fe5811a0a343f24ac984f63f9253ccb2915920cec53c537988a634fa9b6c0db00e54dae09885f308d21a0a792c28d04991c96792832f0e49497e1c2858ea44f497c9134dfb8ae203dc2b94d199bf605d468c4e0582ea37da3d8c1751c09182e3d8860aa6b30cec68b534f84ce41d2998c57f26614d1699a8128a67f040c0aa5331a7224162997d1c50489367628a816a9b2f47147c04c25984a365c1ea8d9ca12b115c84a531b80324c6a996c2ad06194cae0d48168817309cc05c531b805a0ec298cc02f005a0b0482d52f9928616944af52e5809204ba96fc0ef03794b6692186fb0f1616b2964d0f307724b16006928580221f1a4a8c3c112a21762926c40f0a5948162218478a3df01640fe51178606487a889c30303ea431e863859a8b23168c31e8590949718cc294852d06f24b723afc75f0eae1cb43b9835f1496159a888d2c5098943a6327867f0a9e43762308414a0ef18dc31884f8a0931294204843ca08b41142f185c4a04b01645e54ff78a9e43727f4cf9724221c9c29892e506b53e8e31e91ee9b0f09bc6c34f39833a022c07b8fe8808b06740b4401386ca01140094ecd80be4092765c08d0512035a764c44b06ce0ee2762c249048a07642e24ec3833204f275ec3ef01e615a49a840a781da115c21880a7003a105275ac57f0b8d3a6e2f086109d0f17842e34e63a5b21582437c32d25b120e60708072903b14c42b047e18fc2192c41c47e1803e005432a8e630a6220743f0886f0ca646442818305025e372240ec6550ca62074327883c903b207406680cb017a19ac19b8355037a0c147204e638c82129c4564e0b879e3bea6f7c6531bdd1ec63d886569bdf0bfc9264ddf829231a26c9c5e122851a4e0e18693183d34e61398e9a867b064c19e4cbf810e48121dbc63f076d329e08d913298fb192433f82931e5d2e96024807c910f166412d922890ab015c1d747e581ee4032398d1130cad1b9e2f391168dc312a408d84c10dce3ec21c5c287235109666c98ca70292377a0acc5331f45039e02980570319010e193832901ce010c19184910c2e183c14a85cf02b221bc44380211116215432183351e71056607380430922185c15390190c1e48040ac854308c615d40c4843a82b344449ac80d68087039c3e4825b00860e940c085990c66134c090809f104600c204fc089011e10f2021c0e70f92144c021801f00ce01a405e80cb025e06f401087e48087039c19187c9083e096c0b9858b02b216642c0857f04961a3c021809e82a7022c047852c8087144c8eb929f0062) (ReplayFast.packedGroup 6 0x46a473447ef8fbe1a2c3f78c290ff23bec1e78cda8ff30f4c41547ef8c2e1f7c34582230fde3b1c1e58eb68fdf0f341e88eb28fcf38cc33347df89ba13b4330468b8fbe1a7c30785e32032185c3f38c7b199e1a2c3f987ef25a51fce00b8029278e39e23f7c7df034639923f3c7df0c2e088c75f47df8c2e1f7c078807d0446013475783d71d751f7e34f860f0bc6406430b806f23521f7c63147e3a2ca0eb23efc3dd0d3e183c2f190190c2e01bc8d48e608fb7084438e916f041e1f6600d802f07651e1e66c83d51e091a7e8c985110c961f6429888ad00da01a4010888b0a6613fc259887e8a2348ec8f385e1275a3bc430785310ad21f621afc63b03f50ab6156832f238d06fe64b863302a501be41a835f00de1e1c451406f837e0c9403793c710661a7a037c35f00de0c7c42d83270ffe1444429406f86be20cc037882d103e47cc19191f70ffa1f6c410435f906a0d7c18f886486bf20d4419835f037e4f1c192869e8e4b08c4381c2990e491a7e044808b031a202c45d91ff102d0d7e1af8025002e49a441a812510150d7e08c81510d3e01ba0dfc1bf0e06210c41a831f0fc601bc1af85a30fbe203c0a888330c761f9c7cb872723ba0d6c17f832f10990d7e0df8703108620d4419806f0c760224045835f100a063408c8125239e1fe21afc06f037e22dc31d8f970e4e1fbc3f981190fce0d7c42586030e011fce037863b037e20d418f87e30e061f7442147ef80de18ec0df870310861f0c3ae87ef0ff21306254811b09811c0e0df8835063e1f8c419806f0112022c8f98787031a1fe43f985a3100a1c0c3f747f38112022c3c3818d0fe61c0c40747f980de22642d18894837f06fc3efc32710691f6e3c391f310521f6c32a863b011a022c6b383050e06207c952894e8e071e1c6b183070f0e031c06280890116046c6ac83091a2e47ac1a9451190660c7c3c3851123e621643ef811b05fe359a288c787018e03141a691e50e0614448f5886c8a231e1c06380c5069a47948f58510837f475c4198869106e20d442f831f00de18ec047808b064a1fe40df899b1032204c40a41bf837e0234045888d10ae224443b41bf8112022c04a81bf1002227c43341bf811202340df4801812a023c04488a68ff3200c3ff8805100220343fc857d07f608c48a74871846221c242fc31f00de18ec047808d216e172446385cf0c863ee4432833510e920de4348833004a005c9e388370252209241bd3c710d220cc047808d063e0c9442f8837063e20cc047808b10f6266c40c881390260fec0a88dfe90f70c7c419808f011221ec4488095114a219c453c3fb1a39229641980890116227e0a88d0a9123215c118889090f70c7c046808b10e2215c43bc1511be921c60478089011a022c04a8d291a1a0fec0a8886690bf0c7c044808d1006223440a8095037f06fc68948378ffe200440687f907f608c471a4825905a1ff4412883707f6217a434c08f011210ec0379201115e11ac31d87008c5718ac6b9485f811e02240458d6f1bfd214628691509097481c4554845874a027a419c8331069210e03788a70b46227a419c0c5017646923fbc62124151f9e03788710b4621da3f1c06f10be168c43447dd90663ec23cbd2271c851e1e8f98025002e49a2358c39f1bcd01be03788c287fb03247cc41ed84623e8a037c06f0052009400b802720ce476a06dc25504a635e203fc63d1f9101be3cb83fd063e21941fe806f222e21e2037c0c7018a0ff418f834d004e083c03f806f1186212c181832f0456036c0f68817046222ec83286628a23144443d88448a231c0c197885081b702240468d27006a036c047808d1d16438c74443fd80fe20ec1fe916f10421ac419180c5004a051c06380bb0112005c0458129036a1e1c1aa923b0fba1f5406f83d50fce14448fb8d588fbb1fdc6ac4787802e009409480c5028e022c3c391f722fa1f8c3ee87f7829236f23eec7f7066e1f723f1c08b0fc51ac641080c5004a45bc0a383fd018e02ec00b808b069a1ac409481b50f0e47dc8be88410e061f8e6df91e502921f523c3c08b1ab11ac60128089002e022c3584703866a0cdc42143fd8112009400b808b07fa1ac6358818d025e47cc8be8c190b711ac606280bb2329177e1ea868a87fb031405d81b5002e009409480c507fa47dc2ef81470a0a3eb22efc50500de2ba491d80c7018a022404587d50fee3eb43ee83550fc6162e19b8d1687fb005c0128129011e022404587fd01be35bc0448ce501b600d48714297a3b20e6c04f41bf90b608c4452407f8f2e01fc2ef93c7037e0a5c1fe8c6f011a219442588751176205c118832f19050ff62ef80bb00fe0c8c18f81bf018a02240128017011604a40da8c0b10150a5e2ef807f037e4f1c06480c7018a3dc4151862d0be60c841a68681116a21d20dfc21f0446166c3168663118501fe2ef81bf00fe31bc18f80c7018a0d5441d8c77249d037e6fe8d6c80ff06fc637831f1076177c63981bf18de303445f8307018e009c10780c5011e01fc012808d011648ec0a380df102e1ac414b8c93192a32046248c71186e112c13a81c703221f1a14bd3990bbe4f1c2c5808f00fe0234045829704a60a641fe8c47191230d42d5819108961e1a358c08f011201fc046808b1822305c60a8c091826303c60381c70896064492543fda732)) (q (ReplayFast.packedGroup 6 0x240058ff08ea31804072826b051e0a2c6748ceb0ea2339c7f98f6d11691b3e1358283050a33a467881c705b608243678b7894ff18048144a79929e33f2177cce105de33c253bc0f519c929d60a38ce094db06640ca8ce119c643846724a6b80560a3c453820e94d3229c7914a6599f2266e1f28cfa929f137467d493d8b6209322b4c56919f509de04282771ff5241e82d917e85d333bc1748ce08ad7068c2b592de91fb0f4467f48f1838609bc072846908c633f467b8ce5010e111403288b71d921cec7fc8fcb1ff608240cc819505ae33848708ce291df00647b548d181c601ca2d6ccfb1ea633cc1b18d010e1a17f4676821f0b59231e67688bf844633ba45dc70d19fd22de1e983cb180a33ec7a98cf2916b094414e48af85d233ba2d6ccf30b1a0f347f691390b590dde23083769157067467248a785ca33ba452c08525751d4644f875091470044920489f81ca09f41e993788baf10bc84a45af80de33fa23cc0af1fe61bec39185af0b6611e467b45af865a17fc13790a10bae11543358cfd035e16bc0e38ceb0516227c10382d706a916be2ff826f17d6080c37d878b1f6e16ba44fc6fb0f16400c2d742498bfe09bc3c480850106002c6758ce31ede080c18d828b049e1bec12487230b6217623c4c26f0f8e4a340e38ce704bf097c67546778f1219da23cc18f016a11e4235888d1133351c672488d88be01b42ff826f230e33ac0e38ff31ede1bec7ef82510e461a8c67385d90b624aac2178cf321ce1d46602822119dd11e605a8cf90e1a33d423c8751111a33c23a8c19b032633f42928ce288f30dc422f85ff1e96107420f85b108f242843b68750911b33e43868cf5111a338c0c88195112b3384448c4ef19f922362928cfd033233843958cee8f13000400592228d73021c22186b88e1b223469c83d104e61804072844500ca2fac44883b90e763fe43c4876d0e9e16b42d7870d0bba11f497f87bb0f9a1e3487b8ffb067214d479e48918c0209cc07283d1088a019400683bf0e763fe43c4876d0e9e3fec2d785dd08fa0ce429a9002911b0f44222870f1ff20efa445cced04e603941e9937919d221ee43d887f842633ba43dcc9b19cd21de2708cfa90eb19f41aa4869831e3394834810d19c606540c98cfd19e2423c060931f069a151419181b890cf139467d486586c6114c1e0485f86260ca47c0485ba0a213fa42cc0d70dce432c22d861490af0a9c30b80f3045d214e1ce807907ed213625593ae9033206453c8af7065e2ad2425caad16460cbc5784843908629dc19d8ac690870cdc19a8a6a903329e419b881889db138c26c863889d313a427681d2906f157c47e8900906704e4117455f8abe23d2415d33b26f5207e40f825504a2341a40fcd0304a6375a40bc51b120d2056279863890274d4c8a9480f828a203632984f89007234448b811b12e11f4668a8d668f9f309c5e745498a92432a34fc421240919de13e86b88b17069c08b456586d60eca13cc2792311157e47788f08a374b2c49941dfa60a1a2c23585310a22192c330856922de077c5cc851b16221e5c548451b962615943b88f2d1c862a4a0efc64b0cc60c0c2888a590c9619843458569260a198c181916f101a200c23585310d3e14440ef8f4101e63af411192132172027c308922f087a3d5c2e783f90fa606344fa855f11c6146c3e88a9a8a3712a489a851a8abf157c254851b227a1d943b48f910f9e04dc92a838714fd157e0c689270b16271a0efc63f0c96198434585690cc60c0c8b7846b0a62077c14a855f0ac627c22afd2630fce27220efc64b0cc21a2c2b4866309ba0c0c8b781df101a200c23585310a22184411485cf1c724d8c33b832313ea203c2af87711e5a49544e6480f9252238450189c902360cdc612467788d6204c0a788170652099c33b880f14ea2b149ac893c8cef19dc3e78779102a345c2af8928902b157c40a4817865606349a790b91c11204e40988170abe1dc479686778cee495440cc33514d9205e40a86770f9a1c5c4ee900f1391205619a833714d1204e4f8880f8abe1dc47968a790ced077e325866303be19842f284d703a645bc107480d8ad203dc0d181bc9017044c0b44803a2de1a2c3258663100a0b3c982812d0646200c02b93a926324cd42bf83b2900b03cc5d24803a172192c3308663260a0b3c096818306461a2c2b484d708b61444402801b0032015416088030c71201685c864b0cc2198c98282cf025a060c19183290d1615a426b845b0a2204bc015933503fa200e401855b20c649342de8fb30941200e235853101a2083c1148295100627c45239263152229a431f93549007200c93c85649007157c3b992ff13e5200619b8a648fff2a64570832f162d1fce9c887ef8bca1842345d1930d1614c45a38617052a2c0c3f3d2790ac11a2e30b87ef0d161f7e07887db809a01f2345c60f2032185c3ef868b0fce1fbc3ff880107aa0f443f981af035232c462885050fb631e413d82db16f21b443698fcb0e7a3f041048c8b002217041e0844b19a11fce30787df0c2e1f9c3f787f30bc6406434f92d28fff200c3ef868b0ffe0f541e88c3e8fff200c3ef868b0ffe0f4c62148038c2e1f7c27087e690031a7c30785e32032185c3ef868b0fce1fbc3f991a90ffe0f4c63447ff8d3e183c2f190190c2e1f7c3f387ef0fe6) (ReplayFast.packedGroup 6 0xee43cd83c900fa3012200c10d19c6020c13a8441127a33a403186bf0dbe1b0c37c82dd01fa00ac67b8401049a0c1c5ee840390ee33f2200ccf71a021104041827500c61b0c37c8ffb1ff21b043b685b12286100c28b8cfd08ca116c67a8cf906ce17641dc846f0801100e220802d00321014201836706ca107c67a8cf307620cf61f08cfa85bb110407e802b08ce11a42318cf519fa33dc28b8bdd06ce229a16cc93d19d2018c0868ce3010609d407e802b03261e2c6098c170dbe0b64220846708d2118c3618cf519fa33dc37c851717ba0d9c18487af08090b66012801f01ca035c60b86df0f16304c0868ce3032624f46748111021e03f4016802b164613cc16c8cf7184a49147af8ceb0a2a2a6a16cc02d0f1613cc609810d19c6064c49e8ce9021e0444012801f01ca035c5918c170e421b7c07e802b17d613c492285f919d619ac33c8309067a18e40ab82dd05b21462278c0630b6213c431c85bf0dfd13ce3c58c13021a338c0418275032624f46748063005a043c0888025003e039406b8b230d861be460b86df01fa00ac67e8c3719ee145c5ee830919d649142df85b10c7210141b384f319e930de6718c25186b14a420e4c2580c616c42e086ff8dfe33aa591cc2519fa11442268cf519ee20565918814984b13bc67a844519f230942258cf6984b309424a923f09e218e260bc78b182604346718193127a33a4031808304ea00b435f8c1719fa30d422284ef19e930d63c5810d19c6064c0418275127a33a40318c130d7e009400f80e50882309e44c80d6984b17cc2fb85bd183319e431c4c17888e114467a8a652139304e00f802501ca036444680d708ba33e23c5c10d19c6007c01280e51a02304c06c888d01ae33e422c845b08ae33d467e8cf70a2e1e2a3d7c5b1248a33aa3c5d1b90f161eba609cd01021a338c0c9893d19d2018c0418275182630567fd8ff910ce33d494283c09827043c086845508a633f47bc8cf4927b22bc015820e914f1014183893c84eb09ac0158275041e09d42ee8ced04e2229a608c02b1cee16f49a14c0f97ba33da606c13d1ed23b22604c2a70be50c4e19087e9063909d6674827b04ea33c4675831319d20394135827b19e209d4675827d1a0200ac12685bf26860d32591c4630b7a46da588c19b10d20b9c678447d84fa080c37d87530e4611f2564c44908a6113c67c8cf519ee023c3ce494f850e403213fcceb010a09443d240e5929e301407283c904fe33e405f807d009a33cc1eb8cfe929f039413f8cf9118f0f7467f40e584fe33e40728447164522ae4a78cf481cb09fc67c80e5111b038c46340e581ca33d44468c0511562b161f38cfa9157039467a80d3017e0f1c00e807c911b039467a818f01a622ac56483c722d60da467b8cf3010e2232455cac5115633a2564ccfb01ca33d45628ce9031e034c06883e119e619dc01d8d011d9a0214043808319d633dc67185c1034e4e6c2fc488d80763b32072c88d19ca09fc67c8445158a33a4072819d034230146718cf101c61e9a13fc27f118d15be2c68ce48a6b0b6c60f427f99fe2b146748b110a6a33940cf8ce1034233c45648cf501c233b406980bf04fe33ec68083e50ade301e30684a495930b6c1ea8ac900223fd229acb11158a33a40c7853519ea0f5496488ab84f6301a29acac519d222ac67e8b11031e2bc467b808719f614d46788e930dea30242728ce0981309ec16d8209001e1af233bc27d0ced2c464558cfd08a22c4467a4c078a6a33c2588cb11164722ac67e4b11889a33dc578c99b22d52b160c78ce50b1a06740d181a1180a33ec6718cfd19e2020c6778217042633fc6768ce701c209c401c88bf19f22b147668451089a33d4563ccf707ca45aa562c3db07aa33cc7a28cf4917f0f7445f48f181c2231e672858d18090a7e139829e914f229c67848bf888e3b32455c1a319c91e2e3b5873884ff09fc674827d0f163384672819d034606848c18cfd19e20b6c10386f71ece3b0a446cce10f17067c672427f8a6a09fa2b5c56b180909fe2b5827f010622ac671427f980a33c413f818f19de339410b8213034633b467f8ce719fa038401c84551d9a0f541ed83dd19ea33cc7a28cf88e9f021467545dd842e33ba14fc5ff053d14d60d08ce488f301b403780d7230e09ac147828519d633a46768085038e080c070924b0df611e439183dd214233e42d9888d19ed11f613e844108ca116422f85dd19fa33e467b83dd01c61ae429a847c8b5b03d47dd45ab88ce17ca10cc219117633b22c6c0e50ad7086c67740e58b1a33ec0728cf507ce3dac00e909c81cb33ec2b58cfd1ea633cc2c68ce919fe01bc0778067079a0d8c22883b90e763fe47e5874f1fe633ac14685ab19c2067c7dd87e508c633e467b88bf19da0394301869e8b5733a467f8cfb1ea633cc1e683630ad633f422883b90e763f2c7f98ceb0e723d9c2c685ab05b633bc67882210446068467388f119d916ae102800f1d8516362c68f5319f5163667d8d01118e33cc67f8ce90b5a339c2c68ac524860f241eb86fb19f21e2c2b785ab0caa3c0a2d6ccff01de012c8d38f5b07ce33e42d68cf4918f33fc2ff88c6958b339c2c692d8955b0f241ed83c706d233ca478c28d011a03bc0338fe519f223c406b4a9b8612055a548c19700c20b6c5488ffb0d7a1bd400782089523))) (q (q (ReplayFast.packedGroup 6 0x33ac1ab8cf68b5b23c41e0c06319c206641888cf504ea0b621abc4630b8209340b3841c85b343cc96283c080230b640088d01003e00940728287182619ec0088d0100c633840c88083062233d403082750882118c22e86c319ee33e439e835685b30044680806319c20644041831119ea018413a8ced11e219dc361873d05b2118c22e8cf719f20d5e1b388fd07710b6667688f100c633840c882750106018433b86c30ede1aec7fe86df19d216b416d8cf105ae0b640088d0101ca41ec67e835719d60d5436f8ce9038e018c670819104ea00b4072866b0a72145428b8cf7083a16c4846435780c6338407280111a0233b416c85ad05ae1b7c67482db19e241ec67e8025003e035c478819104ea020c03086770d861dbc35d86db01fa00b41ab866b0a72145428b8cf70b8210721abc0e526b60d5c2e08307181d19de0318ce10dbe33a42d682db19e20b5c67682d9002234041888cf501ca114443a8cfc8b5b33b416c831119ea007c01280e50cee33b447886d085b323c40088d010dbe33a4031814f135a33840c8831119ea09d407e802d01ca0354149828d19e233ac16d830905b21b440ab84510896111428a8cfd19ee33e420e85ed201612dc80440118dbe33a40318ce103220c4467a827508a600443608ced11e21e2c16d85ad19e11b06008806319c20a043678cea80230c4467a86df19d2018c67080fd003e009407287890022036444686ff01ae33e416d845b08ae33c467e8cf720f21e8a008c31119ea114c36f8ce900c633840c8808300c209d436086c31f961cf4008478b862233d422986d08f130c4467a84530dbe33a40318ce10322020c13a82d70f8a1bfe1888cf500c6338407e801f004a039406c888d01ae33e422d84570dfe33f236fc31119ea018c67080fd003e009401580e50dbe036444688f119f233b4141903f20b2083c22b8cfd05ae1bfe7418cf68dbf053c36f806319c20644041831119ea09d4677821b19fe408460246df862233d4031802b08a63404148820f05764dba368c06319c2020c0c880fd04ea1af233bc441088a309a2d6c285051633b467588f1114910160318ce1003e00940728404862300b433b83c706222992202d0ab01f233c481f82db19d10c4653c888d005a19dc1e3806319c206642238311158a3012188c02d0cee0f1c1e484b7080a0b5c0318ce104ea039467d83e119de3394679803b0d5233a416d85ad19e234047668311052602141a681170d7f0c6c67546a984ea3c8c67580851d9919de20282d700c6338401580d50186083c67482db19e233bc8478ce48b5b0f245628677180910160318ce104ea03f4202844108ca117c22c8cfd19ee33e40cc8087111a1af2173ccf901ca0b9a202c02d078e1b7c7b386a9158a30143688ce90b5a33b467d83e1080a33ca2d6c02501ca1afc141903f0f3a2b242d68cf88da32b1460286df1ece1aa43688fcb079209d439086ff19da02c435f46ff879209d437f80728e4320e437fc00504111b7e0318ce10dbe1be60cc8a788dbf018c67080fd02791afe0318ce100c209d407e802d0d7e0a141408cf119d6065c04290231ff6223467c899b078d1afe00f802501ca19ee53b80d68bb3177467445ad8886340467b8c1118111466232845f19fa145c67b42dd85220b72202d0e719fd0b7610782d716f10b6636e86f5038e044616d820880c709d407e802d021a043c0888ce301060b6416e84051a020a1c149828d052233b46788ceb19d223c418480630a3233d42778cfd102a33dc5ee844d1fb5146616c84051a020a44674828d19d6071c13a820305b21014680829119d2018c0868ce3052633c41468ceb0612071c1438ced11e20b7406a808304ea03f401686f30dea3ff436d8ffb046e055c22585b10a3110162d686f305b21014676828319d20a0467581c7248116b60868ce305b21014676828519e20a046758309050633a40e382dd01aa09d407e802d1ffa1b6c11b81570b6216cc28cc515083a33da202c40509e7219c67a4405880a33a42b78c0500be043467182d9051e33c41448ceb11e2030407e80e508a63a740b981b519c91016478887719fa115416e8063021a338c041827518290046008924085bb0434671819508050b660868ce309e633d416c819511210b66012801f01ca0b7406b8ce51a8e101468085ad19da112406c82d919e224f4674810d19c6020c3c444f3880a3404012801f01ca0b7406b893d19d209d42798ce4802300441e044f381b216346a384f1916e4de4602440581ca0b64678840502860d52202c025003e039416e80d701b20b64678893d19d2018c0868ce3010604440878275005a19ac33d867d0c7233f40ca840519ee113428b86bf0ed614e2202c5bd18690b7649e8ce908020b7467581c708820434671808304ea101467a846519fa06543e3440589e233e449e8ce908020b74675844100c60434671808304ea1014680846908c633f467b819511fa413a202c1c70882043467182750032490437d88a50e7a06542028cfd06ce118467b44f188020b746758441127a33a40868ce304ea116c67e819511491006072888d19f20b9e67286cd19f50b7616c8cf105ba33bc173886885bb110449e8ce900c60434671808304ea006435f86c11ff61b0c36f8fcb1ff21be416e8d010802117c22b8cf519f2228c202c4410186) (ReplayFast.packedGroup 6 0x66c44a423380462bc467a421988f233fa05accfb004633d405a8cfd088e11345638cf8816b008c13b406389e6008e03180b50045078e16b800d01ca04d453a40638ade301400888f1000633a4137831119fd008e008800319d209bc47880231a02114c16c402380c633e4008800319d209bc2b78c05052a039467f845d07aa0c3c3df87b919ee33f4672856d004633ac7f98fdf0d46439c67d8cf307d210bc25040239fca35042e08023110641f496e40638022000c674826f0ade301447883d3088a34fa001c011052a15bc6028003052234040f18cf900c6080e4458cf480c7086400182911a0200440f18cf9051e33c41448ceb04d623c42b78c0519fe0f741018ce722d6018a10cc0030522340400881e319f21804224828919d602141478cf104d6031c03588f10ade30141e4820319ce072445d8cf519fe29e42b78c0500be00340cd88bf0ef600cc3a682ee8407021402f803904a2071403986a30d561bf43888235046609f414d83330ba61dea0f1c003051233ac1488d01002223c42b78c0519fe17fc43f8ce703c609f42d885b30e1e33dc35385d721ce33ca031c1c9002215bc6028003051233ac1488d0104d60354063806b001a33dc2d9806321ce33cc02c803106d20dbc67a85cd07aa2d4a001c06b01ca000c67c8feb19ee08641018cf48433000c67c806b01ca116410c4203800633e403580e5040633f422d82198b5e035a101c00319f201ac67f80110ade3014072806f01ae117468082730f7e07461018cee800701ac00882950ade30140728cff00de0f7406b821919ea1c3468081d108d2118c1078cfd19ee0b5c13a82e9181a3b24001873d0d5a065213ec26d1169080e588819919c100460088cec832b0f4c468401199fe15bc602801100d601b42008ce919ea0f54677821d19ce070c01c80730d461ccc7ef8203016e0efa008c5d9002234042b78c0501ca09f40ca904119d610047f98fdf0d460ce467a845306210ce62b78c05155a15bc6028073007633cc67d836907c20f1a0cac27d00de15bc60280e501aa1104200831119ea1e74232845f19f233f467b85fd07ba1ae423e81950336071c6718cf119d60c6c12e81c319cd0c461ea8d3e802301bc2b78c0501ca00441438cf901ae2234220846708c611a467a8cf719fa0eec043873b1ff23f2c871803919ce08446748e931fe6097c67842ef80620b8e1b4837119e633dc1eb869e84f30b6c53a427789ba33d20e8cd0108c633dc2348cfd11fa0d9c0438065111a11040e88ceb04da3f7413a8a6c843333b430188f108ce117c6808cf7043207240e88ce7231a33aa10cc45f19ee119467e84671a0223c4006820f04ea15ac1ee821884eb06640cd82ee8433017c0438273088229fc766919f00660da47b241b78afe167a0afc08719ed02be0a384db09ce0b8a031c0e500d63b2c67586ab0e221a8c397805f00de035c81f8291051e33b46808cf111e217fc22790f1053e0ce413c401181f2253a006c02d062233d40088ce302260454006844108a6114422584451a0233f467b8cf90a4a10742de86390cf215a43e9400d803e0094072800d19fa018c0578d0108d2035c44c8ce5062233d40af8ce9116e009400f80af1a02003467e838b19da16346c38c04815f018c0068cfd003e004467180af19da417467c831119ea057c674827704ea33942c684f0815f0c4467a815f19d2003467e8063003e0094672858d20ae301444f8cf880c7057c674831119ea018c6708275036e02bc10c8d01152233c4142828b19da33ac3a88ff319f21bec39e91b910ca33dc79f8cf2815f03540af8ce9001a33f40318ce101fa02bc44688f119f233b42028281027a42cc675421982be33a40318ce104ea03f4149828d19e233ac0cb82db209906de0af8ce9001a33f40088ce300c6338413a80fd0a4a33dc04381b7043234041498cf1032e40d210cc1b70022338c0068cfd0a4a33dc28a815f19d20c4467a806319c209d454891bb19e216cc1458cea836f03540068cfd00c6338407e80af111a23c467c8ced080a0a1c140813d1a0233ac365873f036d057e0af8ce4836f0044671831119ea145429287b719ed057e2c68c0504320a0c14782911a0203040068cfd0022338c1888cf519f606dc445815f19f21bbc7a14219801a33f40318ce104ea03f40158277043234041ab820f05ae1af40cb8a6b19e108661dc8219180a0c4443d8cf484330c4410c8cf48773003467e801f004a33e482b8ce484ef007c01280e501b2223406b845b19f10036006827705ae00ac1e08ce905e30a3c1074277878233a4006828f00c633840cc801119c60454089827501fa00ac37f86bd010a021c6758cf706363ccc10785c305e218e2006c3c119d2177400688f119da0a0c37f400d99e2003407e806319c217747618fe7078233a40cc801119c6044c030802b04ee33ac1449153041d00362ee831119ea03f40318ce11d861b4c39e83c119d2066413a82170b5a33b41dc88f1001a1af22eec3c119d2018c6708199062233d416b85dd19da33bc478821b042616b46028ce700721aa22d6c21b19fe0f5460243c199ca16b4676867b00c63384072867707821bfc16b82db069a33c233dc06319c203f4140828519d633c416d90b31d8519de0088ce302ba16b467680f501ca06d21abc01119c600b40158085010e)) (q (ReplayFast.packedGroup 6 0x92615093b68477221c12d912724524a9a11bc5e5214d08d61d384d28407080c5d342338c4244ca101c233205e080c119c6431769086621f843b06d61072101c2032501082685f834b0a8a1262101c2090c8a188c31d806f0432080c2f485e7153a2e9c4508baf0a8a42fc95a832d06962b8c06b849d238e269c1528616843319142d4806f153a2e9c59f8545217e0a4c1a58498841318ec2f08bb1174e42fc1968b191f2e1c9c1ac8299134e0c9451a420381462ea2100ca2b023624ba0f1ca210236249a005c00b1a5e34941288d2a83a32fb48c241c98d5e1a8c385879926da11bc14e41c189564e7a0cdc2311c09057e11d85ca81cb103c2e540b9853238ec71f85b31c5d02d621b843d016703b405240878c7e4782042c6350c5a0bd203ac2932355018e0968880802310cc6f6400f8abe20dc19b833b11ed003616d86928017002c74282551ce1002e12b82531cdd00260d393a2800f0a1c85a4005969a3cc46118b5e800704c42fb84630b950006672800301ea33b4000827119e209b4675826f14d233a2000c0030002001467a8ce51a8e111c53c40058006111444c4001800200146748007000615bc6028ce501ea33b467782e50426339c6a380d900be33fc791860304fd001e2b78c05000e338467782e50006339407a8d47033233f471c80b304063402002c00519ce070c7e6800519ce15bc6028039000603640398ce5118e351a002c003017a15bc602800d19ca351c00586a3046a33cc00286fb1f961cf40048085010e33ac9de8cf6801315bc6028003000e33846728d4719f6036454f8cfd09ba33d41e9909903290016001856f180a00246728d4700161a8c11a8cf300b200143a680f519da000467d80d90412078c0318cff19ea092430182e307c2427468040058ade301411a8cf3000602f405d800d03820014018819506d233d2005c0010ade3014004800301b2017c7ef800b0ef6078c7e0825e80170214041800b19d6338c3528208801300246768001000e338400180c10ade3014072800f002206440cc8ce319fa33946a380750d463f7c0598cf5113e340471c867d05ae0d4c7e086be8167001c37c8ce080eb000c0038ce119ca351c0cc8cfd01b215bc6028075116e22aa008c00919da001c670856f1dfa3012007c00719c2000c06c856f180a021404180b319d6338c3528200801329dc0014001800603642b78c0500be001c6708cf1032e00247fd86f51fce000467482db0222003c4c14001800215bc60280110072339c0e480030182083a008c00719c233c40cb856f180a017c00180d900121dec3518ce5016a351a004ccf1000e338400180bd001a0214043800b19d633dc0048ce70396409467980110d463f7c088887f19d10046001856f180a08d444c40098012001c6708cf1002233a416d8c1f00471bdc7b38982802300040428f2319d500066788003002233a401188990012000416b800719c202d435186c9130502d62b78c050006036446380728047001c6708197000603642b78c0500be1dec35182e7004608d46794023800e33840cb856f180a000c06c80bd0176003467782e105d6008c6738039118e3b32011c1c9120d00462b78c050006001c6708ce519f607fc678819701b2030405e80bb001a039432987a705fa338c31b82b702e2004426e852724660dc41e483e126a600cc02d81ef1d9a4cbc3a740118ade30140018d47000e036467a915507a61cdc292815e800f000c53b84f3000e1a8c67d84e1002233f2003c00d01ca051c676802319d20b5c201826f0ade3014001845119ca351c45b81950e42001c7f140638006036416c4023801a039445781468023114439980030ade30141df83d31131000e0118cf50006004423281d119f900460088cf1000602d40118cf500da15bc60280e500c633840c8819919c633f40458f5704323402008c0030046066c67a4003846633e405a802319ea01b4008800319d209bc2b78c0511e2003407280b919d608dc679803b07b208d476686a3010e002c7ef8cf70412117c16b918704f233c211bc0b5004633d4008800319d209bc2b78c0511e2017c1b48237061e3fea11bc02319ea09d41e386f50ade301402f801111e202d40018ce904de008c67a845f19ee021c35d86db01aa02e467580e5046e33c413b866b06aa44bc16b830706360824671800f0a32055a13bc011000633a413788f10ade301402f80b5004633d422f8cf7010e1b0c391823319f2119c68086010f4a093c06a80b919d6176c67d85b109b2138c9d242378022000c674826f11e215bc602805f016a008c67a845f19ee021c361876f08ca33f42338d010cde14dc672855d266502e61198cf9016a008c67a8011000633a4137856f180a23c402f80e5010a071c8df8ffb0e0a1db4353823519e60da413a916b213a0f1c67b8d0101aa16cc30080b9046e176c19a909119e109d62b78c05046633e4353823519e6008c19e8cf4846b00ec1ec88d0846702d40118cf500da00440018ce904de15bc60288f100be039422c823319fe01bc06b828d19d6021411a8ffb0d4e439c7a28cf2846b08cc0118cf500da11640728cff00de035c1498234846733fc1198cf7010e34040118cf508b202d4008800319d209bc2b78c0511e2017c07285ff08f233c411a8cbf21e21f1419b870b053d08d6678819b832e) (ReplayFast.packedGroup 6 0x19fc34188df11ae236c149832d02a2290c240834b11aa1ca4996448186fa0e0c46e84810aea41ac21f44f789ee279c46b89db0c9e151434184c1065a401a27bc55d0ade193c2a28683065a13dc51d86e111d515be51e86e111d913de27b8203237913de8fc81510eaa1d7480287b322460c321f3c329064a24b21ddc04506520c94490850113de27b446c8379895216da0f7c11b0cb50116194832506421b4402286f713f6456c4fc405b865237ec2b9819d0369011602d832102fe0ca437b8325008a07bc1bc83710236456c51741ef808a016c3688325064205fc7e783290dee07ba1bcc9330c02247a1b8d15b11d907be0bf915b225628ba022c3290da20c8402d817f03de0c942838c5d21b614ec37b8a63008a194c919423991d624c408d8a2c808b04b41a78305267623ac6c690db1bb639040a4804511de32720f7c32100b60ca462e90db0a761a3437b86d109660c9427b84f90ae215cc8c88f5509fa4aac3208f471e7245ac11c84970b8e16642e781ef14c64c4c57a41ef94b24c4c2b78aeb1f0505fe280817f240d018e19b83351379016e02d865306420ca419286d10c82482c0314177a72e279a031c6f714c64cec37b834f00c63e6c4fc4063860a300202dc0630966016c29486d106420ca419281ef02ed09a62d3878083df1bdc31d85310e1505de37b8a6280c7016c368832522b627e425985290a621b44190832500c6279202dc17722b605dc31d832106521bdc7cb877300b614c41928561148d05de19483210da21bdc1928a630642016c29886d1064a27944fc8063948a0eec2b0405b86520c8486d86d109660c9427c87230a06016c37b89e502ee28b202dc4b306520c8486d84ff00da149c1b886df09f21c8c1f083e7064a140c09681b907ca053c36886f702a6456c0318f1d00b64d4c9ce826903de07740f8837883df16840f742698c3e2b920f7c527065208a40e985890b861cac134405b829e0c8419486f703de016c395c0911d3e05e44b14063825a018c40b8d668e1b2fc47cd437986f2164453046df89660ca419090db09fe13e436886f7064a1c340ce9233069e140c1f3812d060a220436f47299f123ca2391c3290642436c9194721865e4cb2386c4b30a4e0ca419090db09fe13e4099870c86f30de44ef471ba52e4c72388c1b91c811c3619083290dee0d3c368832522d6140c1f383050372220400782ef1b191bde2a78d1b0c9e1a0c0b486f68dfb25543b9934882ef18fc4aa87270ee61c3433486eb02ee291c9bb89f082ef05dc476937711b105de08d85610dfa05da386c93326ee2482368c32506524c1419090670c9619843629193246614c4368470ba422291a382cd751bbe374a368ca41091e289a35fc63505764b8a1bcc6bf149d05a632984b30a9e4f1468d86830da20d241a5852708c6436c1bc923f0b7a05a48aa802b231e16249e785f289ef1ae4346853b0ae2122c27b46ff8966153c68d864f21b613e237ec531257d1bee2a78d1b0c9e1be634186f7834e0b8a36fc00f1c811b4e325938f09f513de259911d21b613da368c4b30a9e346c32786832536069c40546cfa4661b1627090db22391afe35f8a508d87210c425417f98ba14ec0bf46c18bc24f1235fc60113e509ee2ab8d4a80eb03dc03a411184f6044235dc3d10ff11ae620593c88d5f068c860444b88964a0a2b4c0f90ad1001e07c80068d5b00d49b646ab87de2012354c64f27711a9e255938a8d4b03b4876469f9ef64cf2224c4511fa909b62249308812f09b404b46938ca64c9a345c5551fa519ee419822c8cf301547d4455f848a09e42af46778a4a3d7a314c62f1af5187e18a90148c3718ec3e086590f06187c9184601a6ee1ca489845f18a9e34cc95591208bbb192c2a78d1b1e5e1cac91943bb87761df22a9c5532195176e299902a8bb3186c7cb45d383a608a22e6c15123bd16de31f8ca680eb117403a45afa17e01d481745ad852a49aa232c465099916a6148822c8b1b1a2c80e456fa626278a2b5cbe10ba22f7a2b4c45d180d157e06a83c68a6f15449ab45198c7a18fc59b44f3821e0b02278c26906423c92273c57f22da010a271c40f0fda12ec0958057009e48ba24cc5cb0b8a0a342fb447da766185a19ec33d103e341223cc0c3018217da232c57120de15ca22fc0f5037911669e5837288a713ec0829322889b015c2658f7b025d11060a8832f1f62218c996443384221842202c4ab2292133402b83b1005a0dbc1b484f509f606b40a385f12471100e31e8f9a88030cb434343c18a9e12cc8a040e581ca18cc92643bb8e5a4dda1dcd06d0b950e9e5998b3b070a2d9a15cc63505760ae4971438b946616247c2801b02510d9e1cd85a086af2034916814323450d563e687170e2a18a219ec091103e375412b8dd88673006c015812a8637030496a4311805600bc9618a2907650c2e02b90a2860f0b4481642ef925a289c175c11b11c90ba602990a285cf4d347c942e3a1061a0a170c32f06762c2a0cac195088a49c216cc10b24e50a962db871b06150a7e2cc90b90b02445214ec10702d507ae25d84b903d50a6e9af863885131784377427d8a66470c28e4005800a328c13e85a7179909fe2a0935684fb328c5f04279805e0914125828d0d8909de2c380e484eb449c2ce425f8e3a016485c42558bc21a02129c32f0e61))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb40e44193838a0c940c98a26838b071419288e4838b0c94194811b1259064e0068045064a0ca40c9919d0232195419092e903de08e44e489c1138e272c4df81c50b4e274c327819684730c841928329008a003432a8119233a064c0f792e90956134c11c83930392281c25584d325d2208c1be826114a609a45244261895608d4269839325d209b49a9826101d248e2136c08d011e476441690b7105e20840e2884084c34d4c0188587247108e63298321064a0ca4022800d0caa04648ce819303de4ba413082670472284450a8a130b4e07140cb8a1e847318ec11c92af147d099e1928a0684c327a44f589f30473169c30d41f98f62348a0f7c1b925d2208c25584d325da455c1d581f903de4f1c41241f983724ba44e489c1138e270c182891d08da05446fb8e4525ee05b20f7c4ab26a648e489380e9039305b406981a9078e4ce20cfcf970ee61c9c0cf835a838b14cc8ea419f90de15820cbc65d126a1ecc19687791cc5026e06e809a83270c9419089e0831f07c415185a10c2207a438e861702b71a94278411d8c761f72083c64f0a8a1a0c69081a105c504062a3880e81fb0d4c14292a2808301042cc40ef8a3628ba074c6350c6601960a1811680b74df494f4041a24e07e42d04013818e4d4c3298fe1102500360228329064a0c8412781ef01fa19ac00686a7240e04a46178a3300560094082810700263704020805b1c05010603090cd0d4e15c42bc8e190a8e150c18d922b21de0d4c8d480d901de343c7078e0718a609c40cb80350082385c7e3841f21521f2c22283c71c29004e194824f064a01140f7800d240e30bc009831b01fa19ac3538129020a016c2b885430a8e43bc1908353020200ac5198025245603bc8d48083219a1574982847d00ca17dc0748fc7083e42a40e083c7000a4e647748f171d4a353c66e8f2104e200d43f5406581b219ac2fb83f90202020c0328d491a12306c6a78d2d1a76351403083dd0239019603280b71922056c21187990d6e1d4c23b847b07ba1754790415b9dc209c475140e99d42334c78a8f0f00be09b2032c10101d2110c0324101832606446f140659bd6335c78c8191089e0192074c08300ca335c6208c9919ba108c03086030d290196041805f006a3fec0208fe71bd63b847518b79066e3efa02dcf4306e1004e86685791e8a481c3538129020a12ac3698c5b0ca60c14723400d81fa19ac11c81ef008a0ca4192812d0026151c2a1800d00d213bc0748da51ae60194190832902da3574034824f063615b40da8f5921de0d4c6d680d901ea30b46598001088a362c01a819304e201043e5805b1b5503a6190832902da0c94096866b01d20c6c877815b06a632ca074c321064a0ca409d80a702a205b470140a783c6237a006c321008a0ca4009854702da0c9409680fd0cd608e40f7800d26d20d4c89781b5052615e431580a70b9235cc09d8e0302a2078c4848e371cda16cc733400d8642011419480130a8e05b42a18325025a03f4335823903de093c0068579036a036407780e901ea32cc0ad8d5d1aaa362c6d68c2d0002040413880351b020b6c5bc86c90391056e09d833502af27bc46c86e113d904ee28488d6820335746aa8d8b1b5a30b4000819300c209c401a80411b56016c3f587cb0f3236e422286b31b4a3f9c27482dc80b7107c2138fc71b4101062118480801b0c84022832902da0c940968f430c560224053826104ce1a94076805b01ae003414885c91ae6380c7298e671c6e39b418485b30a1223e2006cd731c06020c0808dd11ca6399c7128e5d1c5a01841b280410019016e09692511ae5004e1928329025a03f411c81ef008a0c8402d85710ae60eec18d80d3033e06840ab818f010604ec6f18cb300c2040c83f80a704c2099c3528f671dbe3a3473a8ed3038a004a09dc32103de03f402d8571065215cc18d83bb01a6067c0d08325008a08e40ab818f1eaa41dc27e812d0cd6003c16b92ef02b604ec78f8db502ea353405382611e26171474a85b311cd04ee02283290cde36e46f8817501fe04ec6a886cb014e098436d8f151d2e0c245ee418f9eaa41dc27e866b1c3a383c337800f1c3e4bbc0adc3c7092e17da0abc5730776068409681571c3a383c6ae866d0cde046c284931313d9055e2b983bb033e13f40d0818f0ae204b40ab815103c6366c19a89ee82af14246cd8d5509ee040c5618157066e056a284c11b13b113de6da85171b563d2c7bb840d014e122c9e6448188861f2a1e4c3c900e503f611c81ef008a0ca41928321090214c42a385450a8605b44fd8a3d108223b44f3883f107a1b840a88a2f1c061a9c903831b0ada06d409481191eea46a41a98e1901b203f42208fb11b82381c70786e304e20ccc3b086bd0886147a240c23903de011419483250642016c2b983bb033e06849cd90771eaa27ec51e88ed13ce1b840a88a2f1c1e48e40bb423983de0ca419283210ffa1fec24082391265120648f89210c02464c49843bb9bf606d42b9437189563d1c26642398c9e151433f80758d06435403a8d2083df0ca41928509047207bc8ad893083df08e41dd8509064a1404022832103de23ac335837083df120427b89e503de276a27bc6e10c0228ea240ca2d0c02276211cc3bb0a02141c284804506520c9419083e7144e13dc92882390a36046c8fb864f0a8a) (ReplayFast.packedGroup 6 0x15fc20785cb0486033425c83a921710336207857f0b960c5c92640cb813a10ea05ec0ad244a01440db40b7967a4bc45a840b1802a41b2039c01503ca43ec2c284f080db161486e406ba23a069491940698a9e3cba033c64926ae0b8a010cfa70acd007e1e78e60802b1fc430180cf0a0e038c456801508d6159c3ba87ad0b29005603588ad019602f40de801f00d2038c00a81730c06033c01080cd00da019c281807318ca318c2228897077e1cd439c91110db61dac07f88311bde21243228135226e0b6c25381550a72228462f8531188a19ac88f927a80e7033c301850300d205248fe80e280d7180c03680670c01007e0348021019602f4036806b00ce08140de8e2918ae05246b080731c56007c713803b03dd007e06580bd037a01ac0338c5700da38a40678259003e132c1838c9b1c4101ce06580bd037a01ac0368e290c06033c1f48e2700e61a8c3998021077901ce06580bd037a01ac0338c5700421ab46188d1080d301ac03480730c06033c06580bd08a23712039c4bd016202dc251887301c6195412c80210c161ecc36b814b006e01cc3518fdf040e0b5c16f8305063e2182305c0e30b2b3ca44248def106112f625180e304b2008406580bd00da01a410281bd1b9a361c6e3821d1b86070c25e8f291fe912f680b88728947180c06780cb017a01a40338c3308a3141c0de40e3819e038c3014205819e141c30140e38a16230200ac603019e142c4608603019e201c28180150fe2046c44b40158c06033c28388ad10e6007c00a85030256032c05e81b5004201b40358067184235846b684a3225a15842b3845101c6361c344904b24d6191410244a38c06033c2818896891718dc269435d83ea1c72067c4bd004201b40338883117a0fcc1fa837d08d60d7446285951182033c898848b0f56223c3a38757094622cc1cf8897026e10a445085eb87f21a322cad25904b1128e03580670c8616542d181dd24ba182a1aed23b019e0084441806700da0fd43eb923b00da019c010888307e622f43f880691cd64cdc1ae88b3073e3162067c06700da008444183f507e622f406780cb017a06f4251839b1cd60d7445944bd8042032c05e806d00d2019c2f5923b11061fc446083f5097a11ac45681bd15d2159c8968827112d17ae12c865b118a00842f584bd110517ae0108883115a01b403383f508d623042f591308cb7008444184bd0cc20c0c3f0435d8b462302132c26506b9186e1be90b8897b125c93242598fe2180c0348067003e0054336861b097a096230dc66d0c0601a4033801f002a186c12cc12f04b2141c6e4461b8c36180c28188268c37180c30d80cb017a01a4033865b1136140c72390cf04b1196e30188730cde196c06580bd036a01a40338603037a14340c382588cdf01ac034889d0c863e4c94487b5108e1cb487e82f28cdb19b492d80cb017a06f4301806d00ce141c8c886af07e919b630180cb017a01a4033866d037a06d4286812504b119b6301865b8a06391a30dd21b0c070084441460186fa0fc22eac5d519b6382c78345d984c23bb2146c5c50b960a3499745d5993e1aec66745c3a66a132433c45b38c9e065c27d457386964e6a0bacd1f02ea35c22b7c08b1f5515b6491892f0b4a24aa2b5cba7026e2e12291c52308c24e0a28fc0c5063e0d4a28dc65309f64a7c31b84488a1318f431f8b8e89ef3c9c2694449a5de2592041c083089113c631c84b9897612e401844e995722cb41978af889030cbc49c447b8af2068c2b8447782be118c404444f84160892225cf230b8d110e625831c87cf388c7e182f48777069c18c880a86e32cc45b2838716dd0d9605f80d309490d8e049912080b7016c7aa430982c6154488e42dd809a0ed2138c4b309f1080610088e881b7036c000426d86460d3a134c0f9094909862b58be483d3112c8218ec883c712440b7c617087603ac04c4041808207a491440998876026421b415ba73e18cc8a2413b8bc219fa053c1c501d1011615181f10e3a056c308400d86420c941948309260a029c006804507ce04ec4f18a3914561b84474415782a208e209dc64b0cc2142c0dc89e1027604b41778a4117de3d3209dc26d140104560a88720814f0c94194800d027624a4184906712464c144928045124e12a419080a7022a1d7c4a984bf242e24aa09dc32506520c249828321008a029c08a800d027627744ed89d911ae1d7c260413b808a0c940538151146904564f7892102a22752053c309001a011419483250642029c298816f022a24840ab89d4822b14c40b78115027505be32584ab0a0a09c209dc8cf11be05bc46b41159eba192c8338531022a141409d891f047245bc48e413b837204b46ac81e3027605be8b78260822b05bc0b691e3022a00b406983c709fd029e192832906120c84022800d014e27744948a31260a09a2053c2dd124e4c1405386e50ac10b7616e91c0861304741928a5685bb1c542ec851c82b70ca40f88f7f0c2e07a40ad4271a71e13e2136c9ff0dc2236a134c8e10dc2288a130c1510472235437089c484730cbc3898720832f193c1b4827b078d064e4008ad4823b0c8419289e107ce00340228325032618ec08e87dd146104761f38045064a064c31d811d13de180451e864f032e1c04780846b052a180c30b8a3883df0d8c0ca41c983424e6a0e2c16f022a)) (q (ReplayFast.packedGroup 6 0x1f74390817902322a1c048857305fe05b43e841ed9606067e31d85a90c9e1f0c7cd8779065a124c34140e38c9e441a034c5a901c64a44034893b12820556327819e80d301a49488f970f563ca4505406980d24a440aa832314164a0412c83291406275c908853103d90966037864f0bc20a2474d82538cfe129c307415596022a045a28651033d038e193894280db055403640a3a6d61a02034c06904a627a2034c0a324760ef407180691699094e18f80e384a627a405180e305be094e051923b04a501d603a867e84a71afc05185a90372094c5688b5f2516391c54282ff1411094e5a68259064a094a12cc63d2362282a129c63d1f2e46c439386ca8147019c0518b010a0a0962051c06704a62d34364850f0c7a028c13f863d1f2e1c9c5f9832113211b265a6825300d20ef65af8005250101a631e91b11f2e01a2129c0670a0a094a13fc63d04fe4c3a129c2530da20014725425384a60c0412983bd05fe1b221ded28105fe282a16fcb0104b32c1c98b8b0884a7019c2828253077a09645a88b0125162a0212cc63d05be096494586d284a7094c31e86d684a72b345a88b0104a62a0236bd2810da72c247cd8ad316120cbc54346d18d7e16a40dc44278186034c0da44238aae035a0f4c51703d1108636884270846108469844279d62109c69a46d19a6e3b042128eb28a97152c34146cfa7124e6c0b846bf8d7e45f403346cb97e6265a35fc3270d7e1b2638d8a048d7f0c9c9408a0a8d0f3cd47e1868680130b8c00486828d7b06ac27f40f1845603c411345c384561f7c11340f181e201f21dec3bd15a516a673f80668a330a1c2d4427fa5ce3e6a133c0eb0155019e033826713d1019e133806704fe14647f48a02802b00542e144f7802a13da2b7c0150add146e00a851a89e3005427844b9802a12e203ac01500e9112600a84488cf3005433c4041802a0102009c01500251aee00a86be8b5f00542d7447d802a11f235bc01520a90ee600a83b884eb005413a42b9802a0ae20f5c01503d50c4600a831085b3005416c4357802a0d5a14dc015053508de00a82368d6700547f546ad802a241a352c01520491a5600a88588d1b00548934689802a43aa054c015015119be00a93a68cdb0054998465b802a4eea313c0150fc9188e00a86e68477005411d460b802a2f2a304c0152739181600a93408c0700549af4601802a4d4a23fc01508fd173600a90fa857f005415f4595802a28a22b6c015253114fe00a92288a7300547404521802a43ba260c01521f112f600a8f56894f005485540d7802a035a018c0150061128e00a8f2680cf099c505806704fe14643e08f970f5a1dcc7948451092714c42b08b4688a34ad4541427f84fe1116324918a84ff2c0c03382671416151485f92b5065a465c4e04267863e019a09ac11b11b501fe2c292f280d31c9c5f98321132d019e03f8069026a12cc2a7916f00cd01a609a8351026a01a413384b30c9e153c7fb935722d609fa200c28b04a90efe955852e86a3153c32786cf0dfd09fe9c982e284cf00548f8853f0966193c13f849280ff1bdc09a406980fe01a4927830313d101a628c813500fe3e6c196806883df08c415240a39fd22d2203fcacf026a146403f8b5f1612153c7cb872703de2a1c3288683065a028a0f7c7bb200a1c840a78d1a8147282c192909f132d01fe09a854f159e099c09a80a3169a14648cd8a850ca20d4431184b30782346c2938b5b029e0fe403f87bb0b9e40140f74351800a1962133d3171699028e5a6851901462cec8d88b3c81472d34051826716be0e9c186c7f72399099e09a851904ce2cd405b8b4b0f2a0fe47fb40a3861a2d7c051920a861b2d3428c91b116ad099e28c91b0826b281c97e8134829718c431a82b304aa3e0474341359672052c09a8acf04ce003459f8519169a0d441868a0a86a31f043e187ad0ef23ca45a383bf103a07b61a8899516a6173c0f643bf8f861de42f0881d06a319fc3288a82849b0934792828b0d010c362548a4306fa0c342358701168d0c3633486eb0f761d84193894302a214841fc92a10871099e567814b026a1464133830d0656280400a84a9240212448e6837d086e3ed41fc8f3b0a6215d40d893ba861b2cfc193894302a212a43dd91cd0ec20df429083f92701081e0a884c10e324cb20a5c20702964bf44ff414b840e052c927830d25fa282428c92fd1402493c1a8832913d225bc8cc8301065e27021a8c4a9249e15b41a8830113810c3618189d68297081c09a8519077e052c1868a0913d23cdc4b7430d8a32052c500851902960c321a8c1510f7617348028400861b146418684a90b9a14c4797832d1f3627a2186c3291245052e192814b16822bf479b898e829711145aa84a90d221eec3c28761200a052c0a885cd21ea14c41fc8ef11e5e173c1968605061a11ac31391090b1d052e25483271486246449d837d0c120d440a54445969e2c0479b899288034b9c99643bf95a22afc4eb83251e6e261a1decacd0b462b4217dc05305f5081e002820685bf2a142d18a8684b32c1c2d18b08840f4a045ab415585163b140aa8d9680db42dc0368e86840b3a6c30780150ca23f14855867e83df100418641558c5e4e0c29190ba82971e8497a8f3a826b2cc459f8b39169a0e2452140e386063d3a067ceff1dee145c70940cd802a) (ReplayFast.packedGroup 6 0x3fdc239ca53142e0fec51a43b780b604a416f806f051a08240fa86790d760d2c1a4859908fe18cc2c0870b0b550b9e529863b059725dc8a7420985be04a402d863b00de0b2c10483670b420df41d182e705fe166c18f9147064e05a4346811902860edc3e187130eba14c42b542e7825216841be863b0f863e5c3ae87ab05ce289a165c2df02520a3402d86550cf20bfc2f5859b059616841d483950a1a18cc00985130a8a16aa16fc12900b6195431d806f0ae61aa430986b708e60b7c06b8617276211ac35385eb229a0df40cb93930a62153c3e085631f224e1a38ac4eb05f91c4e037859b04763d541f090b08ad72e542b5921516c91c2e2a78f5f086d0b9611782e5045116ae328867f0b56455235dc06f0d76050c11d46bb8ca201bc2d081e70d7619d2384c5730d52184c375c0d70dcf0a9c9d842038c76482c3e185630c421da428e82028dcb153c91942df80de1aa416f450d872a143425b85ac8d4f194403785730d5216842cc92a70d6e18d42c0868d0c224dc40a190b10cfa19d2309c3490bd23f1202dc1290c261ac4309805b0252056e33c82ff03ea451c7a485eb0996056a33cd23514a9184e094867903ea184a33cc6a702510a36329806f0afe1c7485c82b91ee2096c32186a50d5a0db415b828c8c87096c0fb80308a97042c9d445438b02160c287418f884e15d202dc12900b6063c037823b092e141c25b82b9028620342a1901c867f00641d5854b0503060403785990c6618b433c410189561404080418f8caa04a4021818f00b604a432a80430c86096c0378f95207a078c3e483a1054e118c2a4871d046e07d410e832b027e0cfc52d41218242134a02dc05b02521ac414042b98afe4d0a140c05b025201bc11d81430572194c14086a78b420df48ad920b0c4247345cc42818cea456c19686a6848f091c1408f508d4f18ec7cd8b288d2b178c7e3465b9eee1374994405b8252016c321c5eb0c27456c52c45eb84b601bc17f82af03ea3d242cd82d50b02143c42a45ad8ca61c222d4c4c70c71165696e80928adb4bdc7ce454b80de16842cd83ab0d191526037851a85971434082914680b70b2c094806f04b61f2402d81430a3700c43468405872a166202dc7c904b601bc02d851b0b320da4202450d80de13d62d083950b290b2e32a8129008601bc2898181074a455c32985a10b321a3c02a82cb0b061a342878143216214c433a832d2006296202dc58100b510167a2909d0c1d0fde24a848301ad08ce7c2933482fb19441a5854a825304a4119817d0ca21524037857305bf196c0c3c6b70d9104a62d48129046605f490381870a020b7c2558101219a1a9c3298327080a426c1d8856d06d20dbc27a896d0a860ca416f83b106de426c8f780f1041a388c30985cb0bf104a611985a902fa0fdc25585010d4e481c86682df26360ec4094836f26e5061e0c3885087ef01bc24b88510a1a11ec21386b720a5011e912804707ed16a60be82330b52125c0378507262a11f42b845a98b5a1b942d445ad8dca2c7c119817d0c762f444ac8b4d1712190c5248325135e16b45b78383148645742f58baa8b5b16b481e43a19f2a124483981e2846708cc1d0433b8a624a9434142338d2a05f419d82328d2b05f4119863b00ce169c23992af16dd0e861d08bba840b17841024473849201bc22dc5730d52111e35b80d7092a185a1d0c17d0466169c033833b8ca201bc2b986a90d6e01bc30b824909361a52199cf8526850cc62ad900b08b6183a119c33b0466456c18f8a58846708cc9858bc684671b94119915b15ee2ca418782d70c7601bc28190a909562df47cd870124220ccc198846b088e11cc2988a5907421f141ab82ff041639ea119c63b22b624445cc8a59241608cc19389628dcb169c8ad8b588dc712ac27f46df8fea1184369438b87164d1229bc4b30a6d1b6e2c385c68daf3b142e446d3895a1fb2268c0bf0186156a1d0c3a109a20fda26ac3a107ee012426a44d180921342368c4870936035a19fc33f0682035a309c06f0982035c81d86128a1f049c28742e9886e0ba421d46bf8d4e1afa365d385099d0b7e037849124ce11f416f46c9893a185a35fc3b1219919e633c84d2894f01649544493895a129a0bec6550926168c00286c9164a168c32a863b0d7e2e548548e7f240e3dcc5f181190d96257c7cd87c3066a1ba4579832102fa02544da46cb8eb24c82364c655000a124c2d186bf172a140c36481b91c8e0bfc99046c9a5d2049499046bf8b4618ec35f895f121a482c119c11b04651afe1939320841342fc1a4820880eb151403a45a9864e2922287c1230061129e4bc908a89272f3431d8a49064a26bc9808b1e86ab082c0f2822a8677456c5e8415986760564299815106a9119612c8b5100ce2d8c5848a8708a318f496643bd8a024332170c4ab240e14042324259a33a096216fc4910af10966033915b151107be0028eaa8327064c538819305c22afa0c9c193065e200454441eda38a092a0e8c2b7035a06a418982fc833f02540e8406d8bc201b412a4091865e07ba034c6490492024430b406780ce4c1403441798f1a47d2048c4950d2901a60348091063e282a048c0690b52067c57f863b2422482c298864508a101a60f68a0b00d216a40f68b0916a218f40b981b90dee19a437587bb200a2b4c0b98b4302a2))) (q (q (ReplayFast.packedGroup 6 0x156c7208e4923da21748e5886c8f1737cc044808b1102003c68b87d4885b10b436943a78c7a1dec2d28691074e1e142c9478995b22a3c5b58441161d1e0e28284648eb3487c28942b18562180c13c87588f03030c154867a8ef718f480046d7878e42748b580d50dad1de69b085c48eeb00b43b7c41326551db606880bf05511dae06891808ec70aa49df47619c4608923afc60325351d6631a840d0c05168e5f185a317a11d5612280028ea7325c22447518b0a1c8c7b285f6881b10342e5474d8a060e3c3a644118822437a1bcc961121e2e5c1bc8bb28e9f259c5d08bb715f21b8448a474d87860fca3a5d21117891d1e56b8a8b16e226649108b748407080c4d846bf95462b9c5de89ab241a2f02101caa917b22e341018bd28a0314041de905b0d7d1cfe31e87dc8e7b4764058473b9fa213fa0cac6fd179100d601a81948e73452c016841a8e6f251459a8b3d12060b7c4cb47358a2e3352399d2751cd1120e30b8611092a120c14990710b16035a398d02f08ba0e2a397c0df18160f3c68c8d6b079e35b2395c43722d60bb2394c02d07651bee5af8b3508e22d2a2eac5d50df5000e00185c68e47171c2e4808f01611c8602b81288e37015c1d9470b805a00740954037806e00d400045d5991e1c2a176c2ed0ba90b9e1738ca91d8e0f4c75f471995b608c44cf4713970e2fd47a6470ba2f22d8236cc2311345053636c814c8b1f18fc34891cd0f0a18942c746fb991a2d7236fc6b70c2d11ee24b915108f6443a365c68d0c0248e229bd29d0a6d1b1e14886808a6f193c29b46bb856a0acc2cf8395075200c230ac6b70c291abe1cb86028b5f3d7c049430984b6124490087c903c640f47ca840520320a9c231803101ae0c2420e45779f0a4a6a2a1c233025511fe2a286a90a0e125c6fd85af0aed108e318847f0786180a1ffc559084504d609a892286cf07d41b342838506083a1aac6d10c2d0d068a288450a860ffa13dc27b231d01d6327807483a30d040e8431185fe0d52186c02706210406080830c8a9713242a546a7892210fa13dc64f04f519b607b86ae880b160420245098c761422257c4af261906561e981948623006c188465589661fb2310d3c70cd9181602791148bd73b6c65a83cf1da916de369841701a604cc36f456ba0b60ed602b83b4896318dc25884af0b9a0b5228fc38d073a0a6a243c56b15291216063851e88e718dc98682b30a1e08d430142818c763e5c3d587630cb2188432288f5153216dc49b4047a502016c2398281008e121487f4473a33a016c4e6805b233a0a0424384730c762a940fa836726062a32239c05b090e168c23945d3973e2b8458b8d95134915ae5cd8ba31342066c56e4485890a4f0a131c26322e901d6283807489ab0e7c7a44487808e467424343e380b60f8a242c4850715121e02d8ab087c73ca44e7438ba21a42fa1a2c48709360cfe255838a851f0e7c2d041258c6618d43168117035a06ac34141218ab2420208ec1650a59011e08e856b0d520a0419f8047024215ac147849b054e01ec037864f0a0612ac6f392e909aa0e3c092908b0ba61812147c047050215ac19f812100b61954037864f0a0612ac2ef83450d960e2c182908b05420a3c1134047867e15ac140806f1cfe011c89d86e725b60924319838b8a0617ac2ef40478ad61aa4140833f215206e41c5849b054e01ec07d8503008d0e2e02d82810ad60cfc1c5834580de140c25585df0bd60d141f145eb8c9e1a9a1f1c4ab0a06193c0378de725d20e3c091850f08a617340e983e3045208ac35b90930bd50e2e19f856b07160a02353c0d7218617ae2ac84f88717193c28184ab25d21b2c1c5433f85021b9c19f828100de08ec2b592db049212dc32780d70bbe15640a0832d09f213fc1f28617052a17aa33cc4f907c213fa2f8d21d0b31177e9cd86230ddd0cfe19f856b0d520a0402d806f20fa0a5435b939b065a177a19fc05b067d14de29b854f05c50cfe90586210c8a4a4c19f8a8c8bd7016c2efd2030e5a0d6494a920a8b570d1c9cd433f92ba2a9a090c06f22760e7c19f863302421a322d4c4a923f515ae02d90fe8a83150435b450d805a12d4991447f8c6e0ad4991428d846238c2023cd43008d0a06140805b0c763e5c3d58f2915050a06146856b00de0a0423f818104b6143c903428180b60a042b5847f063e3d241be920b21fe191437d850c85030a342b5847f074a455c2d0812305010b7e04a82de851b467423f856b00b62a4c1468f488ad7016c1db450d8c762a945578a8d0e962a7223fc5a700b611ce8ce8aa686e30e0c1b843b7a33a27321d7c249041d0c362a382e085db177c6148cb907ae3322173d365194a0f5475d42df82360002165d3290c850a361be830c84134c641d74203a4422bb20adc5970b5104a699a812a80b7016c094863b04120a340ad839f0a0642a47bf8f490d7617c42cc8a53068611cc2bd82ca82b7080c094815b0411080e094805b0ca20824255806f0ae61aa430986c70d6e060412d80d70c0200c430886172762050c2d6846b0d4e1b9442684cb0a62045c0a78202841304a403782df041207d40f3867905ce165c9a1853e85cf01bc02d82df025208240fa867903ce07dc35d82e702860bb4018868d25dd0b9e1db805b02520b7c146820903ea19e435d834303e216642bd82e707f2) (ReplayFast.packedGroup 6 0xa0465583d51d9d0a061ed83cd195906d618f8327064a000c0da82b108ca0a04248843f0d2e1caa140c46510320d3c1408ea70b460dc437e428190320d3c76a84650502168a158c34f0eb2128a0dac335063e0d3c193830b0562011c0458089017603144158811036a345a19ac327066a0b4c1de831f069e126419c83ed0947206475443bd864e0cd400182d300ae122c1de8499866a0c7c26582748917096c42b807d05050ef6385871a866b000c1938425090e0b4c00183350092215c03e433585a60c9c1de8334885b206438843bd877a10b4023832703720c7c0ea834f0f4d10b61938127064a000c1698857014a048c18f8de70b4203c403e8f230f2a08bc1418723077215a401785e322d610fc17684150f0610b2243d05308f7141c23d444b809a3d0443e807c8007000c212831f0a0e09d21f6c3ed0505109618f8327103206e418f840d869e390219ac339050509d640c827486170e9c26981e503e6128a13ac34f1d51080e2c385be8007000c9078275040611940fa8335008e2d5a13ac003241e080c7a484648407000c18f827503ea080c90784248407103413a82c703e607d4001831f064a0dd4185920f03ba0d3c101800508950c2e851830b0759112e3a8848b0bd510960988047069e1cf2206c003090e09d6001920f063e0d3c13a83350f350f161d586ae866b1c7419a8325063e0eb421282d5081a1c6a19ac003064a109416a8127078a03c414185191e461b6a13ac31f069e0c9413a8335008e04c4130882b1dae17642cf817b0c6a160412582d51d1e1b641c1844b1dba1a3c5bd444b879e0f2c65b8ee70d563baa19ac275064a0c7c0db8005084a0b541ba8334884b0c9418f863505661d5406093910eb6112c1134335869e046419a87510bd61aac7744275863e0d3c19283a7024e048c24c8047084a04c441582750bb112661d38123024e0c940788f230e4611e403e8518891703cc8d3448785a6481a215c1a509c21fd2212c047018e03242fa43c589963ef42bc43a789160b52158c4b109a5080e361882b0b4e16420acc7a3045d000e18f834f064a000c0ee81e503ea056412582b103aa20642128203074e10ac2434203869e10940988203169a3d3435f43a790323e5c24387cd070e198c2ea86410ce62d62158c159063e0c9c3d741ef95de08c44d941598562000c16381f303ea0c94193831f03de0564851830b876618b413c41598616056491780b31ef905664a18acf15062cfc5ac8159168d0c2e40c8375069e1d4405987c5018203e4079867a83df0c7c00181f5103207540f742b1800607d40f281dd063e0d3c1928327093e332c158824b0262206418583ad074e080c5a686bf0ba611d43a383831da10c2e18f800303ea0ac440c8131008e0d3c0ea85d885630c9400181f5093e07cc0f282d3063e0d3c06a82b110320dd490f83c48563128c26940d587624c6c305858501a9000e24c91d900060b5431a86bb0562000c16a81310c620c7c023834f1032198c2ec42b180060b541598635093247641928327063e0ac418587630eaa171c9c8876086171a5c02680770f890b261a787b480070b2424c8325064e0c7c00187c72226192c185870b067213442c48639025212cc30244d18e761c2c347833909c61f2c268473b8d2e201421f44d18f62134439d47cba3b218cc16c8755009e03043e247c780060c7c19287c70f23011c3c88b968f8f000c38e8119063e0d3c2328005066a144c774400389320c7c1a7834103aa049c09180f11e46000c02381310e7b20ac2ec40038e7a1c8c14880028f8b412421f47a38f260aa407c843e8df7162427645bf816216fc04687228933487c18f834f0f46011c4158047093e04c41308c031dce1eec37d8b6d1e5a2cb45f4925515710f1623283ad0ea10dd68b586d706ea0f1424c47a38f460c7c38e81ef869e07ba3dac5131d511e8e18f88188f3b1e7456c475b8eb639dc113476388f21d6c3b18291044915e640285788beb17d43d147b3896a45ea3d1c08d069e232440d886b119a232c41591728f3b2c3c547899d1b2a2dfa3c8caf5136e2f7c5f2922115651b665ce86d915bd174e56d8b91171645cc4cf448797263e5c33487cd0e3e2c4c24385d325c22a4a3c3c1dd0ef51d463a8879d1d9e0f5c76c47519db61e8c77241b783ea06da206c58504f309e420640d5893203543aa45bf826202c42df80c70ea11e067b18bce8ef316143bc475b850e0aa228cc5190f0217da2e9c5d31531109631e84248e331e1c1ee926f19991bf62d38b8888e32e1c5d0847116d1195e65a8ee507a63b6a2ecc0050bb10cd6361882b066a169c1c384c50eb61d743c287b32252195a2d1c5a30f6a2e3a2dac2b305050cd63ff8ac1066a0cdc53344258c7e2fec38c8b8a874f04c41d6863d0d221e441d385d516a634f476b85b5084a2cc21d3c3a70afa2f0c5c986fd16ed0a0e117828304551efe023826117ca2c9c92a8ab28f73168c3dbd1a117bd16462c88abb0cb11ed61c1838716e5168e1c2838716d10efe26e83be83f7168c5f2400f801e07ec4804711869e1c42268c7b10ab6134406a87628f63034405f8762894718cc64b84a28f5f0d3c0dc80470f4f20ac7204795869e47cc3ca47a387963b523cec3d1079a3b423cdc131008e20ac1308eac884310843ccc78912951e5606480c50372)) (q (ReplayFast.packedGroup 6 0x55c590426783722fda056cccb04ce1a5c05580ad0452030400d820e8afb18f433486910e3e1e143ce925f0afa2f7a275c64f09d615a415a85768ad342f42b445d39e6a3f0c3404157975a256c5778157155513e627c8f9a8ba30d3405145c785c6068434140c991f6245446988f311fe1c9448940b9818e032443c881b1192232c2f980b88b8b0e2c85f854501a642122dac93f11fe2b2c58d86e11629067e0cf898c8b23259c57c85911659169e3348f9b0e5a2fcc4c4832f1309067e49f819f161d11064c68989130a246c22089a88b232ae42208bb68af31e8459344eb896e13ac2b4cfd70d0515960b681a70a3f06a434144f991f60cbc47942d980620b6408284f88507012414145198aaa4d5a27bd0ad0cfd013e88a804f0166029421b80c324910cd61ca81f505fe451c02b82af021619441a08367064e1c840958025020a0bdc1a582b10d520cd2158c6330ca204142d6851304f61cc442d911a851b0ac414644e38e3a011a268c3970a1d113e1e291588727036c6bb42f9862200c207ec653055e00c410582f501fa0be204ec3270ca60abc30986a90ae60cf419991af01ae1adc1fb843b086e1a5c04e83930062173422744cda28e0ccc2e644c98ca60abc30986a90ae61bdc8d784c905d20fdc00b809e8993123483e82a701310e860938123074105160be862281fb051407e44a387861bea146c35f0519121691b92c70ca90bce24284b9082508461698499042240f4193820d03e60abc0f287530c660bcc30b81b50eb24e4c04f83f7035a4a7a179c48d03e6079415783270c2e183c04f82a7042209e411b813f0c520bcc30f8116893307cc0f282af0ca61d4c17c82f50b0a050c24285cc890f08dc2e3442587624c6c3058778844b194c1578327063e451c19c823f044a126421283390ca6121c04785bd08921c843834499841a171c2e4860f092a123424886b3036a1d640a2929e890f10ec21b8793009e41f48514425891a2014243423f855e0c9c17c901f0849076e8a38123024e02c41578327063e12b43ba850f0416076c11f84131fdd027e014808f0176027c04c848d076509e605882790061121e003822e844b388c7c08be7044a0bca209d27b276a14a21dcc03108260ee219ac85701ad0a361468335033511ee170819a88cb162491c42038246049c15782032471021625584cf0246049c157831f24721334101836f0b12082c0428226884b0abc17a9147063e404c21240858eda4e54809808503b5042e3288349041a0bd2009c0250032042c0a185ad06ae454c00993b4884f079425c876f0b99109617c8225983a0892206c0b1006229ec2e285cb0bda0912201c63909a60dbc2c440a7814e4d0a1d0c3890b1200c431c84c9013d0e6625884f70c723e1413a438da28e049c3288327055e0e24287820b215203c21c4c39314f602d2053d2e9014d0dc60589238851b0a341afc05b25010cf637f850306a101b62f0864f0d8201b433f4335808e0b862f091e70d52048435b8e9a851b482c3228aa70c8a4c5c558424b8bc240ba0cdc32500060c0c18f819b066a07d438e80471056096c2d0834f04960c9c14683a1244a0cf417089bb12d24d9c5c180951a4d0b8657a82e115650cf60238b26851b000c181833504b60c7c0fa871d0496011c415834f03721c340dc898d16560a345654335863e20641af833d00060c0c19a840317b50cd6193833d00060c0c1af833508062aaa19ac33d00060c7c1af833485c30d6c3cb87270a621c5c4aa8e0505c21b6219ac303066a25841ad82390f2e1c9c0a781510a624bfc88e8bac86bf0cf41af919715690d7e0cd833d24fe18ec1af92cf1f710cf619e800306062c9a19ed15b16510cd62018aee8637317c0a48dca83f747e4262838916d5007e0dc8b511d724ab41ec801e8337000c18181fb008e066c5968ab917d2191c18f8af904c24c4a0cdc003060607ec18f8325008e20ac19a831b008e2cac53e819b0ba2191c784431b808e2acc3df89b7066e49820fdc35d00060c0c18f81fb064a0c6c5eb8be90c7a0cf218dc82b06e22f6c18d89ba86e30cf431e8bce83f7000c181915b24fe07ea19ecb2717c22acc98889b683f707ec32c419b808e2cac53e898d03362b2a19ac04713762bec5f48b2f157a4d9c381431ba60e2cba17dc38f0a1d0b768b590890b890b2619e814912a10a0611b8614836b45ac36b802f0ef1003e14085ea8007000c1928327066a06d41de82dd0592123483e839d071a183c1538099011e118c30186b705aa173410f9067091a183c231901d0b7a023c2e78295063e0c9c23d8819073206e42848141096e220428f86411f72003a164d21f06e2000c19a83bd05ba06d419283270592124417d8697009b01342b2843a85f7000c19a83bd05ba0b242489201063e0c941b881b5064e103418d842705f610ec1b583b3003607cc10782250ed61ada206c81908190b2618f837110320b221dec1f50b3618d416a42dd877a419c00183bd064e121c21281b520be000c192831f09320b74017836b08c9126619381b9036a0cd4001831f069e0c943c5842d03ca173435284658ef21e42216c5b505a910961de833525d10ef60da800308960dc41d692c303ea0a0a1b8c335240e1092158c35d008d09d635682d4836b0c7c13a8327063e06d4283842c836b3d2490f81b48503) (ReplayFast.packedGroup 6 0x128403e85b9003e0b6444440d583ba035405bc5a3016d03561548bce815714245e787cf077d01fe00287cf0f0101e6105820d0ea901d604a8003064a0d748a381e503e60c2c21280d480db0c9437b807500da1aa497e8095051a0b1408a82af021615cc35b835500ea0a3403692fd058a045404a82af0c9e01e407d807f0ad602ac03385a3028b06e43ac8e5c822b01e407d8075051a01b497e82c500fe193c04a80b98a860ce40f9828280f30a3403a806d25fa03ec162807f02a21aa404a8079055e042c2b991470d6e07741aa850900ce3d843dc407981f602ac03a828d00da4bf4162807f0d52106404a811500ce193c03c81f3028a108c05c85cd06e614320a2c2c703ca193c05c82750946173497d84b50492126c36883ff0d7a177a03cc2d5085a18d415982b500f200c421183ed06f504565ef8b9717662dec96b8bc4815701d497e828d01f601b4162807f0d52025481780ab022a193c2a1833903e60124178822a815701d4146806d25fa0b1481786a9015604560be8187028902ae03a828d00da4bf4162807f01f611fc03385a3075a151485f864f0aca40cc2e38961017e02ac30540fb80ea0a3403692fd058a01fc35480951cfe04549d081b9044e0abc08585730d6e035c0c78067068a01ec07d418f9cfe0a3403a92fd00da0b1403f81510c7a063c5bd42d98c7a1f0c34886e90f0a497c4a58ad91f622daa113c28d022a01d497e806d1cfe046409182c500fe0544255864f012a1e6411380670a064c8c1e185cd0d52215c124833e844f18f40c7d2af178904562558075051a01b497e82c500fe193c04a8115055e05e68a3816983ca100a08ac075051a01b497e82c500fe4ba4033815102d2077408a4169964e18f40bc8385133a2b6454782ad16fd045604a92e90956193c16a82b305e2170c269407f8d52193c04a81f5077a3d242cd805706de215c124825b0c6a0ffc2ef80d709a2434c16c834b07d901d604a924f051a01d437b837880eb0a3403f864f012a12ac19e82c500ea13542818151164e18f47cb872725d204640938115055e042c0b4802f06ae0ffc03d874c82d30abc97481230a1e173410582f5065a3ebc113411582a218f42d3859080eb0a3403f833d058a025403a82af247215ec064815100ce001431e8f6124be2dea064c1f50b02160c287914680eb01d424f833d051a01fc04a81150192054208ac28d058a12ac0fa81150246049c346844f2742046432787390841045616a83c509a501fe08a92fd051a01fc0b4837880ff063c97e811506ba0abc03f828d24720cf497485870715063e04a811500ea0d749278067055e01fc04a828d031e48e419e858706060e2e08c828f0a1d0c0e8a381f30605045608a835d25fa0a3437b81958a1207b4593418f875a127c00285a31df62db423881951701045603a864f012a0a34255833d031e0e2c08a850325d20464091812708a60a3c05883c30ebd0e2e2828f4e822b00141338b270f76401408a418f8afe06dc9e3844e80eb151403a838b0e62063a03ac28d012a483c22088c300e911061468095241e0d7473f8509205e173c0028be10af226da12ac5e109ee095208acaf512c22ecc08a8ab2877f1f0c348875d0f0a164c31284c3172d05465b98bd515de256c5d681ef02a216ea0f7c1ef17a905e63db877f15ea2f7c5d98b7b02f226da19dc47508de251a181c6330b0a0ec426942df8b6e29ec36942c591922044435881b112621c445442a98c7a1762147c81110d622e439f88a884770b540f981e5064a12c408b840c812b0c9404a41259e0218f40ab4095863e025205cc4b70aed02b67cd85a709d1025619382ff03360c0c14680ad0172049404a806d09d60aa4167850904760a3c27c42a98c9e153c25986ff05c61a0c27f81a7077d0a3e11d85090cd21eec7cd871f0f1a17ac3ce85ed0baa120211dc2df11fd031e289862b12c1025618180b9024a1424146844105fe02b448780c7037202542748f9a83db169c3a7412585fe066c05c844106060a3419e8157164e18f4327833b0c7a1d2a064c067000a15f205cc2cf088206e405c80c905fe066c327825b05e207d42cd82490b420c0c14686f70aca04940cfcdf30c51049631986a90c9e04942b4823b0a2616ca092c1250dd63dea064c1f50b3618cc2d082ff0336193c14781970c8a132c22940b9851a0c0c0fa871d088206e417f80ad019202e4063809509d22e8431f8f9a818f24fc58a811b033d02562d3863f17da268c5b48095129902e60fa871d088206e417f819b0c9e0c0c14684ab067a1ce40f680b90c8a0b1409181270d1a4a6a05cc0bb018e0aa405c464583ea16841d582ff03360cf4255864f06060a34161825b0b3615948a482f10c3e15a4346862998de2044435869d109d187e09281170beb13841714441864e0bfc0cd90bf18de17d414683031cfe40cc0d3864f0a8a171c056844108fe019c1d685a312c20b3c305cd191ad5110617f80ad051a0c0c0cd90bf18de17d473f85092066069c62e832d121e182c08c84410b224664593460b9f360b7a2fac19b217e40cc0d585450c9e07d438e85c50b3611fc319827b09fd17b65378aab130a2a848fa8ab68bd72a5c5ce89a31b2a2b7a2eccf610f6d0bc610782f10d8d175608d8001088202543c442df931a24fc58782df1629067e0dc819e82af)))) (q (q (q (ReplayFast.packedGroup 6 0xbfc1d08389004e0452027c049024e048c014819b055e0a3446183708093000c014819b0ca642a415782ff051a451c03f92071b6e079405381c5037209d404487d110210016014819b0092194c0028075009e07d40f98542809f01d400280290336194c02480030e16013c2a180c900af015c302404f805201d40cd82ff000a194c11f820d051a0c9402482af07ce098409880850006013c25991d70826454c08284f4809f1a6c385804f00ae04ca027c70b0232194c094804f06fa13145cb407580520a34024826103360abc17f83250006451c0f281f503e60ccc05a806f103622e4465860711910016024802903360c9417f82af0ca60f9c14682610262000c85484ab00e6001474c923903de15ec03a8787024e000c03982af05fe0c9405b80f080eb000c03982af05fe05e2039c1f506810126014819b055e0bfc19280030ca601cc10180b1041a01e4319804903e601d2024c02903360c9400182ff00e6194c10180b100f218cc10682af00ea015c024815880eb0ce438586530256004c08282f726d20d4c0d780a526720dd41f083e5087d01ce0cd8653055e0bfc8a3807303ca07cc3a986330b7e03a40b6813f0b1619d2014c3250006025403a80ad055e042c01485730d52031c04e84c900ea025405682af0006042c2b986a9018e02e204ec003055e042c2b986a9018e194491c812705a60e241a08589004e0272063c5e123ce0fdc30a40b980060cd47a440b784160e82014c075015a0abc0858003012a451c1de81e503e615cc05b8333016a00a4232809e816f17848f383f70c1d02b603a80950dee031c23d80ad0c9e02dc05c40c7812a01d41de80ad000603f4354828d018e41f481b848d054e17840928853014a0862063c28d0006025407e8075015a06e43278565018e1a5c124842d1ffe19ea083c64f04920952056c64f000601d485484ab020e0b4c0564107812a193c19e8565000603f40dc8075016e12ac14691490282041c0b482d4820f0acc08384728283193c2f091e7029608ec270867e820f0bc40cf40b7800607d41b387c9091502561928094816b11240188279258e0dbc05a409580ea000c04a8107016e05041e086b923ae03242664141851a0de405bc28d020e02541578003215239fc05b923900ce00140ee857b04ce1dec5eb8f4d177d041e04a865100ea000c0fa8367068202ac8a386f70e16041c099c04f0b3d041e385865107521c84158812a816f0a3404a8075228e0464001838d23e60a3a04ac6f7016e0a3404a8194816f0a3404a8003215239fc033800504ce02da056c0ad024e03c406ac1d305e102b61d382d50b860acc178409580060a340fa836706820252055c1f5068206dc2bf93c7072a0ea409482d50c6a180c1d4859e80eb0c9416686f7051a000c17f80ab01aa02b407e8075024a193c09981b9020e38941288e368267174c2008254824b144c83e8295020f04942da40fda05e42fc2a285e9069a068496840ad8156035428482ff051a02b459340d581560bfc001828d2152193c73f833d0956019c0ab863d016e1aa42b282c3059e18e42578db7229208d413d861f0ad213fc2ac80d50b12009c0e986b701f7112c11440d5a3ce161c20640b7815a2c747a68b2c8157000c1a0836705fe0a3432780950e3a166c7a486a9061209243198583032e112c289932309f6321401281410d6d025605586ff020e06e42da874f03da025431f8b3c8157144c38e85c4812b07b431f871280eb26144c4891b1346263446989a9065e081a036cc7d0be5007e05d807c80070c9c18f809500da000c00f807500fe0abc25986530caa29ec055835d016e0ed4058820d0826454c86d86c5183a447427783f281571fb420b92dd01a604cc2944075803e02540368003055e02ac326807500fe02c410684b31f5a104c3629152816f000c25691f30eea048c2e681da8157007c04a806d000601d403f80ab016e03261578339090902de00182af246e12cc32981f5047e0834525841321b6454a055c09500da000c192801f00fe046414680750966194c1ae80ab075a02dc0a281b518ba1a4c099407f80060abc91b84b3228e07940fa807306664b1c99540738006475c8a381f303ca194c157849900e608340a182f322a501d604a806d0006194c00f82af23e601d4091812700fe0b7a03ac095000601d407d407fa3e6000c21381da803f0254036800300fe199400f828d06f102c600182d3047d01fe04a806d000645bc14680c9003e2f3c284807f02321f0c3ae81fb172d02ae146809500060c9428480b70156001434881dd0f0a08fc5e7928f00f101fe04a806d000645bc04a806d00060c948a38ccb03e607940ee81c5003e03241d682af051a02dc03f80d5093206d43a98737042a03a405882ed0e8201bc36a85128193025403680030ca6007c0fa82af05aa1a7c7a440858c7e1b645ff401f812a01b4001828d0956007c2818fad099e046426a828f1bce140c26a80030956133c0938123064a0bec1c781e5010a03f41f58310803f02540ea801f012a01b40018653064a0a3416280fb023203245e7863d15ea25843ee8bb2822b000c07e880505f1032625580c926e503ee157914703ca07d40f98398803f025403680030ca60abc146835d00ea140491c81190246049c2bd85850b0e02c41d891db1eca02ec062806f0ab6) (ReplayFast.packedGroup 6 0x1adc0a28446811b0c8404680ad0b3616843e486330c6a18b42c18a1902a601cc0b392bd0a5a0c7420385d7035e1b7a046c08d011e026620781bf01ca09dc2e481eb02ca179411b83f70195023e190808f06460264124868b02de0fdc04fc01723e6027a04cc08f06420c8c0f183fd01f60a9c150809907ee059483040fb86420234191808f03c60ff483e86110c2e076408e83f7052208a434b80fb087904760b2926d0239076624a84bd052614ac0b283f68137158c5e2408f811a0c7c04784070816024c29282470136006c0ec80f8848f024c0478631063a07660d786b70416184204dd2c7063e024c1bb840b080e023c04685fb083e0c8c31c82bf006600140ec901d0862075c2a89305088e1adc096826b05de000406d809b1ac907662aa8249088d075e02381cc811b0c84123840f143208f40ec81d7011a09341bb82550aaa0fdc60c860e84ab091c2078407203a0c84123840f049a286411e808d0aa20fda126c31f0125091e18b9060847f471c30c8bfd17f217fc152423b8006273a11ac63f138908ae293859922ca10bc29e91412039089e08d89c4844b484c5d2818c82eb195c0ba8ed907aa32c206ec0dd1c79086634c87ab07c6197210ac6b700d107f6017801d03f908460018a22827304e4148843283b703140d481db0061082e234867d26fd081e28a841c820b04140ea42038c923bc4856868083f7000c51241f589724d1c01841f383e2138a0f7c187037904d609a89fe83db491c25c41eb82ce0ee20f2c00314a5076e3198635022d075626593a881fb18f407e41cd8006295a0e2c4c70765058e16480db81b60e4a086c163021a0f541e88c64821b39841ee8c62819342e40cf403d8006282200fc017003d00560478015236600f420d84150186034c078403d802a185c08680c9007a07143e991b3011e0b2c15181cd03a7000c19541cd821a032401e81c50fa646cc04792bd0c85058e3998c68821b00542cd923f0c1d03260b1859b2366023c064810c82c746cc319857f25ba14a2086c5290976190a064c551019103e615f831c8193118404786b6807b005404786170c1e4064231923f0b32166c7e38059007a14940648574807b150429481e7097100560478457146e15fc85c871d002a3f1c1b5803d092e12743f187f30fea1acc0b18642807b28dc85c871d00b20dac22b8fc70afe023c304808f08ae28dc2bf871d21723f1c1b5805901f2073401e90b90e3a01642bf810c839b07ac14d410d839a0afc08641cd83ce13c2086c1cd09e500f601e8a3721720fa407c801508ae09c47e340f9807a28dc85c871d002a079c1ef862f07d2115c7e386a50a52043427e403d946e15fc85c871d08ae3f1c02c836b011e182451b857f21721c7422b8fc70fc612b400a87f5007a192c25080f901e605640e7c00300870c1433d403d8c72073c08986a4802b42e438e8059011e0dac2bf81c503aa077c0218523002a137c9b1868905363dc419540158afe023c0e980150fe6130200ac45721723f1c2bf81d50fc6457c0ed836b011e1c7400a8641038a077c0e9862106fa14c430882d303ca173c50f803d1439079623583f90c220b4c2e784290e8a1d2479687770ce225cc52341dba172075438e81c503be010c1be83f905a60034505892313fa25bc31d915c83ab074c2bf808f0fe61b420e9c457217215447e341c5838a1d0c2f084612172183c3088fc70aaa18820e2d1b3082e4b742318684837706ec2cc85810afe4ae41f841bba1724aaa0c7c64909c2063c79741b7839612340db819f073a014421f41b7891a45b42bf8246836b178c30741b3a13a434430741b18396091412e87ef271905e60bc83cd07b6318a0cfc1cb000607f20cdc00313a106560018a44817f030405f834c831f06ac2fa41878342068c797417da66611e481c85f682f339641ea8c6082eb0f741e88cac81531834054416d80321ca20b4d3332369056606090ae82af0a147c741519ae231940a48dce829700ac00c81fc828b0a4c308406d80da3bc20a0c1751c0104fe4a0833b12ad04ce2998fa123f1019615d8064825742e438e82b90722190a08ac25b0afe0454095413184b61f2428d412b84b61c7415c93750d4a42e2094c61b14a5049e38c8f0c824b18fc4ff41238c7e28aa08ac2b7021716642cd8059089103f631f8a2481e308dc30740e9895209f206dc00101b6095c6c140b380a202ca068c23113a9019625b8064819b034406985f8819303d42b740c7836206cc0c4843b011e102414040a181423f6205cd289141902de84d91ee816b003419540b1800627d2056d3c7019902ae001908a814f193c37240a582be11dc20a409da79629ea04ac4971bb90226309857301ad02162bf85cb0d2a3ad203fc4ab072e16b403cc3ab072e1b2a03ac5e11d6901ce34684f080af1944068834b0145013e0e790d6809301441314029a38a0932009c0f9094100160dd847c800700140cd916f0005001697e8003863e0c9c001802903360c9415780050092013c009805703ca07cc199809f0169015e0cd8653055e0bfc0019147047e082c24285430e16015a009c19b055e0bfc192800303ea0d9c2cd87c906120ef42c0858302561d64009404f8052066c3298049000a0bfc1928003015608441124049800a00a4024804f024e048c001819b0ca601cc19290a9055e)) (q (ReplayFast.packedGroup 6 0xc27f8633096e152c2cd86430a92495c04591f700fe1c146d48d5f1b76020c6ab410b8c22094c340405b8c761f043d6805b076d03ae8c98210808314440f285110006010452040e5808a144400182110082294a06bc6492772493c00187c920ce024401280bb00de007c2b4812f03de1c12048d0670c9204c404a84b7042a02362ac86bd2735010602086191fd1010632493b900823fa4001863f0c3a20a44b8866f0b9e02444ec85ab0429010683386492772000c96080411fd218fc0928829141e2884337934907f6173c3c7877280f3000c11a82111fd229ca03bc07500f601dc023819a80ef01440018fcf00ea011c01a807900ee0df42cc862d2772000c5208a5312f627e441d86690e3e36544f285ab0d6e4adc380407980a201d4023810a80ef01440018fcf00ea011c529897b13f2290c33491cd14761c7c0468d950bce279403c804080e74ee406b86230c220a143404041806a193c02084b323d6038c29b93c523d217a40d383bb069a409c0b3807301ae07dc35b807701c9014603a80510d524b047fb8075006a011c02893050d524b0435880eb017601bc44488a9119222c444984a107f611b478840eb8c9e00d4020824903024c1407582a70c2e03cc0e740eb8d52177c1ff80d70356213433f40e58b36160c1728c848093012407591c90b4101461d28075006a01043548db7038242a4028923d086e10f424a80e480eb15fc2cc8d932366178403a857f278e00d4327828900820484874828b069a0ea412186888217000c5164081861e020207bc30f0f49037693e8a1a8193087433140ad834e06a479740a789424d4486240a3800628d2042d0870109027e18382d1212d00ee01d90e481133f5c087935c810b0324880407f81ba348a03dc035008101e68d9808480cb000c4f640518856029a020c0410ca21aa42b980570d6e02543088e9b00ca16642d080510c6a050c04f867480cb015c04486a90ae61adc30b80ed01e618442e78e9b04b645bc03d800d1432019415b8343256a0c8c0858da70a62153c2bd8597029e0a748f184e300f2058c07b899c80f304ac482406580ae1aa42b986b71d36096c044861701da003450c807b146e03cc30885cf008202548b7865100063fdc05180ad00f201fc37182bb268611340ad85310af60194271814f143a03dc0b1812b92261d9c48540f793721d9c4d440ad8146010435480570ae61adc74d807b0c2e28dc7fb808901da003407b916f229a3dec0e985b3250e495a051c6a900ae15cc35b8e9b00f6185c51b8ff7011203b400680f70006050c03c81d32752495a04fc20b0be101ee02b861308b501060208057800620d2020c70900ae01046f340578082419c0018fcf1efe027c7cb87270f56016c4fc8bf312f5010609a83a3072201ec02b85830c12010202bc3a307221804328853f028612dc17e8679041a0ffa020c02b00ae010432883a3072218042c1863900f602b43d48f330e2a1a1a02bc02b07460e44300807b025602b405180570885028e328823d014504d603d812b015a194406080a282571b9c2ef407b87460e44300834300f64d0c22487a9008202b47e1407b86920cb40019067073e3f3c1d1839b0ca218cc346857f0b2e050c27186790a62153c1ff807b1f2e1f0c393876905ca0a541ac8b1516362cac2d48b0e823f030480d411d91aa089c48e411589663caa080c28702ad03ee0c386cc81f3061c96f40f1800627a2072c18b1bd1032e2ee8662818f494c20b40898d520222047c179011d02160428594817b0db40e240ada78e04aa052c191267d027e10c8a5e81370094241407f873e01fa02dc05b0cb902660018a0480ab03cc02a4095878e065c89f4093a5f22562047ce651cbe0f3c634408d89524f1451d4085800a16ba02cc00311c901567a091a70b4101462d085990b02190a025d16f0271010e0018a0a806b464c0eb80350922185c151804301ea00d42bf8491278e000c2cc87c90c1e031c1ca80f102de0cac0d0819d0095010e2bf803522da12449e392d10086000c15185990f92183c15383952206077c07884bd09ce06a40b7832b0097170407c4043a07a00d62bf93c70006012c1918043052a01448a1815f0bc6183405e871d0b32077410f80590d6e1ad408085470ae204b4283917705ba0d8417381350002047c6c880351b1d0146021804b278e014462e816508221ada028cc67091206d2021c04b0afe411402186c918ce15fc9e38c5d02ca0c5c243404380a2012c00191930afe172c12086170b323d040214051809615fc9e382b725de48dc0528114809715fc2cc857f0b36012c125857f00a214ec0bf84b3045501462bf80851ee206c2025c57f0e3a414c2cc809504ba0212002c323011a0c7c1908005081e0264056819f036e07f44bc80e4800b024c0658377011a0c8418f808f03fa19dc2038531013e03ec0028247092602ac07e805500a2016402586a7087e1e7c23580470136198426e811d0e5e158c494411d8ac6280a04dc6a7087e11ac298809a81f7072c50c40cb812614c4190808f011a0c7c0fe81e302de11ac06584930c96011c0ca92910ac503960658a5d086d024e0468321063e023c0fe809306c605bc065c48d14ba02cc21e408f811e486495e8130811f0c8404681e7143212cc202808d03ee054c15f813102ce14b418e8407035e) (ReplayFast.packedGroup 6 0x9e178802702164ee403c807307ee1b4431380f30026005c84d808e803b16ac00e864f22310076190801d00ae0fdc03a83230da215b400880a9014e030c0028003045202dc0fe83c7007b023c009402982d63cac0898f86803b01d402b83f70da203cc31193512101006e001805a800f019c01480510c92001400190670d52004c330801d003618dc25b84b509ae1b3c09d867f22160b8c8db80bf030e003434386630086001c023803d0442484c3ed8225009e200c959404f85de036a01ec051000a192400190670cc21aa400e801b09ae19fc1718187001a019c09d84b70c6e12d401486cf236e010c0038013011e297418682f10079010e324800500860ba41d6401d88b20f1a00dc00d00a2192404680030cc2063c27f801b01aa419c00980050cc61444027801d0202088c17680070405007630b801d0451013e9b181fd009e052c160401d803e01a475e401b80a2419c0338649000a000c98c816d0766006c160929b0a220072033d30500a1010e021801280b74c641d94047800640b4023812f00ee08a2014c051020e00a47fb864900060274063402980a200a432480ca8053016c01480510c92154c001903720fa123492785e901924744223832b042e146405081ec80b7019c02d407780360bc2033d06700a1016e19483508053041c0288649096600a2028c05105c20792028c00300b64a44006805080b7003403b40559e463a1c316858705e1014602a805b00a20ab4033407984b60eba03ac445002101ae2368012802300440e64067802227e202dc01113c9015600889d080a300444bd404b8a9e028a024c3830025011e11992e4808b346c05140438086398473483cd1cb5010e0218e5f07a23962021c3d707963992020c71b03aa15fc99a403d894e08a405e80aa80130c8c0044035989a145c65d401d803600742c4402f870e004a012c00314a1005e73b802f078d004e00b8a831606004c04c863d004a4b345ac401380264c140128b5915062c0c19b8013000a00f459c863f233200344ca4025804a45f40094025801a03c400181250026019c002803d00064c044b74017a2de004a00ac0dd1481004e02180470026010c12c835f0085004e021835f0006004c03a89c101e202e402140138026010c01e863b002a005c980897e802f07cc0214015a33a010a009c0430c761ef40218f2914e10046001805a801f000c1044005800600440028559006a011400280510a2245bc008923b09c219249dc853120ce153c0078091002600540208a4113d227bc4f592d714a500562478aa48027001401a916f008a014403280e500f1003e00b8025017601bc00f812f037a1c144724005809200548b7825b002200d48338f5d09ba1534009858d0cda10143e48005092a01f405a834f07fa07d421780c5001e281a024d0670022034c01a81df0026163406684050f9211ac308804b052a096c0d685310a0a487c10e86b50b42076c1be811914821f9c7cf8064802b004401a8330802700442c681df006a12840098bb88023005402280350006096c15382a122de012c285864b243e087435a871d0b4218cc31a8581143206cc27f8105034a01fc2f78df3063a020c008818d016900460358035002a0a9c150804b0c96142c90f86b50c6608742c081b309fe45bc03f85ef1be6020c31a804504b61c7450c81a5063a14a42d0805520ea0124008841f010a049c0c98e54810b02140ba8e4f03d237e2035c035002a0a9c150804b0c96142c90f86b50c6608742c081b309fe45bc03f85ef1be6020c31a804504b61c7450c81a5063a168402a806b20ea3934042c10d0325020e9998fba80d70054025850b243e1ad431a804504b6087438e8a1922de192c3198581036613fc0d282a1054e01fc00185a1020a0634035407fa18a3cbc2b48025218501ae2f7831d0169015610f8223218d012e8b1821d0ccd005630b8f5d002a0fbc02a40159eba45bc12d86170c22005473b83e50452012c2029370809707dc30b83e50c221174022803502b24d2c8b5804b070202549ad404b88ba021200acf5d22de185c308806b236601fc02592b90bc20052025cf5d00d601fc30b842f0095005601a934b263e005203fc61720fa0fa40dd406ba0ce01ac025c6110c2e3d748b7804b217201fc2cc857b0c6601142d080350006197c23585cf0a0a13fc0d285290136125405783231be6063c83880c5001e020c0458b050166262a062c08f032502ce31f80d10d4102be059829e8137166485c863322de012c7ae865f09fe069401a86110c2e01fc02280030b4211ac22e815925ee45a42fc82e31fa23cbc191832d0136248439789e8813700d4045c0211481020e0328021042101ae7ae861707d2096c0228035009601ac9e3857f0e3a097c9ba865f0d1200b420287b325ee02bc958406b9eba096c025865f0c2e0fa48b780030c221174022803500fe01ac135820f190a17e425385971e5e014404492b121a6035c472407f8d9a03ec066404b845a012c117406b9eba185c1f4916f04b6184422e8045006a01ac0ac820f190a17e433d84a70b2e1924797805121a60224958406b9eba185c1f4916f0c221174325806b00fe031404880cc80ff3d7430b864b008a41d48b780030c2201fc7e881a5028e136c0c6810f013618e46d380b480ff185c1d2864b0f920e54022907504b6))) (q (q (ReplayFast.packedGroup 6 0x8440aa8064801b0204025400b8646019a004c053004e005c31c805f09ae002408a40018146000c0118013011618dc31a859d01fa0044006805f00020fe400a8531009600d43778d410016053c892400b8116484c04780430006026c0c680930016245a01ac0230c6e18d400880150026017c90980270006010c748809b031a24b200ac0172216022427f40018c6e000402580a500ad000600992130872005400986350022017c31b8047006a000202fc0a30006005c99a92e4806b18d490980430146046400182ef002e06341918f8d00cd00460518003004601d4009808b0c6a167407e863724261374052916b00ae10e400a801100be0554520401580ea000c00a40138046004c26c84dd04f613b4052916b006a015a052d10b004e005c18c86f8813f09942b3409d98fe02d204bc09f0169022604480b4811f088c05a408b844202d2009c3f10025020e3808a43042101a60a780e900a9004e00980688053420422e80288103014c03383231b3901fe2ab845d210101260178049142901ee077811d066e2484175806480ef4c7c86c406380c605dc4fd406b827e01ac036894880e318fc055406f83ce022a034c06900fe020a034ccbd1df601ec777401b8646006a02fc065005e0124586401181523be2002c0050021014e0568010809f03ec00840438086004201fc18f002100e61018010805300a40084037a4a60042011d23b0021005e3248010800302d40118d891b62005c10d82211afe35f413781c30066484c0008039278100ce8338010802f004483380110046362461580e100be005c01b8db1014602d41808dad00e6139426e8d9f1aa636bc1b49031075a1f640cc8a5d0066014c253841f1cee35f40008db304ae09cc7854039807e095c37986f50dda1c3c0f080690de1008e0089193016a36c403782171afe08746be81c30446000c01186a31fbe490c6d9803708ce00e46a981111b3214e40a888e4807709ec2764039806e13946d64023807202d46d8806f042e35fc10e8d7d01b235c40279333275643642b78d531b32356c16d85350206008a01cc0b5043a35f41118c2b007236c41e4803b00e236b40538d9f09ca0da40a89333078d005e008864b002e00dc2728660806f0044053850b07e9005e00880770a16029c0088d53016a0c046c48db11856038402f850b09ba36bc0cc80371afe084c00b8d7d0e3a36cc13985ff08aa03dc12782510fd2361201bc0111b6230ac28580731b3e0da48c9864b0146362403781ff0452129c0f381f10b2e190c85286890abe36140e38d71037206240b9843b000200dc04b85b10cb5018600180bb0aba01840318323018501de7ae801080c301dc05f808f000602ec6cc8de111ca018407f855d016a05247708cb11ca23d4c110821b03724b7c7688e731cfa05cc0d1819d038602047718e0d0dba14cc0524077802202fc00180c5013a0c8c0318ee109ca142c03b8ed8813b031405f800301760274063832300c5031e77184e11dc1027605a85330646018c04e8e52818b02ec2ae80c38372000c055808f11ca0314490891d066e030a05fc003017e02ac196808f0176157447281b901862484062c11b1ae1030e01080ba817f004433580bf0169023e008808f000619ac05a812d017f0c04136408f802202d41808003025a060c00180c300c602d409680bb023202fc770809d1bc205cc70681910206029436e8fe7027a191c047902a8187000c191812c817f04cc4e280b90c8e176a05ec14d0acd013e07a804e8177000c0488a4080c7018c99240b980ca0cdc4e2409d80220c040d284e1013901de772807700f63b447a98cb0809b013421f40ab815607ec00880030172019400280bb060208d454a9301001a260205dc011232606e4001812d1ace45bc08e40b9815602dc048801104220194001906700da0dfc0108299065e25c419089d8816f00440fd8005000628aa055c01101d602ac05b8003145d02de032827f002102ae001801122de0194050c63d259a271204dc60b01be01dc0fc8d74811b14c429980aa81170c340bd4085a20a127a03fc07300ee3322009c01300fe01e40468cb8802702146618013199d020e783808b19b500d6041809b006a02a403980a118a102a677a85171c2100d603f80790069026e04d807f00f2330204dccd900e63be2041c09b019e020c05440858106021477940b5a43e004202ec07f00b902ce00883ad000a127a057c02f015d023e298808e815f01a42c740ab80aa016a054ce1b1e36145c78840a7985636c403d8da281474c1400840a199a2145c66c409d89b6016a04dccdf0e6a315204cc0991cc239a403d8c6481330264042808d18d10266631807f1cc9025698f8de5094902468c98010811f014402d40138796004a046c3d10025022e1e78012810b0f4c009408387b2004a03fc3dd002501ee1ea801280f30f5c0094077879a004a039c3db002501b623a801280d3169400940678a2a05c202dc5290145015e29780a280ab058405140518966028a027d3ab0105011e327808c8087111407c4029800e01b200bc467002d0076118823e800f00740038027a2de004200ec64f003a000c30b82a7223220d41ff867f0d060d1c311401d803a009c328807b110a0d0c15b8205256a0c4c19181d101c600a2013c01d00aa193c88c82f1057a009c1a3851f0625) (ReplayFast.packedGroup 5 0x24000837d0046053c0298115001a14c40258fa50021003601381a5002e029401d84fe80170024000837d008a290c0084009814600040118075004e005c00480450016039c00d806f002600342ab855909c2003c1918297080a0054098929b022e15fc0c585d1040e047c21d40158146008c0008009008a002c073800f004e005c00d83230006003426e806f0c6a0b0404e8109031a10d404c400f8146009c00b8323001d003605180010012011400580e7004e005c00d806f001a004e03a8003096a12dc2a5901100610036013801700020024011804506520df4191803f09fe290c051802300020024022800b001a009c00b80e70036442c001806f10be0e0419182e30eda0cb413d84ed0556294c4b88a2b003a2762006c0a30006005c8b3803706d646dc020818c8017028c03a81c908be4eac9998521008605a4000837d0046009c001801706460b8c98c853109ae035411490a508760fe40058065042215843be872d06b6271419789d8801704dc7c590c8801300240298027002e012c02a82e28013014c00080090016028c00b816d0afe3e32004c0010012014c0138003002e004c191800d05c64c6433b40138146014c0008f7b001500360c2843a8013028c029802700ea005c059811f085e0ca40068323010200ac0b6824507021742000c075004e005c0008365023e01fc006800906460b8c01c8013010200b47c680850b7a19da009c0a3004601d4013801700020d94004832305c6135c194800d00fe129407680f304d2013c001818d010a49dc10390b901aa025c11440098146008c03a800106ca003403f84a501e6013c001812d0012004c008802f002a238c61080731ae9005685c80288027008c26e803c801b009c00b804b008a442c18a82e28013028c038800108d601d40414001800601d452080030002442c19680132426010c004800d031a00540a080198042248200ac0a30026484c0218009000200340c6800300da08046b580791ae9004605180aa801b028c001801725ca017c13d91ac8003028c00480130116484c0218003009600040c681190b4203f4008800323f23e4405180fd0f810006051802300ea137402585310012004c9098043000604b404d8001002a10fc035804925d62902000c0a3004601d426b800900021384001812d022e004c909804309ba026c0388531003e022c27a806b0ac62902004c0a30002008c03a80132426009c00b814f034a014c004863304f613fc298804b001a006403e80c1006a15fc2e8815d00e2021c9088210806b028c02585312426000c00a84a90a3a1d947c884bf009a012200ac0a3000603f4008c0a300ea)) (q (ReplayFast.packedGroup 4 0x45843b987710eae3cb409b8e43005e272a005c0a30162009c00080070bf602dc0508a2e8013028c4728091148200cc05581b9025a00246ba800b00e601e405e400b898a44443ab805c8013028c177400180b2000c05180010016009c004807b0646018a005c0330122003416b80011482003c03b817d02d22954051806d00c23b9c772800b13f5003e0518a41001a0b5c0048001001e395c1a78095064639a40368200801f028c520800d0002002408c8013001e484c0c6814f0022298451589f700d208e44f14011801a290400080108027028c52080ab0402046c0368018801f290400680010012003c008c06d0ace1dc479680b114b2002c92a400f85ae298432391710a6214cc028832300b60d3c0d2831a801b002401380a3139e08d44df811d23320ca44b5400b8bfe17f404f400980060004013800b069e018c048800d06520022006c0a3025a06e46b4400b8642002600580090002009c001823b14c227dc2288a4c801700cc0518009000603f40138001001601944b88a2f01724662005c0a30012000c07e8027000202bc01289f313964c444ba4009800600cc0138001001227d404880a3148201b42b387730ee21df43ab8f2d0e5a2fcc4b5897112fa4b8409484c48013000c051800114c2048c4fb8027259a08ea000c0330016) (ReplayFast.packedGroup 2 0xc00483230146009c00080070016274c00280b101fa474c4f3400b814600240588091148200040038027000a03f40058051001a02340318f9a801b024400480b11482009c2b087710efa3cb43968e4326ee0c8c4de400b801602c40488a410066009c00080050a66))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29104 : (runProg 6 (evenMask 217) (s29104,get4 s29104 0) p29104).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 51] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h44 h46 h51 h54 h61 h64 h76 h84 h94 h96 h107 h115 h116
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s29104 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4080,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5355 u26 26),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z6533 u28 28),Z1894,Z1894⟩,⟨Z2888,(R Z7302 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4486,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z5448,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2058,Z6818,Z2058,Z2058⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7614 u44 44),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4837 u76 76) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1429 84),(R Z5592 u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2269 107),Z6900,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3521,(R Z7819 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u94 Z681 94),Z5212,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1720,Z5750,Z1720,Z1720⟩,⟨(R u121 Z2541 121),(R Z7103 u44 44),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4264 u26 26) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1010 84),(R Z5374 u26 26),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1925,(R Z6733 u16 16),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7398 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,(R (R Z4630 u51 51) u115 115),Z291,Z291⟩,⟨(R u84 Z1215 84),Z5486,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2078,(R Z6841 u28 28),Z2078,Z2078⟩,⟨Z3341,(R Z7719 u44 44),Z3341,Z3341⟩⟩,⟨⟨Z473,(R (R Z4939 u26 26) u96 96),Z473,Z473⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5641 u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6942 u16 16) u44 44),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3610,(R (R Z7851 u44 44) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z739 71),Z5274,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,Z5786,Z1753,Z1753⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7148 u44 44),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4312 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R (R (R Z5398 u26 26) u51 51) u115 115),Z1064,Z1064⟩,⟨Z1977,(R Z6760 u44 44),Z1977,Z1977⟩,⟨Z3018,(R (R Z7444 u16 16) u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4702 u51 51) u115 115),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1282,(R Z5511 u96 96),Z1282,Z1282⟩,⟨(R (R Z2159 u44 44) u46 46),Z6860,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3388,(R Z7754 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z532 107),Z4995,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1591,Z5684,Z1591,Z1591⟩,⟨Z2431,(R Z7018 u44 44),Z2431,Z2431⟩,Z3668⟩,⟨⟨Z811,(R Z5315 u26 26),Z811,Z811⟩,⟨(R (R Z1791 u43 43) u51 51),Z5842,(R (R Z1791 u43 43) u51 51),(R (R Z1791 u43 43) u51 51)⟩,⟨Z2761,(R Z7184 u44 44),Z2761,Z2761⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4402 u51 51) u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u94 Z1110 94),(R Z5416 u26 26),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u71 Z2018 71),(R Z6785 u16 16),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7469 u16 16),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4792 u26 26) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,Z5550,Z1369,Z1369⟩,⟨(R u107 Z2222 107),Z6884,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3449,(R Z7787 u44 44),Z3449,Z3449⟩⟩,⟨⟨Z635,(R (R Z5049 u51 51) u115 115),Z635,Z635⟩,⟨Z1659,Z5706,Z1659,Z1659⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7069 u16 16),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3733⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5335 u26 26) u51 51) u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1846,(R (R Z5866 u51 51) u115 115),Z1846,Z1846⟩,⟨Z2853,Z7260,Z2853,Z2853⟩,(R (R Z3998 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4103 u51 51) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u51 51),(R Z5360 u26 26),(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1900,Z6715,Z1900,Z1900⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7355 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4508,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z5453,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2064,Z6823,Z2064,Z2064⟩,⟨Z3318,Z7653,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),(R Z4879 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5596 u96 96),Z1461,Z1461⟩,⟨(R u107 Z2274 107),(R Z6913 u44 44),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3534,(R Z7827 u44 44),Z3534,Z3534⟩⟩,⟨⟨(R u94 Z692 94),Z5233,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1729,(R (R Z5774 u51 51) u115 115),Z1729,Z1729⟩,⟨(R Z2556 u115 115),Z7123,(R Z2556 u115 115),(R Z2556 u115 115)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4276 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5378 u26 26),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6742,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7416 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,Z4644,Z296,Z296⟩,⟨(R Z1232 u96 96),Z5496,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u57 Z2089 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3355,(R (R Z7737 u28 28) u44 44),Z3355,Z3355⟩⟩,⟨⟨(R Z487 u76 76),(R Z4945 u26 26),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R (R Z5646 u51 51) u96 96) u115 115),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6976,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3616⟩,⟨⟨(R u71 Z746 71),Z5290,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z5820,Z1757,Z1757⟩,⟨Z2683,(R Z7156 u116 116),Z2683,Z2683⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4350 u51 51) u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1073,(R (R (R Z5403 u26 26) u51 51) u115 115),Z1073,Z1073⟩,⟨(R u7 Z1987 7),Z6768,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),(R (R Z7450 u16 16) u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4716,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1320 94),(R (R (R Z5516 u51 51) u96 96) u115 115),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2171,Z6864,Z2171,Z2171⟩,⟨Z3422,(R (R Z7763 u28 28) u44 44),Z3422,Z3422⟩⟩,⟨⟨Z548,Z5009,Z548,Z548⟩,⟨Z1597,Z5690,Z1597,Z1597⟩,⟨Z2435,(R Z7027 u44 44),Z2435,Z2435⟩,Z3675⟩,⟨⟨(R u65 Z840 65),(R Z5320 u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,Z5850,Z1818,Z1818⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7192 u16 16) u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4412,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1125 u118 118),Z5424,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2023 71),(R (R Z6791 u16 16) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z7481 u16 16) u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4796 u26 26) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,Z5570,Z1375,Z1375⟩,⟨(R u107 Z2226 107),Z6888,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3456,(R (R Z7792 u44 44) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z646,Z5056,Z646,Z646⟩,⟨(R u65 Z1689 65),Z5715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2485,(R Z7073 u16 16),Z2485,Z2485⟩,Z3739⟩,⟨⟨Z897,(R (R Z5340 u26 26) u96 96),Z897,Z897⟩,⟨Z1855,Z5872,Z1855,Z1855⟩,⟨Z2860,(R Z7276 u116 116),Z2860,Z2860⟩,(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z997 84),(R Z5365 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1911,Z6719,Z1911,Z1911⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7372,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z247,Z4540,Z247,Z247⟩,⟨(R u71 Z1174 71),Z5466,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,Z6830,Z2070,Z2070⟩,⟨Z3323,Z7668,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4897 u51 51) u76 76) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u94 Z1474 94),(R Z5610 u96 96),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2282,(R Z6933 u16 16),Z2282,Z2282⟩,⟨Z3550,(R Z7835 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),Z5251,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5778,Z1741,Z1741⟩,⟨(R Z2582 u54 54),(R Z7132 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4294 u26 26) u51 51) u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,(R Z5390 u26 26),Z1032,Z1032⟩,⟨Z1954,(R Z6746 u116 116),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z7425 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4668,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),(R (R Z5500 u51 51) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),Z6851,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z7742 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z491,(R Z4950 u26 26),Z491,Z491⟩,⟨Z1555,(R (R Z5658 u51 51) u115 115),Z1555,Z1555⟩,⟨Z2401,(R Z6993 u28 28),Z2401,Z2401⟩,Z3641⟩,⟨⟨Z788,Z5300,Z788,Z788⟩,⟨Z1761,(R (R Z5829 u51 51) u115 115),Z1761,Z1761⟩,⟨Z2719,(R Z7165 u116 116),Z2719,Z2719⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4368,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,(R Z5407 u26 26),Z1077,Z1077⟩,⟨(R u7 Z1995 7),Z6774,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),(R Z7456 u16 16),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4768 u26 26) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1328,Z5529,Z1328,Z1328⟩,⟨(R Z2186 u122 122),Z6869,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3428,Z7771,Z3428,Z3428⟩⟩,⟨⟨Z609,Z5032,Z609,Z609⟩,⟨(R Z1602 u96 96),Z5696,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u107 Z2440 107),(R Z7033 u44 44),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3694⟩,⟨⟨(R u65 Z849 65),(R Z5325 u26 26),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R (R Z5856 u51 51) u115 115),Z1824,Z1824⟩,⟨Z2827,(R (R Z7198 u16 16) u44 44),Z2827,Z2827⟩,Z3886⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4448 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1137 7),(R Z5431 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z6807,Z2044,Z2044⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7520 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4800 u76 76) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1385,Z5576,Z1385,Z1385⟩,⟨(R u107 Z2234 107),Z6892,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3498,(R Z7799 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z651,(R Z5198 u26 26),Z651,Z651⟩,⟨(R u65 Z1698 65),Z5739,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z7077 u16 16),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3758⟩,⟨⟨(R u84 Z903 84),(R (R Z5345 u26 26) u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1867 u116 116),(R Z6313 u16 16),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2873 u115 115),(R Z7289 u44 44),(R Z2873 u115 115),(R Z2873 u115 115)⟩,(R (R (R Z4030 u51 51) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1002 84),(R Z5369 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1921,Z6726,Z1921,Z1921⟩,⟨(R u57 Z2935 57),(R Z7388 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z269,Z4580,Z269,Z269⟩,⟨Z1197,Z5472,Z1197,Z1197⟩,⟨Z2074,(R Z6835 u44 44),Z2074,Z2074⟩,⟨Z3331,(R Z7687 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z440,Z4925,Z440,Z440⟩,⟨Z1485,(R (R (R Z5627 u51 51) u96 96) u115 115),Z1485,Z1485⟩,⟨Z2313,(R Z6938 u16 16),Z2313,Z2313⟩,⟨Z3593,(R Z7845 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),Z5262,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,(R (R Z5782 u51 51) u115 115),Z1749,Z1749⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7140,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4306 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1053,(R Z5394 u26 26),Z1053,Z1053⟩,⟨(R Z1973 u118 118),Z6756,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7437 u16 16),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z5506,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z7748 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u43 43),Z4977,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1563,(R (R Z5667 u51 51) u115 115),Z1563,Z1563⟩,⟨(R Z2427 u43 43),(R (R Z6997 u28 28) u44 44),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3647⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5308,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R Z1787 u43 43),Z5837,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7169 u44 44),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4384,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5411 u26 26) u51 51) u115 115),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2010 71),(R Z6781 u16 16),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7461 u16 16),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R (R (R Z4786 u26 26) u76 76) u96 96),Z334,Z334⟩,⟨Z1352,Z5540,Z1352,Z1352⟩,⟨(R u107 Z2217 107),Z6875,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3439,Z7777,Z3439,Z3439⟩⟩,⟨⟨Z626,(R (R Z5042 u51 51) u115 115),Z626,Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5701 u51 51) u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),(R Z7053 u16 16),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3710⟩,⟨⟨(R u65 Z856 65),(R Z5330 u26 26),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5861,Z1831,Z1831⟩,⟨(R Z2848 u51 51),Z7227,(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R (R Z3986 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4464 u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1145 7),(R (R (R Z5438 u51 51) u96 96) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,Z6813,Z2053,Z2053⟩,⟨Z3254,(R Z7550 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z370 71),(R Z4822 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1391,Z5584,Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z6896,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3505,Z7809,Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5204 u26 26),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R (R Z5744 u51 51) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7084,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3762⟩,⟨⟨Z909,(R (R Z5350 u26 26) u96 96),Z909,Z909⟩,⟨Z1871,Z6449,Z1871,Z1871⟩,⟨(R Z2877 u115 115),(R Z7298 u16 16),(R Z2877 u115 115),(R Z2877 u115 115)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z5356 u26 26),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,⟨Z1895,Z6597,Z1895,Z1895⟩,⟨Z2897,(R (R Z7303 u16 16) u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4494 u51 51) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5449 u51 51) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,Z6820,Z2059,Z2059⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7616 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4847 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1435 84),(R (R (R Z5593 u51 51) u96 96) u115 115),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2270 107),Z6903,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3522,(R Z7823 u44 44),Z3522,Z3522⟩⟩,⟨⟨(R u94 Z684 94),Z5219,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1723,Z5752,Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z7107,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4266 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1013 84),(R Z5375 u26 26),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1928,(R Z6738 u28 28),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7404 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,(R (R Z4632 u51 51) u115 115),Z293,Z293⟩,⟨(R u84 Z1221 84),Z5488,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2080,(R Z6842 u28 28),Z2080,Z2080⟩,⟨Z3351,(R Z7723 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z476,(R Z4940 u26 26),Z476,Z476⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5642 u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2332,(R (R Z6944 u16 16) u116 116),Z2332,Z2332⟩,Z3613⟩,⟨⟨(R u71 Z740 71),Z5275,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z5787,Z1754,Z1754⟩,⟨Z2677,Z7153,Z2677,Z2677⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4316,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1067,(R Z5399 u26 26),Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R Z6762 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),(R (R Z7446 u16 16) u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4704 u51 51) u115 115),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 Z1315 94),(R Z5513 u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R Z2161 u46 46),(R Z6861 u116 116),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3390,(R (R Z7755 u28 28) u44 44),Z3390,Z3390⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4997 u51 51) u115 115),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1592,Z5685,Z1592,Z1592⟩,⟨(R u107 Z2432 107),(R Z7020 u116 116),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3670⟩,⟨⟨(R u1 Z814 1),(R Z5316 u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1793 107),(R (R Z5843 u51 51) u115 115),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2764,(R Z7188 u16 16),Z2764,Z2764⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4403 u51 51) u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5417 u26 26),Z1114,Z1114⟩,⟨(R u71 Z2019 71),(R Z6786 u16 16),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R Z7470 u16 16) u44 44),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4793 u26 26) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1370,(R (R Z5561 u51 51) u115 115),Z1370,Z1370⟩,⟨(R u107 Z2223 107),Z6885,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3451,Z7788,Z3451,Z3451⟩⟩,⟨⟨Z638,(R (R Z5050 u51 51) u115 115),Z638,Z638⟩,⟨(R u1 Z1663 1),Z5707,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7070 u16 16),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3735⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5337 u26 26),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1848,(R (R Z5867 u51 51) u115 115),Z1848,Z1848⟩,⟨Z2854,(R Z7261 u44 44),Z2854,Z2854⟩,(R (R Z4000 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4104 u51 51) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),(R Z5361 u26 26),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,(R Z6716 u16 16),Z1902,Z1902⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7358 u28 28) u44 44),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4510,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z5458,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,Z6824,Z2067,Z2067⟩,⟨Z3319,Z7654,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),(R Z4881 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5597 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2276 107),(R Z6917 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3545,(R (R Z7828 u44 44) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u94 Z695 94),(R Z5235 u96 96),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1735,Z5775,Z1735,Z1735⟩,⟨Z2560,(R Z7124 u44 44),Z2560,Z2560⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4282 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5379 u26 26),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6743,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7418 u16 16),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z297,Z4652,Z297,Z297⟩,⟨Z1235,Z5497,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6848,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3357,(R (R Z7739 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),(R Z4946 u26 26),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5648 u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6980 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3618⟩,⟨⟨(R u71 Z748 71),Z5292,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R (R Z5823 u51 51) u115 115),Z1758,Z1758⟩,⟨(R (R Z2688 u20 20) u51 51),(R Z7159 u44 44),(R (R Z2688 u20 20) u51 51),(R (R Z2688 u20 20) u51 51)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4352 u51 51) u115 115),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1074,(R Z5404 u26 26),Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R Z6769 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4724,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1322,(R Z5519 u96 96),Z1322,Z1322⟩,⟨Z2177,(R Z6865 u44 44),Z2177,Z2177⟩,⟨Z3424,(R (R (R Z7764 u28 28) u44 44) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5010,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1598,Z5691,Z1598,Z1598⟩,⟨Z2437,Z7030,Z2437,Z2437⟩,Z3677⟩,⟨⟨(R u65 Z843 65),(R Z5321 u26 26),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5852,Z1819,Z1819⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7193 u16 16),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4416,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z5425,Z1129,Z1129⟩,⟨Z2030,Z6794,Z2030,Z2030⟩,⟨Z3211,(R (R (R Z7484 u16 16) u44 44) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4797 u26 26) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R (R Z5572 u51 51) u115 115),Z1376,Z1376⟩,⟨(R u107 Z2228 107),Z6889,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3458,(R Z7793 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z647,(R Z5193 u26 26),Z647,Z647⟩,⟨(R u65 Z1692 65),Z5730,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2487,(R Z7074 u16 16),Z2487,Z2487⟩,Z3754⟩,⟨⟨Z899,(R (R Z5341 u26 26) u96 96),Z899,Z899⟩,⟨Z1857,Z6029,Z1857,Z1857⟩,⟨Z2865,(R Z7283 u44 44),Z2865,Z2865⟩,(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z998 84),(R Z5366 u26 26),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1914,Z6720,Z1914,Z1914⟩,⟨(R (R Z2927 u116 116) u118 118),(R Z7375 u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨Z265,Z4548,Z265,Z265⟩,⟨(R u71 Z1175 71),(R (R Z5468 u51 51) u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,Z6832,Z2071,Z2071⟩,⟨Z3325,(R Z7671 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z430 65),(R Z4899 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u94 Z1475 94),(R (R (R Z5612 u51 51) u96 96) u115 115),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2294 u76 76),(R Z6934 u16 16),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3572,(R Z7837 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),Z5252,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R (R Z5779 u51 51) u115 115),Z1743,Z1743⟩,⟨(R Z2585 u54 54),(R (R Z7133 u28 28) u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3809⟩⟩,⟨⟨⟨Z35,(R (R (R Z4295 u26 26) u51 51) u115 115),Z35,Z35⟩,⟨Z1044,(R Z5391 u26 26),Z1044,Z1044⟩,⟨Z1957,(R Z6749 u16 16),Z1957,Z1957⟩,⟨(R u121 Z2961 121),(R Z7427 u16 16),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4674 u51 51) u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1270 121),(R (R Z5501 u51 51) u115 115),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6852 u44 44),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3375,(R Z7743 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z492 u76 76),(R Z4951 u26 26),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1556,Z5660,Z1556,Z1556⟩,⟨Z2404,(R Z6994 u28 28),Z2404,Z2404⟩,Z3642⟩,⟨⟨Z799,Z5301,Z799,Z799⟩,⟨Z1762,(R (R Z5830 u51 51) u115 115),Z1762,Z1762⟩,⟨Z2735,Z7166,Z2735,Z2735⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4372 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R (R (R Z5408 u26 26) u51 51) u115 115),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z6775 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7457 u16 16) u44 44),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4782 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 Z1331 94),Z5530,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6870 u44 44),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3430,(R Z7772 u44 44),Z3430,Z3430⟩⟩,⟨⟨Z620,Z5036,Z620,Z620⟩,⟨(R Z1603 u96 96),(R (R Z5698 u51 51) u115 115),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2441,Z7048,Z2441,Z2441⟩,Z3696⟩,⟨⟨(R u65 Z851 65),(R Z5326 u26 26),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5857,Z1825,Z1825⟩,⟨Z2828,(R (R Z7200 u16 16) u116 116),Z2828,Z2828⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4450 u51 51) u96 96) u115 115),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1139 7),(R Z5433 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2045,Z6810,Z2045,Z2045⟩,⟨(R (R Z3233 u61 61) u64 64),Z7534,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4811 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1388,(R (R Z5578 u51 51) u115 115),Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z6893,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3500,(R Z7801 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z5201 u26 26),Z652,Z652⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R Z7078 u16 16) u44 44),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3759⟩,⟨⟨(R u84 Z904 84),(R (R Z5346 u26 26) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1868 u116 116),(R Z6321 u16 16),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2874 u115 115),(R Z7294 u16 16),(R Z2874 u115 115),(R Z2874 u115 115)⟩,(R Z4040 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1004 84),(R Z5370 u26 26),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1922,(R Z6727 u44 44),Z1922,Z1922⟩,⟨(R u57 Z2936 57),(R Z7390 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z270,Z4582,Z270,Z270⟩,⟨(R Z1203 u20 20),Z5482,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2075,Z6838,Z2075,Z2075⟩,⟨Z3333,Z7713,Z3333,Z3333⟩⟩,⟨⟨Z453,Z4935,Z453,Z453⟩,⟨Z1487,(R Z5630 u96 96),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6939 u16 16),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3594,(R Z7846 u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5263 u51 51) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z5783,Z1750,Z1750⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7141 u44 44),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4308 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,(R Z5395 u26 26),Z1058,Z1058⟩,⟨(R (R Z1974 u110 110) u118 118),Z6757,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7438 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4696 u51 51) u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5507,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z7749 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z517 u43 43),(R Z4979 u96 96),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1566,Z5669,Z1566,Z1566⟩,⟨(R u107 Z2428 107),(R Z7005 u44 44),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3649⟩,⟨⟨(R Z808 u96 96),Z5312,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1788 u51 51),(R (R Z5838 u51 51) u115 115),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7170 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3873⟩⟩,⟨⟨⟨Z87,Z4392,Z87,Z87⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5413 u26 26),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R Z6782 u16 16),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7463 u16 16),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4787 u26 26) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,Z5545,Z1358,Z1358⟩,⟨(R u107 Z2219 107),(R Z6876 u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3443,(R Z7780 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z629,Z5045,Z629,Z629⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5702,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2451,Z7063,Z2451,Z2451⟩,Z3712⟩,⟨⟨Z859,(R Z5332 u26 26),Z859,Z859⟩,⟨Z1834,Z5862,Z1834,Z1834⟩,⟨Z2849,(R Z7248 u28 28),Z2849,Z2849⟩,(R (R Z3988 u26 26) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4468 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1146 7),(R Z5440 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R Z6814 u44 44),Z2054,Z2054⟩,⟨Z3255,(R (R Z7593 u28 28) u44 44),Z3255,Z3255⟩⟩,⟨⟨Z386,(R Z4824 u76 76),Z386,Z386⟩,⟨Z1392,Z5586,Z1392,Z1392⟩,⟨(R u107 Z2239 107),(R Z6897 u44 44),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3506,(R Z7810 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5206 u26 26),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1706,(R (R Z5745 u51 51) u115 115),Z1706,Z1706⟩,⟨Z2507,(R Z7085 u28 28),Z2507,Z2507⟩,Z3763⟩,⟨⟨Z910,(R (R Z5351 u26 26) u96 96),Z910,Z910⟩,⟨Z1879,Z6457,Z1879,Z1879⟩,⟨Z2878,(R Z7299 u16 16),Z2878,Z2878⟩,(R Z4058 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4100,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z941 u20 20) u51 51),(R Z5357 u26 26),(R (R Z941 u20 20) u51 51),(R (R Z941 u20 20) u51 51)⟩,⟨Z1897,Z6713,Z1897,Z1897⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7305 u16 16) u116 116),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4496 u51 51) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),Z5451,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z6821,Z2061,Z2061⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7641 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4857 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5594 u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u107 Z2271 107),Z6905,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3524,Z7824,Z3524,Z3524⟩⟩,⟨⟨(R u94 Z686 94),Z5220,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1724,(R (R Z5769 u51 51) u115 115),Z1724,Z1724⟩,⟨(R u121 Z2550 121),Z7113,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4272 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1017 84),(R Z5376 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z6739,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R (R Z7407 u16 16) u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,Z4636,Z294,Z294⟩,⟨Z1224,(R (R Z5489 u51 51) u115 115),Z1224,Z1224⟩,⟨Z2081,(R Z6843 u28 28),Z2081,Z2081⟩,⟨Z3352,(R (R Z7728 u44 44) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z485,(R Z4942 u26 26),Z485,Z485⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R (R Z5644 u51 51) u96 96) u115 115),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2336,(R Z6957 u116 116),Z2336,Z2336⟩,Z3614⟩,⟨⟨(R u71 Z742 71),Z5276,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z5788,Z1755,Z1755⟩,⟨Z2678,(R Z7154 u44 44),Z2678,Z2678⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4320 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R Z5401 u26 26),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z6764 u16 16),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3022 57),(R (R Z7448 u16 16) u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4706 u51 51) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1317,(R Z5514 u96 96),Z1317,Z1317⟩,⟨(R (R Z2162 u44 44) u46 46),Z6862,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3413,(R (R Z7759 u28 28) u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u107 Z538 107),Z5000,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1594,Z5687,Z1594,Z1594⟩,⟨(R u107 Z2433 107),Z7022,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3671⟩,⟨⟨(R u1 Z817 1),(R Z5317 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1802 107),(R (R Z5845 u51 51) u115 115),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7189 u16 16),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4404 u51 51) u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u94 Z1116 94),Z5419,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u71 Z2021 71),(R Z6788 u16 16),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7472 u16 16) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R (R Z4794 u26 26) u51 51) u76 76) u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5564,Z1372,Z1372⟩,⟨(R u107 Z2224 107),(R Z6886 u16 16),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3452,(R Z7789 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z641,Z5053,Z641,Z641⟩,⟨(R u1 Z1666 1),(R (R Z5712 u51 51) u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7071 u16 16),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3737⟩,⟨⟨(R u84 Z892 84),(R Z5338 u26 26),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1849,(R (R Z5868 u51 51) u115 115),Z1849,Z1849⟩,⟨Z2855,Z7273,Z2855,Z2855⟩,(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4108,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),(R Z5362 u26 26),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,Z6717,Z1903,Z1903⟩,⟨Z2914,Z7365,Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5459 u51 51) u115 115),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2068,(R Z6825 u44 44),Z2068,Z2068⟩,⟨Z3321,(R Z7656 u44 44),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4895 u51 51) u76 76) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5602 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2279,Z6920,Z2279,Z2279⟩,⟨Z3546,(R Z7830 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z700 u110 110),(R Z5245 u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1739,Z5776,Z1739,Z1739⟩,⟨Z2576,(R Z7128 u28 28),Z2576,Z2576⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4284 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5380 u26 26),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6744 u44 44),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R (R Z7419 u16 16) u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R (R Z4654 u51 51) u115 115),Z298,Z298⟩,⟨(R u57 Z1248 57),Z5498,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2115 121),Z6849,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,(R Z7740 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4947 u26 26) u51 51) u115 115),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,(R Z5650 u96 96),Z1553,Z1553⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6988 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3619⟩,⟨⟨(R u71 Z749 71),Z5296,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z5826,Z1759,Z1759⟩,⟨(R (R Z2689 u20 20) u51 51),(R Z7163 u44 44),(R (R Z2689 u20 20) u51 51),(R (R Z2689 u20 20) u51 51)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4360,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R Z5405 u26 26),Z1075,Z1075⟩,⟨(R u7 Z1992 7),Z6771,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z7454 u16 16),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4732,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 Z1325 94),Z5526,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6866,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3425,(R (R Z7765 u28 28) u44 44),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z5019,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1600 u96 96),(R (R Z5693 u51 51) u115 115),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u107 Z2438 107),(R Z7031 u44 44),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3689⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5322 u26 26) u51 51) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R (R Z5854 u51 51) u115 115),Z1821,Z1821⟩,⟨(R Z2771 u125 125),(R Z7195 u16 16),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4420,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5426 u51 51) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z6795,Z2041,Z2041⟩,⟨Z3230,(R (R Z7485 u16 16) u44 44),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4798 u26 26) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1379,Z5574,Z1379,Z1379⟩,⟨(R u107 Z2232 107),Z6890,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3489,(R Z7796 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z649,(R (R Z5195 u26 26) u96 96),Z649,Z649⟩,⟨(R u65 Z1694 65),Z5736,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,(R Z7075 u16 16),Z2489,Z2489⟩,Z3756⟩,⟨⟨(R u84 Z901 84),(R (R Z5342 u26 26) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1859,(R Z6041 u16 16),Z1859,Z1859⟩,⟨Z2866,(R Z7285 u116 116),Z2866,Z2866⟩,(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z999 84),(R Z5367 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1919,Z6724,Z1919,Z1919⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7379 u44 44),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z267,Z4568,Z267,Z267⟩,⟨Z1182,Z5470,Z1182,Z1182⟩,⟨Z2072,Z6833,Z2072,Z2072⟩,⟨Z3326,(R Z7682 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z431 65),(R Z4901 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u94 Z1476 94),(R Z5615 u96 96),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2295,(R (R Z6936 u16 16) u28 28),Z2295,Z2295⟩,⟨Z3589,(R Z7839 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5253 u51 51) u115 115),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R Z5780 u51 51) u115 115),Z1744,Z1744⟩,⟨(R Z2586 u54 54),(R (R Z7135 u28 28) u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4296 u26 26) u51 51) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1046,(R (R (R Z5392 u26 26) u51 51) u115 115),Z1046,Z1046⟩,⟨Z1963,Z6752,Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z7428 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4676 u51 51) u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),(R (R Z5502 u51 51) u115 115),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6854 u116 116),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3378,(R (R Z7744 u28 28) u44 44),Z3378,Z3378⟩⟩,⟨⟨Z499,Z4963,Z499,Z499⟩,⟨Z1557,Z5661,Z1557,Z1557⟩,⟨Z2411,(R Z6995 u28 28),Z2411,Z2411⟩,Z3644⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5304 u51 51) u115 115),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1763,(R (R Z5831 u51 51) u115 115),Z1763,Z1763⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7167 u44 44),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4374,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,(R (R (R Z5409 u26 26) u51 51) u115 115),Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6777 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z7458 u16 16),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4784 u26 26) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1338 u122 122),Z5531,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6872 u116 116),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3434,(R Z7774 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z621,Z5038,Z621,Z621⟩,⟨(R Z1604 u96 96),(R (R Z5699 u51 51) u115 115),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2443,(R Z7049 u44 44),Z2443,Z2443⟩,Z3707⟩,⟨⟨(R u65 Z853 65),(R (R Z5327 u26 26) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,Z5858,Z1828,Z1828⟩,⟨Z2834,Z7203,Z2834,Z2834⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4452 u51 51) u96 96) u115 115),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1141 7),(R Z5436 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z6811,Z2047,Z2047⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7535 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4812 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1389,(R (R Z5579 u51 51) u115 115),Z1389,Z1389⟩,⟨(R u107 Z2236 107),Z6894,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3501,Z7803,Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z5202 u26 26),Z657,Z657⟩,⟨(R u65 Z1701 65),Z5742,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7080 u16 16) u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3760⟩,⟨⟨(R u84 Z905 84),(R (R (R (R Z5347 u26 26) u51 51) u96 96) u115 115),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1869 u116 116),(R (R Z6333 u16 16) u44 44),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2875,(R Z7295 u16 16),Z2875,Z2875⟩,(R Z4042 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4254 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),(R Z5371 u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1923,(R Z6729 u116 116),Z1923,Z1923⟩,⟨(R u57 Z2937 57),(R Z7392 u44 44),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z286,Z4586,Z286,Z286⟩,⟨(R Z1205 u20 20),(R (R Z5483 u51 51) u115 115),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,(R Z6839 u28 28),Z2076,Z2076⟩,⟨Z3335,(R Z7714 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z462,(R Z4937 u26 26),Z462,Z462⟩,⟨(R Z1499 u125 125),(R Z5636 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6940 u16 16),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3595,(R (R Z7849 u44 44) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z733 71),Z5266,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,Z5784,Z1751,Z1751⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7143 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4310 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1060,(R Z5396 u26 26),Z1060,Z1060⟩,⟨(R (R Z1975 u110 110) u118 118),Z6758,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7442 u16 16) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4698 u51 51) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z5508,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6858,Z2136,Z2136⟩,⟨Z3385,(R (R Z7750 u28 28) u44 44),Z3385,Z3385⟩⟩,⟨⟨(R Z519 u43 43),(R Z4984 u96 96),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1579,Z5670,Z1579,Z1579⟩,⟨Z2429,Z7008,Z2429,Z2429⟩,Z3651⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z5313 u26 26),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R (R Z1789 u43 43) u51 51),Z5839,(R (R Z1789 u43 43) u51 51),(R (R Z1789 u43 43) u51 51)⟩,⟨Z2757,(R Z7173 u16 16),Z2757,Z2757⟩,Z3874⟩⟩,⟨⟨⟨Z88,Z4396,Z88,Z88⟩,⟨Z1103,(R Z5414 u26 26),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R (R Z6783 u16 16) u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R Z7464 u16 16) u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4788 u26 26) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,Z5548,Z1359,Z1359⟩,⟨(R u107 Z2220 107),(R (R Z6879 u44 44) u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3445,Z7781,Z3445,Z3445⟩⟩,⟨⟨Z631,Z5046,Z631,Z631⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5704,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2454,(R Z7064 u44 44),Z2454,Z2454⟩,Z3713⟩,⟨⟨Z864,(R Z5333 u26 26),Z864,Z864⟩,⟨Z1837,(R (R Z5863 u51 51) u115 115),Z1837,Z1837⟩,⟨(R Z2850 u51 51),(R Z7250 u28 28),(R Z2850 u51 51),(R Z2850 u51 51)⟩,(R Z3992 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4474,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1148 7),(R Z5441 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z6816 u116 116),Z2055,Z2055⟩,⟨Z3257,Z7600,Z3257,Z3257⟩⟩,⟨⟨Z387,(R Z4825 u76 76),Z387,Z387⟩,⟨Z1393,(R Z5590 u96 96),Z1393,Z1393⟩,⟨(R u107 Z2240 107),Z6898,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3517,(R (R Z7813 u44 44) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5207 u26 26),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1712,(R (R Z5746 u51 51) u115 115),Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z7090,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3764⟩,⟨⟨Z915,(R Z5352 u26 26),Z915,Z915⟩,⟨Z1885,(R Z6485 u116 116),Z1885,Z1885⟩,⟨Z2884,(R Z7300 u16 16),Z2884,Z2884⟩,(R Z4060 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4102 u51 51) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z942 u20 20) u51 51),(R (R (R Z5358 u26 26) u51 51) u115 115),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,⟨Z1899,Z6714,Z1899,Z1899⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7349 u44 44),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4506,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z5452,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2062,Z6822,Z2062,Z2062⟩,⟨(R Z3263 u125 125),(R (R Z7648 u28 28) u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4867 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5595 u96 96),Z1447,Z1447⟩,⟨(R u107 Z2273 107),Z6906,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3525,(R Z7825 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u94 Z690 94),Z5223,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1726,Z5772,Z1726,Z1726⟩,⟨(R u121 Z2551 121),(R Z7118 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4274 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5377 u26 26) u51 51) u115 115),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1937,Z6741,Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z7415 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,Z4640,Z295,Z295⟩,⟨(R u84 Z1227 84),(R (R Z5494 u51 51) u115 115),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2082,(R (R Z6844 u28 28) u44 44),Z2082,Z2082⟩,⟨Z3353,(R Z7733 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z486,(R Z4944 u26 26),Z486,Z486⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R (R Z5645 u51 51) u96 96) u115 115),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6973,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3615⟩,⟨⟨(R u71 Z745 71),(R (R Z5287 u51 51) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R (R Z5818 u51 51) u115 115),Z1756,Z1756⟩,⟨Z2680,Z7155,Z2680,Z2680⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,(R Z5402 u26 26),Z1072,Z1072⟩,⟨(R u7 Z1986 7),Z6767,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3031 57),(R (R (R Z7449 u16 16) u28 28) u44 44),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4708 u51 51) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1319 94),(R Z5515 u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2164,Z6863,Z2164,Z2164⟩,⟨Z3415,(R (R Z7761 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z540 u76 76),Z5005,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1595,(R (R Z5688 u51 51) u115 115),Z1595,Z1595⟩,⟨(R u107 Z2434 107),Z7026,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3672⟩,⟨⟨(R u1 Z823 1),(R Z5319 u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1814 u115 115),(R (R Z5846 u51 51) u115 115),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7191 u16 16),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4408,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u94 Z1119 94),Z5421,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u71 Z2022 71),(R (R Z6789 u16 16) u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7475 u16 16) u44 44),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4795 u26 26) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,Z5566,Z1373,Z1373⟩,⟨(R u107 Z2225 107),Z6887,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3454,Z7790,Z3454,Z3454⟩⟩,⟨⟨Z644,Z5054,Z644,Z644⟩,⟨(R u1 Z1672 1),Z5714,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R Z7072 u16 16) u28 28),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3738⟩,⟨⟨(R u84 Z894 84),(R Z5339 u26 26),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1853,Z5871,Z1853,Z1853⟩,⟨Z2859,(R Z7274 u44 44),Z2859,Z2859⟩,(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4112,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u115 115),(R Z5363 u26 26),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1905,Z6718,Z1905,Z1905⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z7366 u44 44),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4534 u51 51) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),Z5462,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2069,(R Z6827 u116 116),Z2069,Z2069⟩,⟨Z3322,Z7659,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4896 u51 51) u76 76) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5606 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2280,(R Z6928 u44 44),Z2280,Z2280⟩,⟨Z3547,(R Z7833 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z705,Z5250,Z705,Z705⟩,⟨Z1740,Z5777,Z1740,Z1740⟩,⟨(R Z2581 u54 54),(R Z7130 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4288 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5381 u26 26),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1951,Z6745,Z1951,Z1951⟩,⟨(R u121 Z2956 121),(R Z7423 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4656 u51 51) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1265 121),(R (R Z5499 u51 51) u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2117 121),Z6850,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z7741 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z490 u76 76),(R Z4949 u26 26),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1554,(R Z5652 u96 96),Z1554,Z1554⟩,⟨(R Z2347 u125 125),(R Z6990 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨(R u71 Z751 71),(R (R Z5298 u51 51) u115 115),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R (R Z5828 u51 51) u115 115),Z1760,Z1760⟩,⟨(R (R Z2691 u20 20) u51 51),Z7164,(R (R Z2691 u20 20) u51 51),(R (R Z2691 u20 20) u51 51)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4364,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,(R Z5406 u26 26),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6772,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7455 u16 16),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4735 u26 26) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1326 94),(R (R Z5527 u51 51) u115 115),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6867 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3427,Z7769,Z3427,Z3427⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨(R Z1601 u96 96),Z5695,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u107 Z2439 107),(R (R Z7032 u44 44) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3691⟩,⟨⟨(R u65 Z847 65),(R Z5324 u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R (R Z5855 u51 51) u115 115),Z1822,Z1822⟩,⟨Z2825,(R Z7197 u16 16),Z2825,Z2825⟩,Z3885⟩⟩,⟨⟨⟨Z141,(R Z4422 u96 96),Z141,Z141⟩,⟨(R u7 Z1135 7),Z5429,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z6806,Z2042,Z2042⟩,⟨Z3231,(R Z7510 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z365 71),(R Z4799 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,Z5575,Z1384,Z1384⟩,⟨(R u107 Z2233 107),(R Z6891 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3491,Z7798,Z3491,Z3491⟩⟩,⟨⟨Z650,(R Z5196 u26 26),Z650,Z650⟩,⟨(R u65 Z1695 65),(R (R Z5738 u51 51) u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,(R Z7076 u16 16),Z2498,Z2498⟩,Z3757⟩,⟨⟨(R u84 Z902 84),(R (R Z5344 u26 26) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1862,(R Z6109 u16 16),Z1862,Z1862⟩,⟨(R Z2872 u115 115),(R (R Z7288 u44 44) u116 116),(R Z2872 u115 115),(R Z2872 u115 115)⟩,(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4236 u51 51) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5368 u26 26) u51 51) u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1920,Z6725,Z1920,Z1920⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7384 u44 44),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4570 u51 51) u115 115),Z268,Z268⟩,⟨Z1184,Z5471,Z1184,Z1184⟩,⟨Z2073,Z6834,Z2073,Z2073⟩,⟨Z3328,(R Z7684 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z436,(R Z4921 u26 26),Z436,Z436⟩,⟨(R u94 Z1481 94),(R Z5616 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2310,(R Z6937 u16 16),Z2310,Z2310⟩,⟨Z3591,(R (R Z7844 u44 44) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),Z5256,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5781 u51 51) u115 115),Z1746,Z1746⟩,⟨Z2596,Z7138,Z2596,Z2596⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4300 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R Z5393 u26 26),Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),Z6753,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u121 Z2963 121),(R (R Z7430 u16 16) u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4684,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1274 121),Z5504,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6855,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3380,(R (R Z7746 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨Z514,Z4965,Z514,Z514⟩,⟨Z1560,Z5666,Z1560,Z1560⟩,⟨(R Z2426 u43 43),(R Z6996 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3645⟩,⟨⟨(R Z806 u76 76),(R (R Z5305 u51 51) u115 115),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1764,Z5835,Z1764,Z1764⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7168 u44 44) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,(R (R (R Z5410 u26 26) u51 51) u115 115),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z6780 u16 16),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z7459 u16 16) u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4785 u26 26) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1341,Z5536,Z1341,Z1341⟩,⟨(R u107 Z2216 107),(R Z6874 u44 44),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3437,Z7775,Z3437,Z3437⟩⟩,⟨⟨Z625,Z5039,Z625,Z625⟩,⟨Z1605,(R (R Z5700 u51 51) u115 115),Z1605,Z1605⟩,⟨(R u107 Z2444 107),(R Z7051 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3708⟩,⟨⟨(R u65 Z854 65),(R Z5328 u26 26),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,Z5860,Z1830,Z1830⟩,⟨(R Z2847 u51 51),Z7204,(R Z2847 u51 51),(R Z2847 u51 51)⟩,(R Z3982 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4460 u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u7 Z1143 7),(R Z5437 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z6812,Z2052,Z2052⟩,⟨(R (R Z3235 u61 61) u64 64),Z7547,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4813 u76 76) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1390,(R (R Z5580 u51 51) u115 115),Z1390,Z1390⟩,⟨(R u107 Z2237 107),Z6895,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3503,(R Z7806 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z5203 u26 26) u51 51) u115 115),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R (R Z5743 u51 51) u115 115),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z7083,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3761⟩,⟨⟨(R u84 Z906 84),(R (R Z5349 u26 26) u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1870 u116 116),(R (R Z6341 u16 16) u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2876 u115 115),(R (R Z7297 u16 16) u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩,(R Z4048 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4260 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),(R Z5372 u26 26),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1924,Z6732,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7394 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z288,Z4628,Z288,Z288⟩,⟨(R Z1207 u20 20),Z5485,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2077,(R Z6840 u28 28),Z2077,Z2077⟩,⟨Z3337,(R Z7716 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z465 u26 26),(R Z4938 u26 26),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R (R Z5638 u51 51) u96 96) u115 115),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6941 u16 16),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3596,(R Z7850 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z736 71),Z5271,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z5785,Z1752,Z1752⟩,⟨(R (R Z2611 u118 118) u122 122),Z7147,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4311 u26 26),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1062,(R Z5397 u26 26),Z1062,Z1062⟩,⟨(R (R Z1976 u110 110) u118 118),Z6759,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7443 u16 16),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4700 u51 51) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R Z5509 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6859 u44 44),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3386,(R (R Z7752 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z531,(R Z4989 u96 96),Z531,Z531⟩,⟨Z1590,(R (R Z5682 u51 51) u115 115),Z1590,Z1590⟩,⟨Z2430,Z7017,Z2430,Z2430⟩,Z3663⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5314 u26 26) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1790 u43 43) u51 51),Z5841,(R (R Z1790 u43 43) u51 51),(R (R Z1790 u43 43) u51 51)⟩,⟨Z2758,Z7179,Z2758,Z2758⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4400,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u94 Z1107 94),(R Z5415 u26 26),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2016 71),(R Z6784 u16 16),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3107,(R (R Z7466 u16 16) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4791 u26 26) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),Z5549,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2221 107),(R Z6881 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3446,(R Z7783 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z632,(R (R Z5048 u51 51) u115 115),Z632,Z632⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5705,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7066 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3715⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5334 u26 26),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1845,(R (R Z5864 u51 51) u115 115),Z1845,Z1845⟩,⟨(R Z2851 u51 51),(R (R Z7253 u28 28) u44 44),(R Z2851 u51 51),(R Z2851 u51 51)⟩,(R Z3996 u76 76)⟩⟩,⟨⟨⟨Z194,Z4482,Z194,Z194⟩,⟨(R u7 Z1149 7),Z5447,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2057,Z6817,Z2057,Z2057⟩,⟨(R (R Z3258 u125 125) u128 128),Z7613,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4836 u76 76) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1422 84),(R Z5591 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2241 107),(R Z6899 u116 116),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3519,(R Z7815 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z679,Z5210,Z679,Z679⟩,⟨Z1713,Z5748,Z1713,Z1713⟩,⟨(R u121 Z2538 121),Z7102,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3775⟩,⟨⟨Z917,(R Z5353 u26 26),Z917,Z917⟩,⟨Z1893,Z6489,Z1893,Z1893⟩,⟨Z2885,(R Z7301 u16 16),Z2885,Z2885⟩,Z4068⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29104 ok29104)
