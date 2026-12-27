import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s43407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 882806691967041556) (lf 57349)) (node (lf 12013838499) (lf 100062672109592) (lf 12013838499) (lf 12013838499)) (node (lf 4765294659) (lf 1117012562409111610) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 134702926397502) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1122437) (lf 774704906874748956) (lf 936838893184614436) (lf 1122437)) (node (lf 828759099600830600) (lf 864776898818342940) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8043708269824413548682) (lf 8486529211176512684116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859763) (lf 1130531061228175402) (lf 1859763) (lf 1859763))) (node (node (lf 14026940553) (lf 1035927978913873974) (lf 999903583229689918) (lf 14026940553)) (node (lf 1369121227842879504) (lf 1116987273641803820) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 16644030584) (lf 14698602707) (lf 14698602707)) (node (lf 3449251) (lf 1130534361910591562) (lf 3449251) (lf 3449251))) (node (node (lf 153933305790472) (lf 14362402902) (lf 153933305790472) (lf 153933305790472)) (node (lf 16711622837) (lf 105565330604086) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1130494775867523092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506485) (lf 7674521151578461880332) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1335429) (lf 3252619) (lf 87970997125142) (lf 1335429)) (node (lf 15369281699) (lf 116555346771992) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565910645915652) (lf 8412634137495366893632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908967) (lf 1103475378200330276) (lf 1908967) (lf 1908967))) (node (node (lf 81000834017453136398098442) (lf 10470121500) (lf 1044939577892864062) (lf 81000834017453136398098442)) (node (lf 783720904639398026) (lf 10469851164) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 114912724033677) (lf 9150593984532266614870) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986798647) (lf 1103509463866605616) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 119856096297018) (lf 8781695118660283990078) (lf 12013723795)) (node (lf 3959840787) (lf 98963160514612) (lf 3959840787) (lf 3959840787)) (node (lf 52232641470535) (lf 1130500272620437512) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383))) (node (node (lf 119857237680266) (lf 15033491552) (lf 119857237680266) (lf 119857237680266)) (node (lf 1564735) (lf 117659958689846) (lf 1564735) (lf 1564735)) (node (lf 122610177982670) (lf 1103509461987557396) (lf 122610177982670) (lf 122610177982670)) (node (lf 3375425) (lf 8191102043237306908684) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630585349) (lf 9059893259) (lf 882806692101259286) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 125351439925272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 8486529200181396406336) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 1130534359360454692) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 11543830572) (lf 882806693175001126) (lf 385041)) (node (lf 97318390243469) (lf 864785690750566444) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 125358956118106) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812360888) (lf 138004280049768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83417800140907063963435012) (lf 105560230330379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 8265105214304626065460) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1843415) (lf 1103463281961631756) (lf 1843415) (lf 1843415)) (node (lf 3522841) (lf 6494019600652427411464) (lf 3522841) (lf 3522841))) (node (node (lf 103914654638221) (lf 136348770959466) (lf 103914654638221) (lf 103914654638221)) (node (lf 105565935550638) (lf 1035927978309894198) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345375905) (lf 137998776188950) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162443) (lf 6051207677487115059220) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221798021) (lf 3892510731) (lf 6272631660065350516762) (lf 13221798021)) (node (lf 12416589991) (lf 8043591149838238384156) (lf 12416589991) (lf 12416589991)) (node (lf 15638077577) (lf 119860458373196) (lf 15638077577) (lf 15638077577)) (node (lf 974899) (lf 1130525563401519142) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1035926879402246196) (lf 792726997603581994) (lf 1695879)) (node (lf 7449468967) (lf 8412670155297269645356) (lf 7449468967) (lf 7449468967)) (node (lf 15101206735) (lf 15033417824) (lf 15101206735) (lf 15101206735)) (node (lf 17249018081) (lf 1103509465208782916) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238247673875) (lf 1026937272333533268) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322663) (lf 12080627764) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956933029675162) (lf 1130511268005314572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260711) (lf 6124985642184786214924) (lf 3260711) (lf 3260711))) (node (node (lf 123705863938193) (lf 10469212184) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744817) (lf 13690830906) (lf 141300197744817) (lf 141300197744817)) (node (lf 55531981545509) (lf 1130511268944838682) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 936836693356052500) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 548869) (lf 3228009) (lf 999900282278887444) (lf 548869)) (node (lf 15235080355) (lf 475160) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 125351439925306) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 16442982470) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 221195) (lf 819740903148535836) (lf 882796797167697958) (lf 221195)) (node (lf 1044936280432230536) (lf 954848890023739420) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 981897982089117834) (lf 126458065109076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007269) (lf 1103486374122078256) (lf 2007269) (lf 2007269))) (node (node (lf 7674638256168252833928) (lf 100064887128118) (lf 1071964475802632260) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 1116987274044571692) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1130484879457419272) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178761) (lf 1130534362313244752) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 117656804900950) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638576050203) (lf 8486421108292781178934) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 1130500273425743892) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424567) (lf 6272586616372495335436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3449251) (lf 6272631657866327261206) (lf 1335431)) (node (lf 12148121765) (lf 1008923970718318616) (lf 12148121765) (lf 12148121765)) (node (lf 15369543875) (lf 954868681233039424) (lf 15369543875) (lf 15369543875)) (node (lf 2040041) (lf 134702523777060) (lf 2040041) (lf 2040041))) (node (node (lf 95118293049477) (lf 810742499986800684) (lf 936859783905542218) (lf 95118293049477)) (node (lf 1417261) (lf 7822230229749414133804) (lf 1417261) (lf 1417261)) (node (lf 990906280989769868) (lf 126458199326806) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130743) (lf 134702926594110) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 9060565050) (lf 1071978764487606342) (lf 7748434236364146507923)) (node (lf 12282388643) (lf 8412580087702768582708) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672326) (lf 1130507969201946632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293455) (lf 8559964864919107715080) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 15301927012) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 981884781439172662) (lf 35738356211743) (lf 35738356211743)) (node (lf 193520556818512) (lf 134700913049622) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522881) (lf 765688907164893196) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 9060171787) (lf 1044936278686892054) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 126450951569432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736546106338197510) (lf 1035933474525855808) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324271) (lf 1130500274633703462) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 253959) (lf 819754097288069172) (lf 999900283486847014) (lf 253959)) (node (lf 846773498580123788) (lf 11543199788) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040730831) (lf 1035947769519194202) (lf 16040730831) (lf 16040730831)) (node (lf 2056381) (lf 138001460543550) (lf 2056381) (lf 2056381))) (node (node (lf 117110136283283) (lf 1116998269764829248) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578662) (lf 8265123228703135580212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2040021) (lf 1130488178260787212) (lf 2040021) (lf 2040021)) (node (lf 3277083) (lf 101164197134344) (lf 3277083) (lf 3277083))) (node (node (lf 8117288054694580748428) (lf 16643981319) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819284142) (lf 136351656640566) (lf 12819284142) (lf 12819284142)) (node (lf 7181475939) (lf 1103509462121775126) (lf 7181475939) (lf 7181475939)) (node (lf 3293515) (lf 7010438369321756573716) (lf 3293515) (lf 3293515)))) (node (node (node (lf 188423) (lf 116557561364504) (lf 828753601236353050) (lf 188423)) (node (lf 15637880999) (lf 9150395794262824747036) (lf 15637880999) (lf 15637880999)) (node (lf 50032947060803) (lf 125358016593996) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056437) (lf 1130534359494672422) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 1116991672695062580) (lf 999900283755282474) (lf 1140957193)) (node (lf 12819243183) (lf 117659287601196) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 15301689444) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3162371) (lf 134704133701702) (lf 3162371) (lf 3162371))) (node (node (lf 47832447000599) (lf 14227767307) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 963870381587251254) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305051) (lf 1130517865075179532) (lf 15101305051) (lf 15101305051)) (node (lf 3195179) (lf 7010429357724455305228) (lf 3195179) (lf 3195179))) (node (node (lf 123156108116112) (lf 963864884028997656) (lf 123156108116112) (lf 123156108116112)) (node (lf 106115557105825) (lf 14227767354) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867797004484) (lf 1130525562596212762) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3391835) (lf 828752501322055700) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 999880487445512212) (lf 548875)) (node (lf 1351717) (lf 12885426200) (lf 1351717) (lf 1351717)) (node (lf 1017928978064244931) (lf 15435874362) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1908841) (lf 138002669240400) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 954848891969896476) (lf 1044926383753330726) (lf 1269899)) (node (lf 58827026571307) (lf 8412679153700431380508) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921869) (lf 14228111444) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 134701986136112) (lf 8523817079) (lf 8523817079))) (node (node (lf 3422724115) (lf 1116992772475125814) (lf 999910180299456586) (lf 3422724115)) (node (lf 106114751766673) (lf 7896026217641687826484) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531270608053633044) (lf 134700912934920) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293449) (lf 1103512766159634536) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 14630838362) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414162721943142426) (lf 7896161326730020814902) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424664121374) (lf 1130507970007253012) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440955) (lf 747685508469276684) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3219847) (lf 747680006213517334) (lf 1335443)) (node (lf 15369412773) (lf 1008926169741606936) (lf 15369412773) (lf 15369412773)) (node (lf 14295867589) (lf 963875880487796800) (lf 14295867589) (lf 14295867589)) (node (lf 61030076604459) (lf 134701180829732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 6346382602072256233604) (lf 94561892663303) (lf 8560081973902582349860) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 819749694074175532) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 117656200757334) (lf 5436465227) (lf 5436465227)) (node (lf 1117028512710705334) (lf 16845832262) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 46730922074131) (lf 475147) (lf 46730922074131) (lf 46730922074131)) (node (lf 169328347856932) (lf 918833287144243252) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134423) (lf 1103492968507588616) (lf 14430134423) (lf 14430134423)) (node (lf 3211543) (lf 882793497022201864) (lf 3211543) (lf 3211543))) (node (node (lf 156132597465100) (lf 15436144742) (lf 156132597465100) (lf 156132597465100)) (node (lf 69823216705591) (lf 1008906379203444790) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321377) (lf 1130496975025029142) (lf 15101321377) (lf 15101321377)) (node (lf 3227973) (lf 7010555458514021908492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 85771235328024) (lf 8191291199919214952470) (lf 10000343173)) (node (lf 12282355879) (lf 8456585240) (lf 12282355879) (lf 12282355879)) (node (lf 1712325) (lf 105561572851776) (lf 1712325) (lf 1712325)) (node (lf 13503584176538181550126) (lf 1130507971215212582) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81605370723245044590002182) (lf 918833289358835764) (lf 936839987327451174) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 864785693569187884) (lf 3288719403) (lf 3288719403)) (node (lf 1071978771065200842) (lf 14630764634) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007261) (lf 1103509464806129726) (lf 2007261) (lf 2007261))) (node (node (lf 117110136283269) (lf 13691314252) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 123157382692916) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232909840411) (lf 1130494775330652172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 1071957875511640072) (lf 3440925) (lf 3440925))) (node (node (lf 8117414157133615890572) (lf 1032203) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926223028272) (lf 981890277923356730) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789635) (lf 1130493676758532122) (lf 15369789635) (lf 15369789635)) (node (lf 3244369) (lf 6493947549655459119124) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1237127) (lf 119856096296984) (lf 7010528444612839030810) (lf 1237127)) (node (lf 15637815461) (lf 100066027552796) (lf 15637815461) (lf 15637815461)) (node (lf 99739700883462732043010058) (lf 13691076684) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 138001058709546) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 100064618299446) (lf 8781695107665167712298) (lf 5435957257)) (node (lf 16040452267) (lf 9150566939844758159404) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 15301853284) (lf 5704933443) (lf 5704933443)) (node (lf 3227907) (lf 134705744511046) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 981902375571374166) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115288719541) (lf 100062672142390) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 7674512144379207122956) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 819754091852234776) (lf 1335331) (lf 1335331)) (node (lf 141300197630113) (lf 14362001466) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867796758692) (lf 137999716450340) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3211615) (lf 747678906701889556) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 747685509140365334) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 13690830872) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 8456585274) (lf 46734412128261) (lf 46734412128261)) (node (lf 136904835916005) (lf 134706147623022) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 42334217805837) (lf 1035913685262712860) (lf 12349341766) (lf 42334217805837)) (node (lf 90068884478223274941366282) (lf 8412724189696705167388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448781) (lf 9150566962934502342742) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 1103496269726875696) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 116557561364538) (lf 1044957171689521246) (lf 10403094675)) (node (lf 3691421747) (lf 819754095341912116) (lf 3691421747) (lf 3691421747)) (node (lf 14832803989) (lf 1103473177297993736) (lf 14832803989) (lf 14832803989)) (node (lf 3244301) (lf 720657313366704136) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897410068490) (lf 1117012563684425818) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559197) (lf 954863185017077814) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708973774) (lf 1130514567077117972) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244351) (lf 8560027917512914272268) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 3408255) (lf 6494019608349008805910) (lf 1089541)) (node (lf 125906229436549) (lf 1026943867054456856) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295801989) (lf 981890280339488832) (lf 14295801989) (lf 14295801989)) (node (lf 876589) (lf 1130517866685792292) (lf 876589) (lf 876589))) (node (node (lf 7527046286980775231620) (lf 963864887317676076) (lf 6494019617145101828134) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 8486322023603420708908) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8412724223781565628506) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 138002669437008) (lf 25233924214) (lf 25233924214))) (node (node (lf 46730922074117) (lf 9060728890) (lf 46730922074117) (lf 46730922074117)) (node (lf 101716973625493) (lf 954862084163272756) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1130525561388253192) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326231) (lf 1044923083607834632) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 126452293746699) (lf 103914386186381) (lf 103914386186381)) (node (lf 96111964126363120197550110) (lf 1026920779055136822) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709890896033) (lf 138001058545686) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227975) (lf 999900281742016524) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074117765) (lf 98965375057944) (lf 738678310154043418) (lf 11074117765)) (node (lf 11879637157) (lf 7822194192156302082076) (lf 11879637157) (lf 11879637157)) (node (lf 1613961) (lf 116561923440716) (lf 1613961) (lf 1613961)) (node (lf 16040706222) (lf 1103492970520854566) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695889) (lf 963869285364187188) (lf 8560289140584953397286) (lf 1695889)) (node (lf 3154468903) (lf 8412634126500250615852) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292496) (lf 1035951066711900256) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 69826438225983) (lf 134703328313412) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087049461892) (lf 112159246762060) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 126455917625396) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610379350219) (lf 134702523580428) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227941) (lf 5534689831825006821388) (lf 3227941) (lf 3227941))) (node (node (lf 4228112407) (lf 819740897712504856) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 1116998268757737530) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 1130500273828397082) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391829) (lf 101165808386068) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9739988966106397196292) (lf 1105944) (lf 747687708834709540) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 981870486714007580) (lf 12416589961) (lf 12416589961)) (node (lf 113813212455107) (lf 8043744303011894837332) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 1130514568553513002) (lf 2056419) (lf 2056419))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 1044936280431722544) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 9150611975841031946284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430150867) (lf 1117019159881777254) (lf 14430150867) (lf 14430150867)) (node (lf 3318163) (lf 1130517869235929162) (lf 3318163) (lf 3318163))) (node (node (lf 963870385950048390) (lf 1026938371845161046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136902151184567) (lf 7822284278442500816950) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803997) (lf 134700913033236) (lf 14832803997) (lf 14832803997)) (node (lf 3326257) (lf 6051207673089068548108) (lf 3326257) (lf 3326257))) (node (node (lf 3422871587) (lf 12080021528) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595480224) (lf 1026940568519524410) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 57731273252903) (lf 134701986873392) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 7010528441314304147476) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 101165002440724) (lf 90117)) (node (lf 15235063971) (lf 12214255640) (lf 15235063971) (lf 15235063971)) (node (lf 5033730115) (lf 119855223881786) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 138001461280830) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187977) (lf 774704907143184412) (lf 1044925284241702948) (lf 1187977)) (node (lf 1044936280432230564) (lf 112160655638556) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 927853687049044106) (lf 1026937270387376212) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1728691) (lf 1130534359763107882) (lf 1728691) (lf 1728691))) (node (node (lf 11879587985) (lf 100062672109575) (lf 1044939579503476798) (lf 11879587985)) (node (lf 1369129474381430800) (lf 94566456573996) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134419) (lf 1103458883646619656) (lf 14430134419) (lf 14430134419)) (node (lf 3514795) (lf 1130525566220091472) (lf 3514795) (lf 3514795))) (node (node (lf 153933305774088) (lf 14362001419) (lf 153933305774088) (lf 153933305774088)) (node (lf 16711688377) (lf 9150449851752004452406) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 1103475377126588436) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522869) (lf 8559964867118130970636) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1597573) (lf 3375481) (lf 999887088273571862) (lf 1597573)) (node (lf 99517413499043) (lf 14227767320) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940565911115702276) (lf 112163071557696) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16712016101) (lf 1130496975964553252) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017453136196747268) (lf 1116978478555529244) (lf 936856485370658884) (lf 81000834017453136196747268)) (node (lf 95669055742090) (lf 136349911810076) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793800333) (lf 8486529212276024311894) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 1130531061630828592) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 123154362794042) (lf 999913472794427462) (lf 14161207443)) (node (lf 12282405043) (lf 12080070708) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 134702523547656) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 828744803935240200) (lf 3211535) (lf 3211535))) (node (node (lf 981870491076804746) (lf 15033171979) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244535) (lf 9150548930943806783542) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 1130531059751780372) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 6494019602851450667020) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409392645) (lf 85770966892555) (lf 101165136658454) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 15301640216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1026926275271098432) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 1103475378334548006) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647185) (lf 11543863340) (lf 101166210400294) (lf 647185)) (node (lf 103915460010125) (lf 918828887084318764) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 1026940570264436826) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 134706147819630) (lf 2056411) (lf 2056411))) (node (node (lf 83418980732527781374738436) (lf 105562445267008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 8412679166894570913844) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 1130484879725854732) (lf 16711950551) (lf 16711950551)) (node (lf 3162395) (lf 828755799051681800) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682637) (lf 9060728938) (lf 121506840682637) (lf 121506840682637)) (node (lf 12886466742) (lf 12214681654) (lf 12886466742) (lf 12886466742)) (node (lf 9445746397716005126304) (lf 1130514567211335702) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195211) (lf 6124994653782087483412) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7231862348606289805445) (lf 9328607256) (lf 6493992588950267789338) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 8412526031313100505116) (lf 11879637129) (lf 11879637129)) (node (lf 1908873) (lf 981896877409255500) (lf 1908873) (lf 1908873)) (node (lf 679987) (lf 1103509463195516966) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 98965375500340) (lf 7453277332776530870314) (lf 1695919)) (node (lf 7449600047) (lf 954857686116761644) (lf 7449600047) (lf 7449600047)) (node (lf 15101206733) (lf 1117015861346893920) (lf 15101206733) (lf 15101206733)) (node (lf 17249018049) (lf 1130531062973005892) (lf 17249018049) (lf 17249018049))) (node (node (lf 47830433718291) (lf 1035944471588290644) (lf 47830433718291) (lf 47830433718291)) (node (lf 135801968320663) (lf 1116991672091082804) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029609626) (lf 134699570216972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309863) (lf 6272559594774731063308) (lf 3309863) (lf 3309863))) (node (node (lf 123708011454621) (lf 1116978477548142616) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 112158642372666) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258181) (lf 137999044624410) (lf 7047258181) (lf 7047258181)) (node (lf 3424599) (lf 999887088139354132) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548871) (lf 3309929) (lf 1044936278552674324) (lf 548871)) (node (lf 12013887651) (lf 136347495383064) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 15301640250) (lf 15235326147) (lf 15235326147)) (node (lf 1108013067185963174) (lf 16845635654) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 352267) (lf 819740903416971292) (lf 91270203097126) (lf 352267)) (node (lf 1044936280432214152) (lf 116558702215196) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1679437) (lf 14227947604) (lf 1679437) (lf 1679437)) (node (lf 2007253) (lf 1130507971886301232) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 12214919222) (lf 122058139484230) (lf 1204243)) (node (lf 12953460911) (lf 819754092120686644) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 1103464381204840456) (lf 1744981) (lf 1744981)) (node (lf 3211529) (lf 1103509466953613406) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1008926169741606923) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 918834386655871030) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451359) (lf 134702523645972) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522871) (lf 6493947545257412608012) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597575) (lf 3506553) (lf 6493992586751244533782) (lf 1597575)) (node (lf 11611185285) (lf 1026938369496236056) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 116561118134336) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960523) (lf 138001058660388) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479093893) (lf 810742500255236140) (lf 828753601907441700) (lf 112710479093893)) (node (lf 26941055131685) (lf 810742498040643628) (lf 26941055131685) (lf 26941055131685)) (node (lf 990904631520952460) (lf 9150621006130030886998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577781975) (lf 138001461477438) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 7114014731) (lf 8781695136252470034526) (lf 1220629)) (node (lf 12282388627) (lf 864790091615698996) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 1103489669972656136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326223) (lf 747685508200841224) (lf 3326223) (lf 3326223))) (node (node (lf 156132597514260) (lf 15301959780) (lf 156132597514260) (lf 156132597514260)) (node (lf 69823350956087) (lf 119858981978166) (lf 69823350956087) (lf 69823350956087)) (node (lf 23623114832) (lf 137999447932950) (lf 23623114832) (lf 23623114832)) (node (lf 3547567) (lf 7453250294686092181516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 116557292929035) (lf 7674728322658879438870) (lf 4630683653)) (node (lf 11745419427) (lf 15435874328) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504384708614) (lf 126456722931776) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 69826438291535) (lf 134702523793446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385055) (lf 819754097556504628) (lf 1044936279760633894) (lf 385055)) (node (lf 846771849111306380) (lf 1116987273641410604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972619) (lf 14630600794) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 1130514569895690302) (lf 2105589) (lf 2105589))) (node (node (lf 99516339626117) (lf 105562176995392) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512784544503578646) (lf 119858847760436) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040033) (lf 137999447851020) (lf 2040033) (lf 2040033)) (node (lf 3293467) (lf 936849886690279432) (lf 3293467) (lf 3293467))) (node (node (lf 8117414157133615939732) (lf 16644104312) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1581121) (lf 12214845494) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130531059885998102) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 675621312663830548) (lf 3342667) (lf 3342667)))) (node (node (node (lf 319495) (lf 117656804573208) (lf 747682205236772890) (lf 319495)) (node (lf 15637733513) (lf 819740897981153308) (lf 15637733513) (lf 15637733513)) (node (lf 58829979623499) (lf 9150611993433217990732) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 1103478677137915946) (lf 2007267) (lf 2007267))) (node (node (lf 3288473613) (lf 1116991672963498036) (lf 1044936280029069354) (lf 3288473613)) (node (lf 16040468655) (lf 8412697176895033917484) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 1117018059967381604) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 138002668585030) (lf 3187075) (lf 3187075))) (node (node (lf 84022336846697872777953286) (lf 1117009264881107028) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 981884780365168694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832853205) (lf 1130525561656688652) (lf 14832853205) (lf 14832853205)) (node (lf 3244331) (lf 7231790286609372577804) (lf 3244331) (lf 3244331))) (node (node (lf 123158188531868) (lf 94565113888792) (lf 123158188531868) (lf 123158188531868)) (node (lf 106115288670369) (lf 116556688949306) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099005867797004452) (lf 1130531060154433562) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440987) (lf 6272640663966070390804) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286739) (lf 3244399) (lf 6272586621870053474326) (lf 286739)) (node (lf 55528894341157) (lf 105561572507672) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 126452293746746) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 138003608764510) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 954848892238331932) (lf 101166479573034) (lf 1400971)) (node (lf 58827831877675) (lf 117658213859356) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 8412697199984778100822) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 138000521019440) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 100064618856502) (lf 1071967774337515594) (lf 1812127763)) (node (lf 12953460881) (lf 8043600170231632674868) (lf 12953460881) (lf 12953460881)) (node (lf 186922681532436) (lf 137999447818248) (lf 186922681532436) (lf 186922681532436)) (node (lf 3326217) (lf 1130534363923857512) (lf 3326217) (lf 3326217))) (node (node (lf 85231410240267290920763402) (lf 14630469643) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584834533905444192282) (lf 8043735279319965663286) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105785658223678075989245982) (lf 1103489670777962516) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506491) (lf 765699906978791436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3416479) (lf 7674593214670058078230) (lf 1597587)) (node (lf 15369281669) (lf 14630469656) (lf 15369281669) (lf 15369281669)) (node (lf 15369609413) (lf 117660629778496) (lf 15369609413) (lf 15369609413)) (node (lf 13355938164155175485482) (lf 137999715713060) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7526974222789667537028) (lf 918828891312324652) (lf 855785095276511268) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 7084369473998944649260) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 136353804124246) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 134703731900490) (lf 2039929) (lf 2039929))) (node (node (lf 29139004497941) (lf 1138746) (lf 29139004497941) (lf 29139004497941)) (node (lf 169328347856916) (lf 112162266251316) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716439) (lf 1130514566271811592) (lf 16577716439) (lf 16577716439)) (node (lf 3227927) (lf 87970057601032) (lf 3227927) (lf 3227927))) (node (node (lf 88521223397525) (lf 15435874315) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823216705583) (lf 123157516910646) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025113761) (lf 1103478675795738646) (lf 123710025113761) (lf 123710025113761)) (node (lf 3342661) (lf 8560081960708442816524) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11074084997) (lf 94567060045848) (lf 8560226081394077073430) (lf 11074084997)) (node (lf 15503581351) (lf 16643981336) (lf 15503581351) (lf 15503581351)) (node (lf 15638077637) (lf 12885934144) (lf 15638077637) (lf 15638077637)) (node (lf 16040902862) (lf 1103489671985922086) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187979) (lf 954862086109429812) (lf 999890383050162214) (lf 1187979)) (node (lf 3288719399) (lf 105564659515436) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1117012562812010586) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 1130531062570352702) (lf 2007229) (lf 2007229))) (node (node (lf 810733704834072708) (lf 13691347020) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 1008905281033994292) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224275530) (lf 1130496974353940492) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 936823494653034504) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 136348502573176) (lf 2080595991) (lf 2080595991)) (node (lf 21475369008) (lf 1026926274868150330) (lf 21475369008) (lf 21475369008)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603)) (node (lf 3293521) (lf 828747003763834900) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1368199) (lf 125353386082328) (lf 8560054946807259938842) (lf 1368199)) (node (lf 12416491657) (lf 819740902544556060) (lf 12416491657) (lf 12416491657)) (node (lf 99740291179273090748661770) (lf 1117004865827848268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 1130507971483648042) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 100064886734902) (lf 855785096081817648) (lf 5436219409)) (node (lf 12819226791) (lf 981879285223211052) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 15435907174) (lf 6107619411) (lf 6107619411)) (node (lf 3252619) (lf 138004279394374) (lf 3252619) (lf 3252619))) (node (node (lf 118209782145171) (lf 981902372551442443) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639157) (lf 12214288438) (lf 12416639157) (lf 12416639157)) (node (lf 15101305037) (lf 1103464382010146836) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 8191020978444014092300) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 981883680853491736) (lf 2617548835) (lf 2617548835)) (node (lf 7121298999747529801888) (lf 1117010363385823290) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892455) (lf 134701315784742) (lf 1892455) (lf 1892455)) (node (lf 3244383) (lf 8191102047635353419796) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 1106053) (lf 3359091) (lf 765699907649880086) (lf 1106053)) (node (lf 10773348927598900822020) (lf 1117004865827602456) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042021381) (lf 16643981370) (lf 55531042021381) (lf 55531042021381)) (node (lf 15638257893) (lf 138004682506350) (lf 15638257893) (lf 15638257893))) (node (node (lf 80999653353768227677749252) (lf 85771235967004) (lf 122058140024926) (lf 80999653353768227677749252)) (node (lf 90068884532267570048622602) (lf 1026906484061798428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082885) (lf 981902374967394390) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800663) (lf 1130517867491098672) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 117656804573242) (lf 1071978769453793374) (lf 12013707411)) (node (lf 3959857203) (lf 100067638165556) (lf 3959857203) (lf 3959857203)) (node (lf 14295802005) (lf 1130494775062216712) (lf 14295802005) (lf 14295802005)) (node (lf 3260685) (lf 828743704423596040) (lf 3260685) (lf 3260685))) (node (node (lf 120407060603027) (lf 119855223881735) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685058221) (lf 8043744286519220420662) (lf 12685058221) (lf 12685058221)) (node (lf 123160269373654) (lf 1103496267847827476) (lf 123160269373654) (lf 123160269373654)) (node (lf 3277119) (lf 6272640659568023879692) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 3441023) (lf 828755799991205910) (lf 872488965)) (node (lf 8412526040113556504708) (lf 15033171992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543813) (lf 8412724209487914467392) (lf 15369543813) (lf 15369543813)) (node (lf 827469) (lf 1130525563267301412) (lf 827469) (lf 827469))) (node (node (lf 139275) (lf 981879282806915079) (lf 828755801064947750) (lf 139275)) (node (lf 97318390292621) (lf 819749697295401004) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 1008926170412744794) (lf 6375989323) (lf 6375989323)) (node (lf 25233924200) (lf 134705074077790) (lf 25233924200) (lf 25233924200))) (node (node (lf 46732801155093) (lf 9329164346) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 116560312827956) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101255893) (lf 1103509461182251016) (lf 15101255893) (lf 15101255893)) (node (lf 3375385) (lf 828753600028393480) (lf 3375385) (lf 3375385))) (node (node (lf 88521223348365) (lf 1106026) (lf 88521223348365) (lf 88521223348365)) (node (lf 96114251527134608856825886) (lf 1035927976967716918) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17248821457) (lf 1130507970141470742) (lf 17248821457) (lf 17248821457)) (node (lf 3260743) (lf 1044936278015803404) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221601413) (lf 100064618266648) (lf 765699907918315546) (lf 13221601413)) (node (lf 12416508069) (lf 8043555121041219354652) (lf 12416508069) (lf 12416508069)) (node (lf 15637979273) (lf 8043744298613848326220) (lf 15637979273) (lf 15637979273)) (node (lf 131407076245678) (lf 1130514568285077542) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 981883680853491723) (lf 8781650069469870669862) (lf 1433739)) (node (lf 4228243499) (lf 918828889097732140) (lf 4228243499) (lf 4228243499)) (node (lf 1513262256791076880) (lf 126458870415456) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1720444884563640414) (lf 138001863196740) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7822230220957683957892) (lf 963886877550231636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669479) (lf 12080463924) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 138001058463756) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162407) (lf 5682263784414951669772) (lf 3162407) (lf 3162407))) (node (node (lf 6375596055) (lf 981870486713761816) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 981896874993221690) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 134702523695130) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 855771900063236116) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188959098322862084) (lf 136348502523928) (lf 101166076919844) (lf 1188959098322862084)) (node (lf 15637881009) (lf 10469457948) (lf 15637881009) (lf 15637881009)) (node (lf 120410416455883) (lf 117661971955796) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 1130517867088445482) (lf 2056403) (lf 2056403))) (node (node (lf 14026940557) (lf 981884783653765174) (lf 882809992917844030) (lf 14026940557)) (node (lf 1450033) (lf 1035922479409578028) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 16643981418) (lf 14698586323) (lf 14698586323)) (node (lf 3326211) (lf 1130525565817438282) (lf 3326211) (lf 3326211))) (node (node (lf 117659959222406) (lf 1035945571099918422) (lf 117659959222406) (lf 117659959222406)) (node (lf 16711622839) (lf 8043645207327418089526) (lf 16711622839) (lf 16711622839)) (node (lf 14832738461) (lf 137999447916564) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 6272568601973985820684) (lf 3375413) (lf 3375413))) (node (node (lf 6644097059) (lf 1116991671687872536) (lf 6644097059) (lf 6644097059)) (node (lf 9445602264933327044768) (lf 1035947767908483130) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808365639) (lf 138000521756720) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342687) (lf 828759098391920660) (lf 3342687) (lf 3342687)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 909828289731313684) (lf 155653)) (node (lf 11476983971) (lf 119852807700504) (lf 11476983971) (lf 11476983971)) (node (lf 5033746499) (lf 123152416636986) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787996386) (lf 134703329050692) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1138699) (lf 810733703893778460) (lf 792724804620124198) (lf 1138699)) (node (lf 1044931881714614408) (lf 8043735265026314502172) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 981897982156300426) (lf 125358553464916) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056518695862450) (lf 134702523875376) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027071633) (lf 100064618692662) (lf 1071961177267748926) (lf 14027071633)) (node (lf 1369129474381414416) (lf 136350985551916) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14698569923) (lf 1130480481410842632) (lf 14698569923) (lf 14698569923)) (node (lf 3547567) (lf 1103509466014089296) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 1117010364392734806) (lf 1269787) (lf 1269787)) (node (lf 1116998273120780468) (lf 7896125297933001785398) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825498701911) (lf 1130496974890811412) (lf 69825498701911) (lf 69825498701911)) (node (lf 3359031) (lf 720660612170072076) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138823) (lf 3408249) (lf 1044923084547358742) (lf 1138823)) (node (lf 125905692565667) (lf 1117009263874179096) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758931139) (lf 7896161332227578953792) (lf 13758931139) (lf 13758931139)) (node (lf 16712016101) (lf 1103478676735262756) (lf 16712016101) (lf 16712016101))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 114359947362374) (lf 95118293082253)) (node (lf 94569476931722) (lf 10470015004) (lf 94569476931722) (lf 94569476931722)) (node (lf 990906280989769924) (lf 125358687682646) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 1103512762401538096) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 126452897726522) (lf 1071971067906097222) (lf 12013756563)) (node (lf 12148170915) (lf 98964502691892) (lf 12148170915) (lf 12148170915)) (node (lf 47834326425623) (lf 138001058430984) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 675614715594063880) (lf 3244303) (lf 3244303))) (node (node (lf 119857170497674) (lf 1117015860944044043) (lf 119857170497674) (lf 119857170497674)) (node (lf 35738356244511) (lf 963870384271835190) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818512) (lf 1130534358286712852) (lf 193520556818512) (lf 193520556818512)) (node (lf 3440961) (lf 828755799320117260) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483134469) (lf 98965106622475) (lf 936849887629803542) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 1117018059967332376) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687883331) (lf 125357211287616) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833871) (lf 1130496976098770982) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 253963) (lf 1116987274648551468) (lf 909828290939273254) (lf 253963)) (node (lf 846773498580123812) (lf 981879282807029804) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448523) (lf 1035947768177016922) (lf 14027448523) (lf 14027448523)) (node (lf 2105595) (lf 138004682702958) (lf 2105595) (lf 2105595))) (node (node (lf 99516339626131) (lf 12886007872) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307581975) (lf 117659824472116) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040023) (lf 1103464381473275916) (lf 2040023) (lf 2040023)) (node (lf 3195163) (lf 855785093397463048) (lf 3195163) (lf 3195163))) (node (node (lf 103914386137229) (lf 8456585227) (lf 103914386137229) (lf 103914386137229)) (node (lf 12886466734) (lf 1116992771199942710) (lf 12886466734) (lf 12886466734)) (node (lf 1859683) (lf 1130517865746268182) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 6272568606372032331796) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1105927) (lf 105562176487448) (lf 828752501724708890) (lf 1105927)) (node (lf 15637815463) (lf 810733701947621404) (lf 15637815463) (lf 15637815463)) (node (lf 127557309071496) (lf 123158993305676) (lf 127557309071496) (lf 127557309071496)) (node (lf 1666396739890462770) (lf 1130531060959739942) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 927837190414745734) (lf 12080701492) (lf 8560081977201117233194) (lf 927837190414745734)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 126459138850916) (lf 14027432081) (lf 14027432081)) (node (lf 17248821441) (lf 1130534361507938372) (lf 17248821441) (lf 17248821441))) (node (node (lf 30238650343447) (lf 116557561544788) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 918834384642457654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224362949183415074970) (lf 137998105100300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326247) (lf 6493920523659648335884) (lf 3326247) (lf 3326247))) (node (node (lf 123708011454609) (lf 810742494416699416) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 981901273039798330) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 1130514567479771162) (lf 7047258149) (lf 7047258149)) (node (lf 3490135) (lf 1044923084413141012) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 155659) (lf 3342697) (lf 1071957876316946452) (lf 155659)) (node (lf 15235113123) (lf 963875879145439256) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 125352782102586) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365787996326) (lf 138002266587210) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 614411) (lf 85770967138332) (lf 936839992696242214) (lf 614411)) (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 44535388921925) (lf 116556689129556) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007221) (lf 1103489672657010736) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 12214255627) (lf 127555697705030) (lf 1543675923)) (node (lf 12953460909) (lf 7084369478396991160372) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647172) (lf 1130485978969063432) (lf 186922681647172) (lf 186922681647172)) (node (lf 3227913) (lf 1130531064717836382) (lf 3227913) (lf 3227913))) (node (node (lf 50029859659795) (lf 119856096428122) (lf 50029859659795) (lf 50029859659795)) (node (lf 1414164371814629402) (lf 112162400469046) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364418591) (lf 138001058529300) (lf 69825364418591) (lf 69825364418591)) (node (lf 3359035) (lf 828747003226963980) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1204363) (lf 3539321) (lf 828752501456273430) (lf 1204363)) (node (lf 15369347237) (lf 14362001432) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311491) (lf 954868682575216704) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449960491) (lf 1130507971080994852) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552835717) (lf 819749699241558060) (lf 828755800930730020) (lf 112711552835717)) (node (lf 26941055131661) (lf 98967589650476) (lf 26941055131661) (lf 26941055131661)) (node (lf 990906280989720716) (lf 1035945570495938646) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781943) (lf 134703329247300) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496403) (lf 9329000506) (lf 15944596496403) (lf 15944596496403)) (node (lf 819754100241744018) (lf 105565196386356) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104419007622332438) (lf 134699301781512) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195157) (lf 101165808287752) (lf 3195157) (lf 3195157))) (node (node (lf 156132597514252) (lf 1117018060974129252) (lf 156132597514252) (lf 156132597514252)) (node (lf 34638576148527) (lf 981884782781349942) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321425) (lf 1130493676490096662) (lf 15101321425) (lf 15101321425)) (node (lf 3178821) (lf 8560054939110678544396) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 117656804573195) (lf 936831191234428950) (lf 4630814725)) (node (lf 12282290339) (lf 868376) (lf 12282290339) (lf 12282290339)) (node (lf 12027736550504854511622) (lf 12885770304) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13503516619794991923246) (lf 138001058676774) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647199) (lf 98965106671668) (lf 1071957877524906022) (lf 647199)) (node (lf 846773498580074636) (lf 94566456180780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714443) (lf 119855224012890) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 1130517868430622782) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670533) (lf 963882479503720524) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512780695877238806) (lf 981883683269722164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136354475983060) (lf 1130493675819008012) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326235) (lf 999900281473581064) (lf 3326235) (lf 3326235))) (node (node (lf 8117414157133615939724) (lf 16643981323) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028272) (lf 1116992771602710582) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459523) (lf 1130534358420930582) (lf 7181459523) (lf 7181459523)) (node (lf 3178833) (lf 6051225691885624573972) (lf 3178833) (lf 3178833)))) (node (node (node (lf 581639) (lf 119855827861528) (lf 8191102050933888303130) (lf 581639)) (node (lf 12416589989) (lf 7084369465202851627036) (lf 12416589989) (lf 12416589989)) (node (lf 58829979639883) (lf 126457528238156) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 1130500274902138922) (lf 2007251) (lf 2007251))) (node (node (lf 5435957261) (lf 98965107228724) (lf 1071957877793341482) (lf 5435957261)) (node (lf 11745452199) (lf 981879283881033772) (lf 11745452199) (lf 11745452199)) (node (lf 5839167571) (lf 125352782151780) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 134705073340486) (lf 3195139) (lf 3195139))) (node (node (lf 84023517438318590189256710) (lf 1117009265149542484) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651826838) (lf 1026920777309962294) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 1103509461450686476) (lf 14832853197) (lf 14832853197)) (node (lf 3260715) (lf 666609715362562060) (lf 3260715) (lf 3260715))) (node (node (lf 1008911880453062800) (lf 11543085080) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 141300197695665) (lf 981902372551442490) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003056068993060733092) (lf 1130534358689366042) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473755) (lf 828753600833699860) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7674539171474529533974) (lf 548883)) (node (lf 55528894275589) (lf 963882476215304216) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042021443) (lf 868410) (lf 55531042021443) (lf 55531042021443)) (node (lf 197919140266084) (lf 134705744969832) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1663115) (lf 963856091224653852) (lf 104465953980478) (lf 1663115)) (node (lf 58827831894059) (lf 8412697168098940895260) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448837) (lf 981902373625217110) (lf 5436448837) (lf 5436448837)) (node (lf 8121147479) (lf 1103492971191943216) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570224147) (lf 116557292929082) (lf 999913478834339920) (lf 5570224147)) (node (lf 864788446912544912) (lf 8264961099116549947444) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916741) (lf 1103472077786349576) (lf 14295916741) (lf 14295916741)) (node (lf 3178765) (lf 5460866824533992112136) (lf 3178765) (lf 3178765))) (node (node (lf 85232590831888008332066826) (lf 14630871130) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559221) (lf 954863183674900534) (lf 12953559221) (lf 12953559221)) (node (lf 123710025195727) (lf 134700107087892) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522875) (lf 101165808320524) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3359103) (lf 8191102048734865047574) (lf 1597603)) (node (lf 99517413499013) (lf 1117012562409111576) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758931077) (lf 963875881829974080) (lf 13758931077) (lf 13758931077)) (node (lf 876645) (lf 1130514568150859812) (lf 876645) (lf 876645))) (node (node (lf 7527046280383705464964) (lf 954857688062918700) (lf 999900283352629284) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 8043600165833586163756) (lf 3288703013) (lf 3288703013)) (node (lf 6376005711) (lf 14362329174) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 138002266783818) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 46731190542357) (lf 136348502523962) (lf 46731190542357) (lf 46731190542357)) (node (lf 1387137825643986964) (lf 8043735278220454035508) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038103) (lf 1103496267042521096) (lf 14967038103) (lf 14967038103)) (node (lf 3277079) (lf 936836692550746120) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397517) (lf 1117019160485757030) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823216705567) (lf 1026920777712959542) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305041) (lf 1130500273559961622) (lf 15101305041) (lf 15101305041)) (node (lf 3162439) (lf 855785093665898508) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221568645) (lf 94567328481304) (lf 8560289131788860375062) (lf 13221568645)) (node (lf 15503646887) (lf 1032216) (lf 15503646887) (lf 15503646887)) (node (lf 14027366537) (lf 1116998269160849472) (lf 14027366537) (lf 14027366537)) (node (lf 16040902830) (lf 134701315047462) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187975) (lf 954862082686615563) (lf 8191264187117543702566) (lf 1187975)) (node (lf 4228259887) (lf 864785694911365164) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 125359358771296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1810621) (lf 1103512763341062206) (lf 1810621) (lf 1810621))) (node (node (lf 954848892909928580) (lf 1117004866834595916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091751) (lf 8486529193584326639668) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224275482) (lf 1103478675124649996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 999873890375745544) (lf 3178789) (lf 3178789))) (node (node (lf 4228112411) (lf 136348771008632) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421873) (lf 105560230330426) (lf 106115691421873) (lf 106115691421873)) (node (lf 15504007363) (lf 1130496975293464602) (lf 15504007363) (lf 15504007363)) (node (lf 3342673) (lf 747685509006147604) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122313) (lf 126452897726488) (lf 999900282681540634) (lf 1122313)) (node (lf 15637880997) (lf 864776894657544220) (lf 15637880997) (lf 15637880997)) (node (lf 99740291233317385855918090) (lf 136353133035596) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 1130511270018580522) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 918834388602028086) (lf 936849889374634032) (lf 9731940489)) (node (lf 16040452263) (lf 1026915280154820652) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 136354877866086) (lf 5839151171) (lf 5839151171)) (node (lf 3285391) (lf 134706147213382) (lf 3285391) (lf 3285391))) (node (node (lf 100065692762246) (lf 1008923973335646294) (lf 100065692762246) (lf 100065692762246)) (node (lf 136901614297269) (lf 1116992771199549494) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 1130485979774369812) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 8559955859918876213260) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 1026919677798285336) (lf 2885984291) (lf 2885984291)) (node (lf 9445602264933595545776) (lf 117656200593466) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 61029942616135) (lf 137999850668070) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 6494019607249497178132) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 792721505414152214) (lf 1138821)) (node (lf 11611185315) (lf 981901273039798296) (lf 11611185315) (lf 11611185315)) (node (lf 11953868503918561476612) (lf 1032250) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257893) (lf 1103473179177041956) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000833945388945089052676) (lf 10470088732) (lf 127555698163816) (lf 81000833945388945089052676)) (node (lf 90068884532267569981440010) (lf 125354795368476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082829) (lf 8412724221582542372950) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523800631) (lf 1103503966308384816) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 119855827861562) (lf 1071984267011932264) (lf 14161191059)) (node (lf 3959873587) (lf 819754096684089396) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 1130496974085505032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 8191020976244990836744) (lf 3293453) (lf 3293453))) (node (node (lf 85772310036618) (lf 119855828156506) (lf 85772310036618) (lf 85772310036618)) (node (lf 12685058205) (lf 8412679167994082541622) (lf 12685058205) (lf 12685058205)) (node (lf 123160269373646) (lf 1130517865612050452) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309887) (lf 828753600296828940) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 7674638250666331865110) (lf 1409359877)) (node (lf 1368103) (lf 123153758814232) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 8486511185782886891584) (lf 125908377247941) (lf 125908377247941)) (node (lf 827437) (lf 1103509463061299236) (lf 827437) (lf 827437))) (node (node (lf 139271) (lf 1026915282369413164) (lf 828759099599880230) (lf 139271)) (node (lf 95119232770189) (lf 100067101294636) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731147) (lf 123159932829786) (lf 7449731147) (lf 7449731147)) (node (lf 16712130745) (lf 138003608961118) (lf 16712130745) (lf 16712130745))) (node (node (lf 46732801187861) (lf 963875882433953856) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 9150539922645040398388) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761493) (lf 1130531058946473992) (lf 1761493) (lf 1761493)) (node (lf 3408153) (lf 747672309632122888) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638229) (lf 1138794) (lf 103914654638229) (lf 103914654638229)) (node (lf 96114251522628260181950494) (lf 126456051843126) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101206689) (lf 1103489670912180246) (lf 15101206689) (lf 15101206689)) (node (lf 3293511) (lf 5682272796012252938260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074183301) (lf 100064886702104) (lf 792721505682587674) (lf 11074183301)) (node (lf 11208532105) (lf 94568469331996) (lf 11208532105) (lf 11208532105)) (node (lf 1908945) (lf 8412679180088710447180) (lf 1908945) (lf 1908945)) (node (lf 131407076245678) (lf 1103496269055787046) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 981883684142137396) (lf 828759099868315690) (lf 1695883)) (node (lf 7449468971) (lf 112161729380396) (lf 7449468971) (lf 7449468971)) (node (lf 1513262256791060496) (lf 15033253984) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1720444884563640382) (lf 1130517868833275972) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087519248516) (lf 963886874261880843) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015642841255) (lf 98964503085108) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245001371) (lf 1103486371706159116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211559) (lf 720657313635139596) (lf 3211559) (lf 3211559))) (node (node (lf 6375858207) (lf 1026906483658555416) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 1035940071326974010) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258211) (lf 138001058578458) (lf 7047258211) (lf 7047258211)) (node (lf 3490133) (lf 882793497827508244) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1188963496369373188) (lf 136348770959384) (lf 882795697656070180) (lf 1188963496369373188)) (node (lf 15637815433) (lf 85770363158556) (lf 15637815433) (lf 15637815433)) (node (lf 120410282221763) (lf 119860995244116) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 1130525563669954602) (lf 2056371) (lf 2056371))) (node (node (lf 10805715081) (lf 1008906381149601846) (lf 104465953243198) (lf 10805715081)) (node (lf 11215908654132681342992) (lf 126455380754476) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1032298) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 1103509465611436106) (lf 3350935) (lf 3350935))) (node (node (lf 13745439023113) (lf 1035945568885194763) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526453) (lf 8412580088802280210486) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1103472078591655956) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 6493929530858903093260) (lf 3391797) (lf 3391797))) (node (node (lf 11208532131) (lf 954863182198259736) (lf 11208532131) (lf 11208532131)) (node (lf 9445602263833815416992) (lf 119853881704506) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 56631493189671) (lf 16443179168) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375457) (lf 7010555462912068419604) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 936849887495585812) (lf 286725)) (node (lf 12013854883) (lf 7114014744) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 15033172026) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 138001863934020) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 810733704162213916) (lf 101166211137574) (lf 106507)) (node (lf 1044936279761125512) (lf 8412670146501176623132) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 981896882577490058) (lf 1026937271729553492) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2040053) (lf 138001058758704) (lf 2040053) (lf 2040053))) (node (node (lf 14027202705) (lf 100062672109579) (lf 1044942878038360132) (lf 14027202705)) (node (lf 11879702701) (lf 11543756844) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 3383707) (lf 1130531063778312272) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 1117010364661170262) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115755) (lf 8043699250522946633782) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451415) (lf 1103478675661520916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 6051225687487578062860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3424633) (lf 1071944682311630870) (lf 1204359)) (node (lf 125906229436579) (lf 981902372551442456) (lf 125906229436579) (lf 125906229436579)) (node (lf 14295802051) (lf 8412670166292385923136) (lf 14295802051) (lf 14295802051)) (node (lf 1908965) (lf 1130500274499485732) (lf 1908965) (lf 1908965))) (node (node (lf 112710479126669) (lf 85770967695388) (lf 122056528871494) (lf 112710479126669)) (node (lf 95668988559498) (lf 7527082324569524437036) (lf 95668988559498) (lf 95668988559498)) (node (lf 936861435992506508) (lf 1026938371241181270) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130775) (lf 1130534360165761072) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 7114014727) (lf 1044957166320730182) (lf 14161240211)) (node (lf 12148170899) (lf 7896071253637961613364) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 1103486371437723656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 8191029983444245594120) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 123154363039840) (lf 1286173) (lf 1286173)) (node (lf 69823350956091) (lf 8486484158687564480566) (lf 69823350956091) (lf 69823350956091)) (node (lf 23623114846) (lf 1130488178931875862) (lf 23623114846) (lf 23623114846)) (node (lf 3506497) (lf 7010528436916257636364) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 100064618266635) (lf 999900282413105174) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 125352782102552) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027664488512300269574) (lf 1026926276613275712) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438324303) (lf 1103478676869480486) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 385035) (lf 1116987274916986924) (lf 936849888703545382) (lf 385035)) (node (lf 792728653582860428) (lf 94565114003500) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966989007) (lf 126458467762266) (lf 14966989007) (lf 14966989007)) (node (lf 2056413) (lf 1130511271360757822) (lf 2056413) (lf 2056413))) (node (node (lf 117108525670547) (lf 12885426187) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437260579116744491030) (lf 963869284760207412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843413) (lf 1130485979237498892) (lf 1843413) (lf 1843413)) (node (lf 3244315) (lf 882806691161735176) (lf 3244315) (lf 3244315))) (node (node (lf 6936696433977169445004) (lf 9329164394) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 105565935550638) (lf 100064014712886) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913040483) (lf 1130525562327777302) (lf 6913040483) (lf 6913040483)) (node (lf 3260747) (lf 828744804740546580) (lf 3260747) (lf 3260747)))) (node (node (node (lf 73735) (lf 116557292929048) (lf 6272640667264605274138) (lf 73735)) (node (lf 12416508041) (lf 98966515908636) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1026932872340865100) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1103512761730449446) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 12080021515) (lf 855785095679164458) (lf 1187857)) (node (lf 11879702695) (lf 963864885371519020) (lf 11879702695) (lf 11879702695)) (node (lf 15101206673) (lf 9150621013826612281444) (lf 15101206673) (lf 15101206673)) (node (lf 141303889002688) (lf 138002265882694) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 47830836387863) (lf 14228185172) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 954863182198292534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162411) (lf 828743704692031500) (lf 3162411) (lf 3162411))) (node (node (lf 105563922071696) (lf 954857684640038936) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115557171361) (lf 116555346772026) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139018789) (lf 1130517866014703642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359067) (lf 6272631656766815633428) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 855765297758978068) (lf 286731)) (node (lf 8338730055520019054755) (lf 105560230330392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 126450951569466) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 134704134357072) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 85771235573788) (lf 999890387479543846) (lf 1155211)) (node (lf 32438747504683) (lf 8043744272225569259548) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448843) (lf 136353669906516) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 1130511270421233712) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1116992772206690358) (lf 130854232637510) (lf 1812111379)) (node (lf 11879686289) (lf 7822239241346715402292) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647124) (lf 1130488177992351752) (lf 186922681647124) (lf 186922681647124)) (node (lf 3260681) (lf 1130534363252768862) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 14630469639) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814563866) (lf 918834387998048310) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105784551419033653416149022) (lf 1103486372243030036) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 7453178237092054122508) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335435) (lf 3187075) (lf 828753600967917590) (lf 1335435)) (node (lf 12148056197) (lf 117656200593432) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182403) (lf 8412679173491640680512) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181262891) (lf 1103489671851704356) (lf 7181262891) (lf 7181262891))) (node (node (lf 112711552966797) (lf 819749699509993516) (lf 8560054952304818077732) (lf 112711552966797)) (node (lf 3288703019) (lf 810742499382820908) (lf 3288703019) (lf 3288703019)) (node (lf 1695823) (lf 14362165334) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 16443179078) (lf 16577650871) (lf 16577650871))) (node (node (lf 29138736029715) (lf 1105978) (lf 29138736029715) (lf 29138736029715)) (node (lf 1482805) (lf 864790092957876276) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 137997836664840) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162391) (lf 855771899257929736) (lf 3162391) (lf 3162391))) (node (node (lf 1279038238836817932) (lf 125353386295396) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 34638576148511) (lf 8412724203990356328502) (lf 34638576148511) (lf 34638576148511)) (node (lf 17248821471) (lf 1130494776001740822) (lf 17248821471) (lf 17248821471)) (node (lf 3195205) (lf 828759097855049740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 85770966892568) (lf 999881586957139990) (lf 9463472261)) (node (lf 15503515811) (lf 136347495776280) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1116998268758081600) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503584176538449985582) (lf 1103486373450989606) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 647215) (lf 98965375107124) (lf 909818389160575014) (lf 647215)) (node (lf 1433647) (lf 8412580083304722071596) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 136354072559706) (lf 16040845519) (lf 16040845519)) (node (lf 2105533) (lf 1130525565012131902) (lf 2105533) (lf 2105533))) (node (node (lf 117110136348821) (lf 112159515033676) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503480342) (lf 8412724202890844700724) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1794139) (lf 1103473177566429196) (lf 1794139) (lf 1794139)) (node (lf 3391773) (lf 1044936277747367944) (lf 3391773) (lf 3391773))) (node (node (lf 8117414155484147122316) (lf 1106046) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 21475369022) (lf 954868679756480570) (lf 21475369022) (lf 21475369022)) (node (lf 15504023779) (lf 137999447965722) (lf 15504023779) (lf 15504023779)) (node (lf 3211601) (lf 6272586620770541846548) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 119852807421963) (lf 6494019610548032061466) (lf 1122439)) (node (lf 11879620745) (lf 7822239228152575868956) (lf 11879620745) (lf 11879620745)) (node (lf 58829979607107) (lf 1035940072937799756) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 134702523826218) (lf 2007219) (lf 2007219))) (node (node (lf 3288473609) (lf 98964502642699) (lf 8560145027595900534826) (lf 3288473609)) (node (lf 12819226795) (lf 119858310889516) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 136354743648356) (lf 6107603027) (lf 6107603027)) (node (lf 3219847) (lf 138003608223814) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546404981246148614) (lf 116557293273172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076653868811560468630) (lf 1035927976698921014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853149) (lf 1130531059214909452) (lf 14832853149) (lf 14832853149)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867))) (node (node (lf 123158188531856) (lf 94566456066072) (lf 123158188531856) (lf 123158188531856)) (node (lf 141300197695649) (lf 1008923970718318650) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099004218327990436) (lf 134701181567012) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539291) (lf 7010510426915794632724) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 738678309885607958) (lf 548899)) (node (lf 10773132750418740527108) (lf 1026932871938015256) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 136347495776314) (lf 55531042086981) (lf 55531042086981)) (node (lf 197920146923622) (lf 138004279853160) (lf 197920146923622) (lf 197920146923622))) (node (node (lf 1155085) (lf 963856091493089308) (lf 107764488863812) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 119857237147676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 119861129461846) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 1130514568956166192) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 116553870163979) (lf 1044949475108126800) (lf 10134659219)) (node (lf 1466419) (lf 8412535051706494795828) (lf 1466419) (lf 1466419)) (node (lf 14295916693) (lf 1130493675550572552) (lf 14295916693) (lf 14295916693)) (node (lf 3195149) (lf 6272523563778688778248) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897477251082) (lf 1117012563415990362) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953559213) (lf 116560447045686) (lf 12953559213) (lf 12953559213)) (node (lf 123710025162959) (lf 137998641971220) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211583) (lf 936836692819181580) (lf 3211583) (lf 3211583)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8560036930209727168534) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 119855223881752) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369674949) (lf 119859653066816) (lf 15369674949) (lf 15369674949)) (node (lf 876621) (lf 1103496268921569316) (lf 876621) (lf 876621))) (node (node (lf 7527046286980976582794) (lf 954857688331354156) (lf 1071957877390688292) (lf 7527046286980976582794)) (node (lf 3020201997) (lf 8412535047308448284716) (lf 3020201997) (lf 3020201997)) (node (lf 7449747535) (lf 1117010363788755030) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161192) (lf 134704134553680) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 29138736029701) (lf 136348770959418) (lf 29138736029701) (lf 29138736029701)) (node (lf 169328347742228) (lf 8412670159695316156468) (lf 169328347742228) (lf 169328347742228)) (node (lf 16577650839) (lf 1130517864806744072) (lf 16577650839) (lf 16577650839)) (node (lf 3293463) (lf 999887087334047752) (lf 3293463) (lf 3293463))) (node (node (lf 86322065875085) (lf 126452897923174) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216672815) (lf 125356540198966) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101304993) (lf 134702523662358) (lf 15101304993) (lf 15101304993)) (node (lf 3211591) (lf 936849886958714892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 98965106622488) (lf 8781695096670051434518) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 6641602571436743295004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1908933) (lf 8412670172889455689804) (lf 1908933) (lf 1908933)) (node (lf 131407076245678) (lf 137999849930790) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 954862086377865268) (lf 8191291208715307974694) (lf 1433745)) (node (lf 7449485359) (lf 8043699245025388494892) (lf 7449485359) (lf 7449485359)) (node (lf 1513254010252525584) (lf 1026943868799320160) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1153058959936684220) (lf 1130534361105285182) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 954862087519248530) (lf 1117004867103031372) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091735) (lf 125356405981236) (lf 105015777091735) (lf 105015777091735)) (node (lf 1558295504352788506) (lf 1130500272888872972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 8781650052977196253192) (lf 3195173) (lf 3195173))) (node (node (lf 6375596059) (lf 774704900767711256) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 12885426234) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007331) (lf 1103478676064174106) (lf 15504007331) (lf 15504007331)) (node (lf 3375445) (lf 765699907515662356) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9739988966106397196292) (lf 9329000472) (lf 1044936278955327514) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 963856087936090140) (lf 15637717129) (lf 15637717129)) (node (lf 99740291233317385788735498) (lf 13691240524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 138000118366250) (lf 2023603) (lf 2023603))) (node (node (lf 10805715085) (lf 954863185621057590) (lf 999900284157935664) (lf 10805715085)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 15436071014) (lf 5839151123) (lf 5839151123)) (node (lf 3293443) (lf 138004682096710) (lf 3293443) (lf 3293443))) (node (node (lf 117657878806662) (lf 1008923970718318603) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953526455) (lf 7527136373262611120182) (lf 12953526455) (lf 12953526455)) (node (lf 14832804045) (lf 1130488178797658132) (lf 14832804045) (lf 14832804045)) (node (lf 3309873) (lf 8781316788803793485836) (lf 3309873) (lf 3309873))) (node (node (lf 2886000675) (lf 98963160465432) (lf 2886000675) (lf 2886000675)) (node (lf 9445602264933595545760) (lf 1008926169741606970) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 61029942616103) (lf 138000119103530) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293535) (lf 828755799856988180) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 101165808402454) (lf 1204357)) (node (lf 12148056227) (lf 1026937269984591896) (lf 12148056227) (lf 12148056227)) (node (lf 11953940561512599404548) (lf 136347898544186) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712016103) (lf 1130494776941264932) (lf 16712016103) (lf 16712016103))) (node (node (lf 81000834017446539126980612) (lf 10469212171) (lf 130854233047150) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 126454307012636) (lf 96218878664867) (lf 96218878664867)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 1130525564072607792) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 119852807700491) (lf 8560199081786545356862) (lf 10403111059)) (node (lf 3959840803) (lf 864790088797077556) (lf 3959840803) (lf 3959840803)) (node (lf 1761367) (lf 1103478674856214536) (lf 1761367) (lf 1761367)) (node (lf 3326221) (lf 720658412878348296) (lf 3326221) (lf 3326221))) (node (node (lf 981870491076804746) (lf 119856096591962) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12684992669) (lf 8486466144289054965814) (lf 12684992669) (lf 12684992669)) (node (lf 123160269340878) (lf 1130525562193559572) (lf 123160269340878) (lf 123160269340878)) (node (lf 3350935) (lf 747674508655378444) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 855785094336987158) (lf 2483101701)) (node (lf 56628540203047) (lf 1035953265466703896) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 123158187999296) (lf 117111747289221) (lf 117111747289221)) (node (lf 630829) (lf 1130531060825522212) (lf 630829) (lf 630829))) (node (node (lf 253969) (lf 94567328989228) (lf 855785095410728998) (lf 253969)) (node (lf 103915460059277) (lf 819749698637578284) (lf 103915460059277) (lf 103915460059277)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 16712016057) (lf 134705745166440) (lf 16712016057) (lf 16712016057))) (node (node (lf 46732801122309) (lf 1035933476472012864) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 8043744285419708792884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868629) (lf 1130534357481406472) (lf 16711868629) (lf 16711868629)) (node (lf 3490073) (lf 8191102041038283653128) (lf 3490073) (lf 3490073))) (node (node (lf 121506840682645) (lf 136348502524010) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691372719) (lf 9150620988537844842550) (lf 106115691372719) (lf 106115691372719)) (node (lf 17248821409) (lf 134700241305622) (lf 17248821409) (lf 17248821409)) (node (lf 3342663) (lf 720658413683654676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221666949) (lf 9060171800) (lf 936836693758705690) (lf 13221666949)) (node (lf 15637733541) (lf 6715425576528734748700) (lf 15637733541) (lf 15637733541)) (node (lf 1712265) (lf 117661435084876) (lf 1712265) (lf 1712265)) (node (lf 974931) (lf 1130517866820010022) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1026919677798285323) (lf 7010555475006696325162) (lf 1433735)) (node (lf 4228243495) (lf 9150503889449974857772) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 136354475212896) (lf 14027448525) (lf 14027448525)) (node (lf 1720444884563509310) (lf 1130525565414785092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 981901273039798283) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 136351522422836) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029675210) (lf 1130507969470382092) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227943) (lf 6051198665889813790732) (lf 3227943) (lf 3227943))) (node (node (lf 106113677893777) (lf 85769020735512) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 112157300195386) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806341) (lf 1130507970409906202) (lf 6778806341) (lf 6778806341)) (node (lf 3539285) (lf 87970862907412) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188963496839159814) (lf 9060728856) (lf 90170691469348) (lf 1188963496839159814)) (node (lf 15637880969) (lf 105563585773596) (lf 15637880969) (lf 15637880969)) (node (lf 120410416439491) (lf 123159530176596) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859795) (lf 1103509463463952426) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 1026920779659116598) (lf 936853188446388286) (lf 11879456905)) (node (lf 1369129474381430828) (lf 11543593004) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 136347898544234) (lf 14295916691) (lf 14295916691)) (node (lf 3416479) (lf 1130531063375659082) (lf 3416479) (lf 3416479))) (node (node (lf 153933305790484) (lf 117657073172566) (lf 153933305790484) (lf 153933305790484)) (node (lf 136902151184565) (lf 864791191127326774) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 1103473178103300116) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 828744804203675660) (lf 3424565) (lf 3424565))) (node (node (lf 11476967587) (lf 963870381587218456) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 14630469690) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 16845832352) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 855785094202769428) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p43407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31436480d301ae0f14188921d05924886166921f83fe0a9a90ec0f71c35456e24586c3093e127477b8ee51e1201b4259840124323c3c265859d0b42168c28f915aa43720bc3da5219896601b40eb80d10e421c9437586f30f9a1ee426a857f088d485e3a2921390621c8a005c1950e8a1d2437786f50e461f1c068800b08e1483e174920d87be0f12062c0c51d89482e3619203812206828f7c67d0ce201c4039836b23dd03160628e1b23cb0f6c1e240c5818a0f0c1ed8e1a95db045c0ba40c581ae036c9008e83018a0ba475382ab1c820ab46b8805901620bcc734834306ae373470d81b503762bb2578c735102a1d82576cded0226074c0358da504e634fc0be803d01de22ee0b580770e5e1e2e417870889cf20c439640c591760f0c3c586c309ce2bcc45d83c505e60f0c06292011d0619f433883a11b9a0dac8f2837b0d362bc436e8ae7a27e44ea45dc3cb24023a0c36184e7158a2bb414a88bb018a022c90682e91d4e47dc7848e1b22a23c3c8f891fd01de117c69f44e789ce2abe70d8a5b87b63b12273c3c30f1648047418ae7078a0bcc1e18b03159a031452d8af70cfa19c46e6836b23ca0dec1b984f316122abc34a913b0636139c411883710354806049920095cf480c1e58ae7018a1b0c045920b1e1e484c16782f305d239a4753806b241d484e04583cb018a0f241a1835f1cd201ac0fb82d904821d6c3758771242a3a9c90982fca417022c90183cb15ce03148f8920b07920d0c1af8e6900d607dc16c82410ebe1bcc39280d1242648561ef8e1aa427039c1e580711d4e47dc07580ef1e1235c469f808f009e039426f80b4a41747c436180db01c60b3c17982e923fe39a47538ded00d647f42a891f701d6482c7805211893a1212901d20315cd482e2428f09093a35c2573c0c50d8637345738f0f24220f1407182ef0b423a0c28f91e5a416042c08991e4a4232b9c7878dcd00d2031436183cb241a0b3c17482ef1d4e3a0c045920fa3ee386c8a88f08a41b0f241bb8ec4a41701a41e183c506860b3c17981711cd2482639b81f70482481e37c876295cf161c2be8a5b15ee19ec33885390c6a2b9a902c76301a21be439452038f160f0a8ffc6c323fd480617782a2818b386c0628ded03a6373476291e386ae0f6c1e140c59c36031405f86c3012206840d981a7036a36946b8804301361c5c37787731c36032c05f91e3078a0f2c1ef82fd1d4d47d604891fe8193032c06491eb83ee09028f1c6c301b6038c9008f0f0b3a16c470d4a5b8d86478c1e183cb23d247d406d80e3059e0bcc17482ef1cd23a9c741806b03ee022c8f580bf05fa1dc43758767052e4804787859d240637b40c781871c36078c52d52038d8606840f18e1aa4031b0c0ed81d71b9a37b48ffc11f034947ae1e586c30cf219a470d91f71e12454478791f123fa03ac0778d711a7e47ac05a84a10c4e17a28fec2fd23f703443b891f9905e1c828fbc0f305fa1dc4375872101a212cc77b51f5a3c60f228f9c057016147c625f8ef6a3df037c1e451e981ae0f228f1d1e30d8a19c4334862506f61b028f1d1e323d22c128f6c3fd078947ae33c866900a601542f751e9874218448a18b06a3cf44fc35a51e38cf219a42f486c311862bfc57784330852478c56e51e5a3be37b28f1c48708d63c028f0c23122f9477e36191dd812206928a1c69122851e2e1ab8ec48e0b1c143c551a9871a0ccc104d1a90f19081e10382090d09476e28791d98fba1ae4381c7031055475e34891d30e0f1c1c41a51d58fba0c6c38187810665474e34886dea347468c3c651d18666473e41291cd90661df28e5c8250d71471634691c48e0f1c1c41186b8a39313b428751c7873a1b5a8e2c3230679470e071859ea38304ac19951bf906a1c1c3bd8332a37b1dfc2d351bb8cc60cca8dcc6910d7146de1008036a36b1c1c3d051b38b4e13b440087db0a1d1e9e3d383cea3631a7436f51af879e0d2c8d6c7a10f0b20dc3c2477f8fb220cc3ff47018efe0f3c38087a4a35720d48d4c8370ef5469e18c8332a34b05a41a547db90521f6a39fc7030e7d1f9e3eb88370fcd468e41b8822a3431c043c4834aa33f1f5c3f0c8370fc146768cc8684a33720a43bf5199806200cc2ec51978d4646560b4852aa32719e43359148a3230bb4150518f8aee10f4252518d8d6a462e2d29189904e20a440051878d1217a28c2c4ed0a19460e04981ff23030bbc150517f8ae207a28bec68d06fa0e5419d517b98d231d43098c6c8003001c00082d3048645e618091778eb645d64178770a2e70e5c36b517181b207a28b7c7bb22db205439a420381ba038401b42018402080c342516b81fa079a8b4c4cf01c9142608e8508a2cf131c2cc516581fa07a28b1c54f22a245528b0c11702a9457e2b984ac83db03540f6515d82060c528adc44722b313548abc7b5105e1f322e0c2eb0cb516e62e085b90dad455669985511a71454e34682310be1453e04a8407229d45462d984c70b39453e24d84c50901453611c8227006d452e2bd839f0dad45261cc91478af61b5a8a2c5730dad139e2e4866489c3138427380e4a2871adc8a0c6dd227f208c89ec837106944ee34a86b8a2731a5c35c513789fa13fc01b5135a26a18e41188b5aa26b08b41188aaca2670c741d1838aa26308141768256a25f15fc896c4f30aa5) (ReplayFast.packedGroup 6 0x39dc73a818f080203442248725255f20843dc52ad85de39c2946d1ff078a0f241e5834306061dc437587210eb60344123928ca5570af415152a988be4a7a953c7630ff21ef294fd29d0ce219e430782d70dea4a7c747875b0dd61dc4952ccf318220a4c180529f81160b5c72f8dd31cc212dc0eb8cf318220344149872924b20c0294ec06b00da395a37ac08b05ae1b0c37a84b719e6331c608829306021dc437587210eb60344747928d831e374a37ac6c31cbe3bac74784c10de902f691b80c5017a02ea37ac7630df21ef4224844d080a147c77c84cb0b4102f607980bd011e0b5c92386f508be39ec72f82ef2503090c93fc1f1054d49e670991e31d79491e05e82d70dea3a3c6fa91e31c993a3e0fb82428deb03cc06180bd0ec61be43de86f51c16478c75846f58892100422f84591db902ee91b80c51c9201ac170928b24f2491c37a929d1cda07dc05d928904861d8c37c87bd1d26112420084591d1d11d620284488177392494e8e6d03ee47fc6ec80e701760b8403586c31a4203c46fd8e9b23c645441408e9f00b211d4377875d251911d6047928b0ed21f0c94092111d2e18c42a8829908ea0aa424580b4a423023c36192108deb491c07380bf24f2031491b8e4905c201ac6da929d1cda07dc94f8d211bf648bc93f8dd90482044c3b086f50e6a05ac0be8e871b120f6c951c1bb03cd4a7e91b80c524f24a747438e491cda07dc94582e100d61b2433c867104fe09cc3038ea3058a17dc121875f0de6204c57e864d25330a4c60852958d921b1433e867106d60ff41e1527d880a149c2275247a4f2023c91b8e49018a4a6494e8e6d253e038c93e9247252949f60fb82e100d649f494652a18aa2332a93ed1ff1bb24a2c170806b0ebe1bcc39280d103ae37ec93e8e9ea53f48dc72480c524f24a7473681f7011e4a6494582e100d61b0c33e86790ce20f141e48377068647bc8f6836b048203948ff875f1bb21bcc39280d103ae3a7c265860f1d263a5c2ff8631181e063c662529d811e4a2c72482e100d60bbc15182bd078a0f241538377068607c4140828304821d8c37c845b0f7a3a3c7498401253717fc22452998112022c6ec8e6d23be0bbc94bc031054d4a5694582e100d6034439286f30ebe4a4c93f8dfaa52701ac12091eb03e239b417782a6a4ff0d0c93f83c2a48f491c948d22f1bf54a3e0f1859ca51b090c944c5ff1d2549e693c83c31bf649fe1ed8e86a4f348dc062927f1d36392491292011cda07dc170806b068609043af86f30e4a49e49448dfaa517130474952899aae021c36191511d3e130c06880e9250f117c6905285820a4a0e2de81eea503130c2628e971d2618c4202855108ed49e6361927923fe37640eb8e9f22a237ea93fce49244a480473681f705c201ac1a182410ebe1bcc3928d57010e03b425b80d124f247fc6ec81d71d3e49fc6fd51ff812247fa93fc087096e1d7437787c324fa132c74b8e930c6212442028472a4fb1b0c93dc5b10b3949e633e867106d636d41bb81db078a37ec74f80d724e716c40f75237818a0bcc91b922524e60f141e4837704aa3a1c6ad82ad24eb2bf493a8afea4ef292c52a8643149949d63218b06a49f022c15680eb249d49ce91b922524020bcc7388355079149c6085811323be3752937c077000a05aa936c0f3096e47f2935c71724d320c43b95267812a1314072524196e62af41498bc2a46f48dc12d9240a4b7496c068526590421cca931cc53189a190c62552618a4e36e292fc73324bb2084392525b8e4e49468b6816aa4830bcc8f69237011e48d403980c50d921b141e283c901ca0f2c1fe835f245e49041549250a4b31be43bb5251895e1b0c92880bf0196491492382fd0ee21bac4089257099649640e98dc30c6230540c78ccaa4b337946f186310c9a097c2fa8deaa4af49546f481db1b4d49560e981d71b8d49469288e86a4a700242245251a49612bc92780ef0d86097412f82551a1e34bc9248d3d098a458c2fa8cc6a49f0b5c8fe806900da3702926c6311b85492e044808b1ba9492607980ef1a6d49060fe8059011e1b2433e867b0cf219a405a91f3067a04a411d820304be10b42f4523785e6023c91a8073018a1b24362867d0cf60b1491b83c507920f2c1aa835f23da0ff4072922f23e604a49208e711b723a1c6ee82dd03a60224257808f0cf619e403491fd01e603bc75c8d25009e131405a820309421042921d243248a0aac923cdd903a636d2922cdd503a636c2921cdad03a63742920ce87248238aa8f9c08f037647ca920c2ab1ce148fe417872ea47b01dc06891f9a3f21c2291dc52702e148e640a8748a46f0bcc12683c8a3db1b2436280f723d948d610282a6a4670f641aa83c2a4630d0c1e5922a94b745dc17e40c5818a296c753922d85d20c341e24a5b94b6031436482fb058a0bbc70d91e51d894876169806b01a247f439283cb0de60f0c3af8343048148568f583cb06860f0a3c5c78b0eb52abe0e9816a94b7296c1a19215018a0b04753922d1a7e03bc0338e1b057a3a0c168921d155e0f140f382f3037639a46d291eb007a1d6c375870900ee3b140be83571b9948be0da920a94b7386c52d83c2a45b09cc762522b85fa45dc1205229905e1d6a913c8310e894856062922505d20f140629215244b1b24911c2c9059a024c177921ea43b)) (q (ReplayFast.packedGroup 6 0x2ec16b923725ca074c90a82ab055a4ba497582751ba248bc6a652eb8cf219c43038cf30bee35bc9178deaa5d34b9c13a8df0a42b07dc03582990ece1da437586ef0ee21d7490a82fca5cf19e433886072592385a972c06b05ae034439087250dd61bcc3b8875f23d60d0c1e192e387960c0a96fc331248b473c35b4c6d98da48046fb80c5017602f404684bd0dfe1df496d8c6d25c64b7c900927100d60b5c91b86790ce247941ed80d701c60f0c1a181e7034e491491781b31aa636141598e2304ea09cc3038e811a3a17dc0be8a4aa48b023436192451baa034439187250dde1bcc3a28733032a05c42a8851f0b4239f2971d20101ce03cc07780eb1bee39ec68e8d5307b6013c04780b509c607ba96fd20125c6491496f8df6a5c701ac970c2d723f54b7e90091df0232361490581a705ae48bc6a992cd8086026c966871698db1df437f806b018a12f404680bd01760b5c36482a9244a31b416282731a3a03bc8fd9245245e37da636d225011e0aa496d877d0dfe031425e808d017a02ec91b86c30cf219c417782a705fe00c40f891df25ba48740778dcf1a2609fc3038e170bee331c8f18cf308d602bc63652dd83a6373a96dc77d0dfe031405e80bb246e4b6c6d882ef05fe36aa96dc08d05ae18c40fb8dcb04fe09d46868dad01de0aac14c92d78ed24b3693483009b9719e433886071b964b262fb8cf28efb02f46dc9237017a4a5417f80e30ce219f41b583c32592074c0ed86c31bba1df475e52c9a46e02f494a82ff05de036c338867d06d60f0c1e591e90dfe031425e808d01760b5c3618e71249e356c9178ddd02264b248a88ebd0aa24b34077845f1a494b360fb806b243a034415482ab0e4638ac37780590e8a02c40d38194a593031491b80bd252a0bfc1778e710c621bfc25e808d01760b5c75c80f325994a3e1558d4c8dff48dc37f8e4ca3a300f403b49eb8d86074c0ed8dd31cc21df6947920a8dff031491b80bb017a4b2472286311b5e1b241d08df507b60f0c1bd83730dfe184413f82751a360b1470f82ab16062c0456389eb15561a440be831b23a21ada37fc6790ce219a43038e6519e6305467d8b5b24c6184c18d83cf19d21e8c2f586ff04221df419852c985de37d417fc67d0ce247941b583c8817b48dc06280bd05fe0bbc1e483571d6217fc72652a19cb617fc77342ff817a47fc06280bb05ae48dc92592c925424b2c17f8e5b253a395c26092d515e6190c96b526ba4d6027a96cc8310e2d4b5e3618cd1183a0a4c0c791fba3f60c02579d23701764b540628e570bea2bcc73252d581e603ac967ce5f24223542579c0c5246e1b0c72b84c1253a02ec16b8af306021dc437592cf19952bce1558e1f04ea393217fc0c5246e47fc05e92a125964b2492582fe8c8b09d475a42ff818a17fc0fb806b01760b5c77392d505fe03142ff80bb0d86191432192d9242248946b28af3159a03ac96b52d981761b0c7758cd1183a03cc96bc18f24394b5606285ff0bee3bcc05d82d705560ab47198d6504ee48447759249096e4b34321829318394b360fb806b0d86332c60a92cd031e1bac06887710e4a0c0c37983cb0ebe0f0c969c34323d54a868ff80bd246e031495092cb9ba617fc6f152a1818a4b2431884bd23fe492c05e80bb05ae48dc96592a11cc24a7472b85f5080a399415792d106021dc437587c1259e11da968c6c301e637d48a88e5ea5431b0c95052cf8e421d9c14c829b03ea063c70f80d104ee03bc68d52cb818a4b248ff924b01760abc96552cd8e421d9c068818f05394b2e0fb806b0c620b5c17fc2990ece1da437586ef0ee21d748f5834307860f2c17f52c9817a031491b8e450bfe39da963c0fb258b016405852c3811601ac0fb8e8f25830a643ae92bd90621da292ed25d0ebd4aee0f183fca56b01ac7475299a53233ca8bcce5b1a663a3c0779178a5531c844178714a53f03ac1598300a51b023c02780b0a3c71b0c6638c1103162a7a8b1c04f00a2073a05ed237253a19c433c860f23fe031405d82d70d921b1c36180bd244a480492591631aa6375473b80eb0982331c608818b251a2a7c95691e30399491e01d925300f6090c38480170dd61ed42245163a3fe02f491292370ce219e430780c501760b5c8b192a9248e0ab457e5247a53a35446b28d051d1e1304929516381de03ac9238d04817b48dc33886790c1e47fc05d80c5017a4ad492592bb22c6492494f5163a2c648462629210a2c70b5c36192bf257a03bc6898d0f1a66458c3188cc4a57f12f42608ee6a57b4a7436192bd1cae378c7738e8f0c621d7c6078cc50de6063c95b52bda57a3a3c3b192530df234cc3de8474a57b1b0c6e98e5b0c6210146078cc50892063c37ec7bf01a21bf439552538eb61d8c37586f90e121ef492952bba46e4ad4047929d0ce219e430791ff018a02ec16b8e451cee347426080ef256603ec95d80e3242239e420284490f6a1ef437586f90e121d8c03d800704854aee8ff8dd5249601c41e480e50686131c1238e7d0ebe075c95cc6f3256f1c9406852b5811e0bbc15183c9057a0d5c14052b3a4920b5c361924b1baa39dc68e84c1198e30440c792b181a21c8439286eb0de61c243dc9253a4a601ea05ed237253a19c433c860f23fe031405d82d70d8602f495489b319e6331c6088cf70c8e116494682ef1baa) (q (ReplayFast.packedGroup 6 0x3a2a03bc6c3260a377c04891ff1b76380c0d2922f0232357c6c880e902fa4c1c03380770e121c2c41788310eb61cb48f58e510282357c15882ad1c5a0964745414181221b0c0d18d910282069c0d041a381221b0c0d1530781221b0c01d803d1abe36440d1c119036e068a982d30101760f146ee930386ee0df458c40bba6021b2436386c301224ab40d0927115f60f1405d809703a2483c743530185ee4bfe17480bc81774ab436486690cfa02ec1ec833d16b502ee36486c50176355c17b922f25fb2bec1fe5271a3fe19f433882fb017a0bdc57d83c924e20daa97dc31d07620e328f9c0f723e54be60be8d7b245e350a97bc2f725eb132432c4835906e20d48e952f38e5a20c438552f19baa18c46f25155a2aa343a2c5c4af099a1324267858b23fa03cc7818ef90aa2379a2c5c18f0b1637a2974c4cf0cb14a6617d80bd05ee0f24900929925ce0bec05e82f723de19f4338834306d60f141e591ff24964bb494e92e901ce030c07580f325e2196406e84cd0992133c9248e5f1ad2379c7818ef91dd647ac02780b5080a15443b1848b0ff21f2423852f19aa639ec04792ef89920392976c2d105a63912974d1ff05fa1dd4410875f253a492c974824725d717cc32a52e9a53a374c32c84af099e47f40eb8e60a5cf0bec05e82f7079249c612a8654a47701a473e8e7724e2076c91d52e5880a006296ec4bf1cad4b561ab83c8a59303d494652ad8232477a94cd299254b0bdc57d529580e24a5294cc2fb01794a561ab8174a51f4b746d55251a4a201ac393876101a2192c124521381a2484c3b449eb93d64a3c6a9521d81260bbc15182a7055207c490e52758d86121496d848b00760272927c1f70bfe09228e8c0d122f349748f54e2390421d7a6d6cdb11b0a3474636c17d02d52bce07780eb1a0927ae15982ad1c451c36410870c8df301ac8e846f38c62396a157c06901a2497c0b842098d862bca05ed237018a1b0c05d82d7017a0abc1048e5b1b5e4b5404a80691cae130437c8dad1c8a022c4f583c3068637d48f280e3091200cc8ef8dd303a6044c06887250de61ccc0b88af38a3e149c2d08e6093d7082491b82af1cb6031405d80bd0df20f6c6fa46f99cae13046d7806925aa0b5c33e867106d64a541e182ff0796038c17789eb1c8a022c377c0d10e421bae37587710605082605e80c501760b5c91b86c30cfa19c4035820906d64a541e182ff01b6038c17786ef091200cc1ff91df15e637046d884c10bfe3a3c3b186f90f7a1122579d24b079601ac16b8e711d6237740fb84c10bfe074c121924f0ebe356c37992110e4a3ae43bec0f301a11bbe10482af1d69082603586ef055e02f406280bb05ae48dc33c86710efa09d4139860704123bfc2fb8e0d23ca0bbc73c929922f108261398275042201ac16b86c3074231b46e58af315fa08a467b89b3198e30445ac864723f60c6c0c7833104120e32921c8370f192bce6e58dad18da0b5c5794dcb8bee17fc7794af380d633dc52592990c8e347473b8db102fa37dc6c2924723ca0f6c6a980d725451df615780bd017648dc06286c90cf219c43be860715e638fc6d685f7058a388c94c8afc95e719e433485eb050a1b245798dad058a025493a82ab056639dc6a98e810bfe03d40278ce5016a179c24f8e749b5b0bbc57dd2eb07892bce36492a115e62bf416282ef05fe3832579c2a90556480473c477d84fe1bbc06292370cf219c4307877d1c6617fc313863519c91df606280bb055e01ac16b923703e62bcc69992a1257e3b9c077877c95e7031405d80bd15e648dc33886790c1e2bec2ff86c91c16479417782c51cee0aac93a4afb817631b404a81f3246e19c433c860f00d6031416b86c70d86090c3ad86eb0e122bec697803f00ee05f47058d9723ca0f6c06b80e303ce07bc2448485037616f420384ac98db03bc07592492422341257dc0c509821d6c375877124a6031405d82d706024a9415492011a392bce03582d71b5a34346e081f301de13042ff877da4a6090a377c0bd018a02ec16b92370cfa19c495683c306d64b9c3778daf1b9609d46e08dad0bfe0aac96146efa46e02ec05e82af255a4b9c146808b0ce219f41e1836b0686031436486c30cf201a497680950c1e1bbc636877d04ea47941628e1f01c60aac2448afb00662bcc8ef8dd28ddf48dc3388679018a02ec95683c3068619f405e836b25ce01a4307828d01160b5c0fb91eb0eba1bbc3b4829905560ab4964877d04fe09d46a68e331a2e48bc26080ef24864b92964d2c925d23bca976c08b05ae19e43388e5b03ee47ac3ae86ef0ed20a641558e3504ea181c9648efea5cf4b9c03483c30686031416b83c505de391473b84c10bfe091c3af86f310261932973cdb105de0f12956d2e7017a48dc33e867125da0dac95683c8a5db0ddc1ed83c905de37da975c37707914b9e91b92e7018a393433886790c1e3ac4974c5ff19e54b9e91b80c50cf219c41ed877d0c0e4b9c63652db8d8602542428d65093a3baa636ce651cae17d4679477da46e37d405d827f0dfe022c06282d7246e485415592e88dff03bc68942af817648dc06286ff0efa31b431892db01de0abc1ed92e704fe344a157c6ff18da07dc062863100d6023405d82d707860d0c8f5875d0dde1da41578298a5b70314636863125b61df437f84bd011a) (ReplayFast.packedGroup 6 0x271e5638b03074e2b424a1c06b1baa492c0fb92c123d50e9605d8afb00ee250c1d28dd29287377c49486c90d8a48d44e18943158e2c0c1d38ad106ee0fd24a1c6c91285270e6ef86c90b16250e162825b1bb924ae6278bd48b1746d456343a580ee2bec49480bb0d921b1411e83a507960fd41fc83770706162a494c6c90126023c16488be8b1701ac57d8dd90176377c16a80770d8624a44958905178e241c5d492150eb620bc3b882fd01ce03cc0728de70b1645446f686d91bd124ae4948afb1bb202ec6ef82d500ee1b241d883451606270c67f8da702ea00c41538dd5058a4b0c13a822d1bd6184c676492995f6376405d8ddf05aa01dc3648ac712522dc460b83451b4e05d401882a71baa0b149618275045a37ac3098c08874b374c0358afb1bb202ec6ef82d500ee1b243618dcf074a30645fe8ac7125a24ac5ea83ab16e248546ee87630ebe0dcc3fc88211642281c37b876b05363754153803503e207fc16680f703ce06ec0578d77090e2f7c09b812f1bca11a400c43a59b9e02ec8f680711ba62bec6ec8ddf00ee0e9407380f301d607bc6f38d49011e13821d2cc4f068601ac16a8943074e0e944e392150ec61fe43949225138a0342912c4af01ca19640828ded096e379a90ac06b2429250e035894305fa1dd4410875f242b47ac120927f1ba947b66e98ddf0cfa19c46d3836f068a313c5b840bba6020f1457d8077017637649738dd305a601ac94c9225011e02f498083cb254a47bc8f683c901ca0d0c26684c91bca379c04680f3242a0bf46ea8775054e20840f8875f04812f1612d82c496330f646ee4afb80ee2c6403b8afb16574c041e24afb982a2bec6ef8bc5074e33f257dcc150cfa19c48ff8afb04c20dbc5958c4f061a46d658183b11575313e62783a307623142627cbc7074e2dfa595c6790cd22bec136827b0bd647fc33e867104c20dbc7168ed3178a2cac2f28bb49657305417d831d16560e325e2cb1918992cae1e691b50f192c661868afe95f747fc60a867d0ce20da457d830d16062c6455d4afb8cfa19c41b48c1515f62dfc6288b1987623aaa57dc67d0ce20da460a8eab074e0e8c5e347a187562dc2375d1cf066101de03b8c1486430a743b588210ebe0c7e74781418be6194a05dd30124e22bec74340778cfa19c4190878d106e1dec03b930102820c7c8ff86eb06d6095405d8655017902ee334867904b209942f580bb0e5a084c674431f82823772147c69b0b0a1b7a0a0c07726022bea03bc141063e0c843c688370f4201dc745828f04da38b41e69314851f0c7c755407782820c7c6ef91ff1b760aa41c38e73051e0c843c688370ef60aac1568d5f0346364408680770e5b0c6c1984141863e0c843c688370ef60aa41a1831d0e5a1bac1c38e7302823944755825b04c238b41558e8a82830d0c37582a9070e39cc0a082b11abe48bc70147c99d9612f476b438781220e1a0a0ceab01220aa4716833104e609b46948e8b0282357c1568e7303fe0a920a0c0ef260e47fc6dd81a31b2204340be86f925e60502396c343063e377c375d30107910c7e987831e870f0a9401891de863f0e1c1d083210f1a20dc411877b05521b2433e86710d8a0c7c39683a70f921bac04891ff06d22dfc1fa830b054639c2375c2a91baa1bac0498b188e5b0e1c1d082a9138e1cb48ff8dd50dd62c660f882a48f9319a433c87c906ee0dec1b98c51189e2cac34886b70662184410885eb26251f263348679178e2dfc981838306622f1410882130d221adc5da86110bd50c7e1c383a10cfa19c418f87c8864319f4338832107420e1c1c8831f063a1f2618d86eb23fe1cb41d387c91632096c981836f16fd2c668ff80910d9219a4361867d0ce20da458c833d023206923e4c67d0ce21f24981917d06d22c623e4c6c90cd219f45958b7f06e60cea375c2a90d86375404982a50546008401a81ff040a035c07182cf05ca0bc42448dd11ba637646f68de5056601ac120808d097a35243b180b50ff2122c39487c908e6100c6f084a11bce03cc06883b519f90e1e1478387262233f41d393171bba4c1412d826d1a1e374c6ec806701de47ac375875aa633010403d53179ba20aac6ec8ddd262b19a433c827b0bd64c4c5bf8bb504264c0a989c37706e62cac1098c42a6230e1c1d082a90d9219a433c86c506860ec41d189c7138631449888ddd04b609d4136837d1ba637641fc8b5d14a20d141568da71a9205d407b805923e600c405a8d77047604ec2f4843d19194c46334867d0cf237448be82ab16ba37641098ced0bd609ec6ee4387870e4c3e1d88cfca61308441c1837d19fe2d7419892418f061eac4169138870f47fc1c383a10cfa19c439683a726120844920825b06de2dfc9818383178a0cc4348930aa48347fc154867d0ce24902984d1ff055219f4338930924830da492053098cfa4c241b9917d16fd4c268ff872d0d9219a433c86c526122c645bf8383178a1a4498682ab04260ac45da85eb04f60fe49178d56a61b0cc4985c7830f5620b435c53098cd219f433c867106de0ddc13485eb0c7a310a396c6690cfa19e43388bc706d20dbc12d82690bd618f46764321871a0e3c190831d06360a3c03bc0770e5a02ec6878ddd260b09e41398dd905563742396c2a91bbe34a43968d5f01ea4a340da8e028e5b0ac41568e2d04de)))) (q (q (ReplayFast.packedGroup 6 0xbdc32c53a3a5aa3ad29cdc55107124e6c73b939f1dcd4e8607d82cca73f024c17882a7006a1b0c2668488a73b17cc902539b871215440c5818f0112019c36184bf27264e3c269810509924e5c73c9381012a1214074803b01ca122c04e82cf24294e3e25f855101121b1c361938d012a13342428489091600d41ff8407095a4e3c07b939101ca0bc473d538d80ce39e477c809314420bc4078938ca7274e4c9cb8df6a7330b3c32c539789924e561788658a727154436386c31c1a025426684850912122c01a83ff080e12b404b938f27224e0417882a6a723022490cc0f124314e3e16782d501ca0a9c07c8e6ca71b0a9c72d81ff05be4e2e71a933181a200fc99853899e1e149c6e653878cf619c429c86c31ce636c473e8e830a4e1b6464d53859ad6484478153839ae2484478453479d9e3b346af8551268d4e0673e8d531cf615449088e78a6ff373476b811326fb0e240cc537ba46639c29bcc067001201e29bbd1751ce14dd639580d0a6e70e249a7c631269a4d3a9b8cdc70aa2370a378c8210de14dbe97c8e7305ba3b5a9b6c48926ae101c76349c5a4961b0c9b68c030332044c4e2536da5520e246d88e7d0db2149c2c9536b891612129b4c17d00f14d9e24584d4a6cb05f40b6535980ce4d629b1c067007201ea9b0c67b0afa19c429c86c318062fd42a8935f8a4e370a9aec07725e237b29adc63108ed4be616d92f8a6b303449abc721105e1c240339318a6ab122473c5353a4663af29a8c70d0fa14d3e14d863f08e54d3616d8389002a005c0cc846f05394ac603392b0a697149c15752bfa57e3bdc25c8f00a6931c840685347a4223b2a9a2c00700f54d0e98782d51ce54d060fb9204a67f12fc6f1533d897e3b2299dd33b05c20b8c728533b9cd20b7c76b53399c824cde01f807aa66b1ee4224533381a24cc6390882f0e1201ea997c6c31ce639e436c855119914cb62ff8e8ea6571b641c4862d183148169028242a65319e4338860f181d4c9e2608e0aa64b18c47395323801201ea40ec833103a199261cc1f707120aa414b4bad8d862eb41d183ab18052dee3618b7b18720ec45e8532187120ee298fc70d0ee94c76033807ea637147c2d1859aa62f17cc32e53159d060ae47205313811637da988c06724794c3e16d82d11d15270e03389c2a61318c477d5305807600f46a881a31b014c0e033804100f14be61718e829177019c93787f90ec609040098007117549be03387110e6e49ba8f8c4c323e1497692e8246975b1b0c5d683a716d54bce74583451b694b9e17483c8a58b1ca414b876f8ff21dba90fce271cda024c90f52a9a55237b215cc1ff05714b06038853502ed4aa61c48e82a42f075404492168f6320843d852a583fe0b2294cc2e51c8949b63cf87bea46b023c15d82a2a44b0bac32c52178772064c3ce87f90e95485695480d0a3f31c8c06851ed8712034490b8192a36b39b41c48e8aa2eb024c5104d7794a20f4a15cc09305720a92676cbbd076233da658c6790ce2182a627c06701d2313a646c17d1b19313e04d8079182f1c3438c4c0587120a5a5e2c4f30afe15525d4c57f19ad2d7617483c49673022c14b4b2185ca0a9a581c51b08c91e3e419878e83431b2404886c303421b1c8ef811903a2025c8ff92f91b552bee3ea871f8f3e1c7a568c76f0ff21c72544c08f01f20b049624a65a41e3762528c8270f49288610282ed054d27de4ef89f7167204d453249df93be04cc09d8a8893bf288409e89de938f1fe437b49c59b8e1b646e649c3a3f201e24a1c4ef23b51c0e38187dc928346242d3492b8d221ada3f4c8330fd1209e414882692531ca406847e59bbe47fc6dd47d99b721dce8ff8ddc8b171f94402883c874b20cc3ec40bb86360cca03bc07715f602ec1d2858b0ee6380a3d0c27f1da51dce494858b1d161b0c0d281a1245e00c408c81a71abe364404380eb0086026c38b8715106220bc3b987670f420a9c16783008f43357c0438e8b1ce60b4414c81f703ea3944716825b1d551e3674586c90d861b141e583f9034a068491780310232069c6af8d91010e03ac021809b0e2e20c43b982fd059e0b441538e728b1747fc49486c90d8619e433886c50f1a1e842c5892b07ea0fe41c1837d034a0684917803103c60b2416682a704b609d411680e305e2181c2ce894112862d745e3831b2611250e4a083b1178525063618c1917fa305c6028c09181e16043098f0c8f4324a4364867d0ce20dbc1b48251246a096c1bb82c5138d1e3649486c90cfa19c41e589c70e760dbc1b48251246a2f121d2c0bb1bbe25041d2873b8796313c3d08c18874b01dc05d8ddf1282162c57d8dd905aa1b24362892b07ea0e946ea924b13860b146e9827303ee343c14c80ef075f1d9c8ba82fc874b1b143648afb0176377c4a0892b07f20fd41be83a51bb20b5403b86c3051a0bb41788dd31bda01ac60a8943138a2d745288bc706360ebc1a2839124da1e346f3883722a21cec6f484c323fa03bc0c0494385aa1b0c1d883b50db2241c6f4926d22a2379a4a0c3a501ae2bec6ec80bb1bbe0b5403b867d0ce20d0c1288dd306ce01ac1bb837b06e6250c14682f11b9e37b46ec82d50d8607bc60a8ad118a20ed436c8de922a2379c4a0926c95a30e9c5ae8a5119fe0c6c1c8878d106e1dec4118333227604ec658853b1919) (q (ReplayFast.packedGroup 6 0x3a0c36c8cfd278318dc26b539b812a039c07780e901e24e04153802901ca131474d92351ad1064601283a126761b0c0c6809523e2075c044806701a21c84417871503221b648ad82a3054e00d4243939b2777062c60e53a18076027a9cdc48b0552019c0688721105e1c54050938b015e2a929c5cd511aca4a0e2ff92b0a2b71b6401291f10112075c1d0933b00ce034439487f9102e39dc722864f8bfe19420c8c09501121b0c74182a3054e0aa401a81ff090e3904245915b007e027c6b8418d8aa206449e185510c9e39e4012818c9dbf147c0bd464f804a47c404481d703220b3c033855105ca3a5c077864e9277034439487f9102e19420c8c191004a154478091f103ae02240338edf1cf20b74941893b1d964cac06887230e4a20c441087690ebe4eec9c5532b81de4e6c706493b9cf20e2436c893b12724e840725283804a15447808edf1cf20b748f881d70112019c94180d101de383474b920f26563b2a9dfc3eb1d694a0e01285511e023b7c73c82dd03221c94410875f07763b2c1e4834306424eec72d43bb8e4e20543cd80d91e020b740eb83890db20eec1e592831c194ef678086790ce24f0276fc0250aa23c048f881d701123b7c07780e91d2e48d46b34191804a15449de93bf1cf206449e1d3011d954f0630792a118254efe8f8808903ae3be40788067059e193e06887290ff2205c78082ef05ca3b2c74b86d90c9e18e48fd53bd8aa23be407880251e0247c40eb808900ce3b7c73c82dd01a21c8c392883110421da43af938b031a3b2c9ddd2372773483c70653b78db230729c5c2dd1cb64e2c76583c906860c829c5ce5b03ee0b7404483892433486414b4edf80ce024c51082a71cb607fc170938a8643019c8f541918aa206369958f00804b022403386c3004a06440c68095099a4e7c2448eef1cfa101c76f804106423c0c9088d6b01d24e9c16782eb05ea3a7c73082ad03ee0a5c03d93ad8e1a1daa190c08900ce03c42598659059e0bdc76781d5266506360c880250112019c77d818d09924eb416782eb05ea0bdc1788e9f1cc23b3c73e80ef03ee07549db846d06414ede264936180ce4d829d6d2f503194ea607784b9256106360c88efb0112019c78180f10962063407182cf05ea0bdc1788e611d9e39f40fb81d526c106360c6865888eb12c40338474a66b019c224418d83223bec78180dd1dde10149d68ecf031a39f499a93a924a94ed68f592eb24a54cd60c88efb080a12c403393351df612c4078808900ce1ee4410872501a20b449d9ce9f23a3483c709418d87920d0c1e28f0301e202240338a21054e39840f881ff1c7600fc03d8709105e1ba400c818d23a14eb60c88eef080a037425880f10112019c0ea8bef1cfa0b6c9c9c0d10e4a20843dc9335a5d611225f7c06714420a9c73081ff05be4cc471d41918322134c5f782f105ea0bac16780e301b615440eb802501121b0c9d6921109120ffc9d793b100ce194c2f993352726395a99ac067097e4ae499a53b181de03a46ab533580ce4cd29d7c1d70112019c9c08e7701d200ec25f9332a75b0bc417a82eb059e038c0338e791d2e396c0779392a74703bc25f85f925614e4e0fb86530be648142c48c1c83232fbc17b82cf01c6036c2a886c303223b247658ecd090a122424583ff272106465f782f505d60b3c07180db0aa2075c04486c303224e4c242848909160ffc0a093a2a7571f3426b53a383ae02249d18e9b1dd603bc25f92b0a747075c044806701e212d49c893411cad4e4e0338ef91cb603c425a81f726c3050490252198c720a725f7d2f50cb2009490c93930aa2075c04486c70ce21b1433d84af099a3b9c76593a31df20f2429c937126c203c41a181130a4e16041578bef05a2170c9cdd20f1d2d4e4e2a881d70cb2022406e84af099a3b2c77c8e79078a03c451082a31cb648741868e96a4334bd490c52e581260a9c014939aa4334e9c0c882db272615440eb80250112019c9b88ef9022603c425a80d10e421c8c41788310e121f343a287690326196477c80f101ba036499e92e5052d06462a881d701121b0c0c89219012a13340158488a7274bd49c953a1820a38329cdc6c901260a8c15380e503fe4e829c9c071004a486416d93a70cb202242a88ef901e2075c03384b501a21c9441087b90e4620c43b487450e4220bc3e6870900e2037406c8ee7267a0a5c9728193021600549c7c447268b147c0bb533d80ce4d12972c1a70d8e0aa497280b1016e016c25252e59df212d436384a91ace02645f1858109a948662a881d7011206449cf8e77271e4e4a0c8cef9096a4e32012c18f0322009490c82f725ca3b3a90cd2e51d9e384c8f28ebc804b062c0c7808900ce009490c84d327360b3c17582f705e24d1c739933d1d1603a401d82ad242a026a9aac02b01c9486601280890d8e1b0c9aa8095099a1214244848b07fe101c256809727360b3c17b934724323b229cdd3a726ab00942a88ecb05ee38348f28eb4804b15443618389273600a4012802b01be03841539354a7534b5475e51d19e06022425893a91cfa0b648e853a99e0612c40448093054648741868e9ea5cb02241c48e7d01262884178939f054e398477d81f103fe0b7c71d803f25ca4bd478152e580ce03c425880d10e4620c437692e51ddd4e9e2668658a7473b2c17b93a2a74b) (ReplayFast.packedGroup 6 0x1d7c9cd8e7725020bc498b528180ce395c73b809305e24a029cdc6c3099e168428f806724f24e462028446a6e716b473d52799cf24e5c9c64469899e48920c8c11301430d141574025804a02840c88eef08d24dcc9b38ecf127649e492a493b9e1e24ec16e84c10112019c0fb93858bfe48129b3d373011207541c49366a6e703a40789384a6cf3c3c16e8eef09824ac49abcc1d26a7190c60a5347890e4b3e24584d688d300940508f0f03223bbc2608095011239f45108e6105c217fc9a384691d9e07549675347814239f40c880ef27360b9474f52cfa5623bba0c8c02501423c3c33c86711df6064407780e91c263a7c6b5920f1d9e193c73e863107123bbc96786051e1a17d460752cf84f63af291ace611e1e19e43388eef23a3183c609c5ff181d193e17292348323028477d81910c9e3b3a49dce6126a648da327c0250142474405e446980ce024c51082ef2402398415383c9078a0aa417081f106860f2c120875b105e1dc417e93b2832300940508f0f097a022403381d505c6034439188310e8a1da43e1819122ea4dcc73e4191804a028478784bd0112075403382e301a21c8c41887691cc2064473e8631071207dc14e41918142009478784bd0112075403382e301a2064474f809305c647ec15482a503fe0ad471d419181261c8c41886ed0e4220bc38a80a10112019c172923505460a9c6b582a903e200ec0c6d3a1013611a40c4c18900310286012818d0142193c0c8893b01d203c49a382f322b648da49dc0a1004a063432781911cea0b7404a91f103ae022403386c301a21c84392882f10421c543e687b9182648dc7458ec9077a3b3449d93468f370ab43cd4c13804a47c4050818d0c9e06446098e74877b025403383bca4eb025403386c3259d304e17393550112075c16e8c131d9a48cc75c4c13a722019c0688721105e1f3439288210f7202541dec6c309b6135c2bf848b088e0ffc243419183ae02241c483bd05ce49d41de82e703210ef60398095077a039c07780e901e203949c184c50db23a6c60980f1012a01cc07380e5098a3bac0778e9b267317d41328f06982719e43388c1325ff099430243bd85b60ef40c8d3b703214b5627280e4a59f4cd422683ff0afe4a6e9b38486832347c416d806701a21c9441087b90e4220bc3e687151dee3a9c94d819118394a6e04a86c327063c2449dc2ad098a1e6e9b593a0877b4edc9aa91f100ce034439388150f361c9441087b90e4220bc3e6870900e63bdc7848191077a0d0c95885f304ae07f499c464f81420634012864f259e4a6c07780e901e24d1c174893aa53700940c680a10c9e4b3c04a86c301c612241ff82cf23e2075c044806701a21c9441087b925fe009473a80671d924a6c72852cf812a1b0c071848907fe0b3c33886790c1e0a348f881d70112019c1d0838905f24b5406880e901e24b6c9c186d9182617fc96752d5a76e1c9441087b90ce219e430791f100ce39a477b92d50b0e111a327c18d26ae193c07780e901e24d1c49d915ba6aa483c708464f814200949ab864f22b647c404481d71cea0b7403380d10e4a20843af932d017a39428adc0bd1d91193e01291f10112075c05093571cea0b7403380d10e4a20843af87b90e4220bc3e6818d26aa456c9e2808903ae0b7403380d10c9e205a9e2c191275f3b241e283d91d61456e9d78eea8c9f193c9c848179ca2456c1e2464f8e521fe440b82dd0c9d4eee1a183c8a6ab02543619354a75f0b740338e5f1d9a07dc2ff83c9068609229c8cec92717483c7055357804a063405081d701120e249db9356a703101c07c84aca6af4d5c07480f127054d5e73481f705b619c436186790c1e02548f8806701a21c843918725105e20c441087090f9a1da43dc829726ae3a9c98c82ad080e35c424f8486a6af1b0c77b809523e24b540c88f0926ab13140839355091106460338190a5ab304c95cc5f91e2609ec7624191812a1b0c2c38581088e13541ff848b090d028601280a1032245d473992371daf483c6fb4191804a028473a91f103ae02240c88ed7059e0bbc1728ec91ca23a2c2ff91e381de4ac276bc191004a028473a818d27363b5c99d82d705c20f14724915b87b2393276bc6c3012a0a9c01a84870916122426282a3055219c433c860f23e2075c044806701a21c8441787150f9a4e849c5849f015e4d5c2c091e309b2397c2ff8eea9ceb031476b41918142063401291f103ae02240338e831c8a39cc1708e7527364ae40c84e75804a3a0c72282e11cee063404a86c301c61214244848b07fe4e449d741918e660f241a1923b1b624b5473840a1831a025401291f103ae022403386c30322038c1678489080e02848ba82e71cea39b402080ef266502860c680950d8606440718489006a0b3c8ad82e5054a028493ac0ef01e224ee9d892111d35028615480250d86063404a8489080e12148f881d70112019c0688721105e1c2498c86d926ae134c9088c1d0112019c0688721105e1c5404a86c3090a122c0c580a124ea35442ff893aa6af1b1c25680af27762a9298cc06726323b928adc18d012a1b0c0c880e309120ffc242848b059e009473b8e832722456c07493808323063401291f103ae022403386c3273606448ba92f901a24f0c8a793571ce94f0e8ba8e7b23e202240eb806725f20344390882f0f9a))) (q (ReplayFast.packedGroup 6 0x19e433892250c1e1d9c8a88e0d1c3637d43188c128ecf3be478486310ecd4f8e3618dfb22a23a6a9eac6c3267245446fb864f1a954ce66b4864f1cf549ae741864f1ae1474614d80f101d203bc061802500ce131c26793831df23a6c6b484050c9e39ec1c486310ece191441887b726721122322c7450ed21f0c32247678cf219c48e88e5e8537009493582db07120a6c26593d527d61d9c9f193e7896e4f9a3b3c0950d8600942658489080e3b6c0448e5703ee0104033807b0e1220bc3b39218a7df18e414b53eba7aa009414d84cb24d6130425993eb27923b7604a86c30996122420383ff006600ac2ce85ad05b602240338e5f1dba07dc020807b0e1220bc374875b003247ac089834302ea37129f5c0950d860094265859d090a138c78453d58d86009414d84cb0b3a168c2d0851f012a122420383ff090a122c93582db03aa022403380d10e421c9441788210e2a1f343dc93d51db601049f58e5727da3a4c26a92db055a027a9f6c0950d861224203802b090a0b9c9aa80e501f2457a9f5c29b012a1b0c01284cb09120ffc2d0851f24d60b6c04481d500ce034439288210f724f549f4c1910a6a370214dc02505364f04773802505364f0425893e2a7cf4f2477b53e5a44a4afa9f1c6c327bd4f668a88e0aa7831b0c257859d097212cc9ec429ba4d60b6c0ea808900ce034439188310e8a1da43e1829b2782191477353c18536009499e8ef727924f029f0c2e70cb14f06012933d24d60b6c04481d51cae07dc9b08ef6a73b019c9ce419183aa02240c8533d899e3bda14dd26b05b602240ea806701a21c9441087b90e4620c41c480250d860a6c99e85a10a3e4f0422353d98b5a3be29e0c7690112005c316829ca67b49ac16d808903aa019c068872310621d143b487c305361914390882f0f9a1c241c48025098e3be499e93c105394f4e0339322a69f168c26d5341a5424d02322c38905b60754044934e85370094322829b1e024d8e26793c8853749ac16d808903aa019c068872510421ee439188310ed21d1401286c3269a4f6414d4645a6c649ac16d808903aa019c068872510421d7c39188310ed20e249e98e5b1d2e07dc14b8e8f055617e471a86451dfd4f4e93582db0112075403380d10e4a20843dc872310621da43a28721105e1f341c4828d07420094361934d27c24e0c9e985a105f2147c0a0844ea6c700949f182e705364ba4780429ba4d60b6c04481d500ce034439288210f721c8c41887690e8a1c8441787cd0e120e2401286c3269a4f4c98d8447091611ac248851f26c624b414d85a10552036426780b51ae14f8e01293e308d23c029f1d26b05b602240ea806701a21c9441087b90e4620c43b487450e4220bc3e68389004a1b0c9a693e127064f4c2ce82eb27354f8603386c32636111c235851f053a16840fb84cf1cd14f4e03386c3270616842ce851f089e17cc32e939b8b5a3c229c1c4c7099e3c2298dc0670d86111c98d84d4a4d7075401280890d864e6c04a84cb090a12242458035080e4f4c9eb939f054e0a9417282a927063bdc7498edb096e010496d926b27c14e0e26084b31dca4e0c98c8041182e027a9ebc0950d86132c2ce84851cee12cc2718e7aa7a71b0c26585a10a3e0254244840707fe00ac01a83a100ce4f4c510939f054e4cec17280d10e421c9441788210e121ee498c93d527c6395a9eac067088d4f4e36184cb012a12241ff80671cee4f5c3dc88210e4a034416793a725f14e6e012939b257e4f4c17181d5004a022403380d10e421c9441788210f9a1ee49ea91751cf239dc9eed17500ce1b0c20293d7098e39ec9edc4db2636111a9ebc0670d864f5a9ead3d305c6075401293d503124f6c0ea80891cae0b8c03380d127ba037c9f1c0930e4a20843af8721105e1dc417180671d264f8415482a5006207c41208343068a05d46e053e185c60c029efce0b22a23baa9eec09305460aa4390882f0ee20b8c1808e92a7b7024c171808903aa019c068872510421d7c3dc818d1cb64a84121824703e2005c1a18345054e113c6e180df1dbd0636044806701a21c9441087b90d8610140c68e3327b3038c9ebc5a10a3e111a99bc5ad1cbd38ce0498721105e1c2403382a703fe4cdc70f418d880a024c03380d10e4a20843dc86c30bfe113c28f85a101c60a9c0f892048313024c044806701a20b9415c864f05460a9c15481f103123b9c39188310dda1c8441787150112019c7198d65007e06320c4c08900ce034439188310dda1c84417871527ae00fc9c28e5b1aa210140c4538580ce4e129ebc72310621bb4390882f0e2a02240338e351a9a101401d81898312026a9eac2e30112075403380d10e4a20843dc8e791c8a39dc03386c3080a17fc22784750a3e39ec26385a0a7a700949cd8f01257e3a0c0498a2107424cec0ea808900ce03443908725105e208438487b925563bda9e8c51f055d4aae20292aaa79f131c9e6c5ad0b394aae04980670d86111c03d851f007600fc2d08d711c82038c95553cb8e4a20843af8e830126288473483a12676019c98a82e503e60a9c120802900620d0c1a281751b994e6e267939b27930bd432c539b88d24ecc9e2939aa78f0d1445d53c5a76e3b9c73b84b1272e3baa9dbc4b9096639e49cb8ef8a7670b5416f8e48a737133c0ea808900ce034439288210f72) (q (ReplayFast.packedGroup 6 0x2fec0858015022617fc22393451b993b6e04481d500ce034494193ca8e3f1c7c76d8ec8a81f12d47774edb9db61c7c01292252699503603380d10e4220bc384807b000e4812a05c10303d13b6e38f8edb1d9150169ad84711ce612443278d5e9db71c7c01280671db6500a2c9c6d90b25500e012934d8d863bbc77b929b8db2334276dc1d5095e038c06e8089099a3b9c72b82df01a21c84391882f10621c543a287690f8630e42388009269a39dc32782a31aca0aa404f4c3985be036406e8089091612342488edb1aca193c02d8e77187202d238fc0250112019c36186790ce212cc38f92252676183c94d8ecf1ca239d40eb85ff01a233243908725105e20843e687b909b616145f7529b8e3e489499d84b3004a02240c280670d86075406887230e4a1c9c4188821102a1d143dc87f517de147c94d810328060254244802b0066039417281771389500e39288210f721c8c41887c30ce219e430784b3004a0224a019335280a4a842ff847128134d6c24894079c8a193c6a854058e4a20843dc84b3004a19c433c860f28064cd439188310f8602247808e6908e217e42468f1308ae3b92a01c6c3080a111477d8f0127e31b64664529b8966489439288210f721c8441787cd0d86386c94d8095259e121294dc4b325364cd42ff8df4a53710147064bef888e11341ff840527724a84780471f8966009404480670d8619e4338871f1d9e39440eb8bef1cea4cec30785ff01a233243908725105e20843e687b909b616142264bef81c612cc012808900ce1334765840517de49e6975847497df1edc3dc883110421f0c392847101a2124416c87bf9abe193c739471f8966134c044806703aa1c7c99d84d101a21c84391882f10621f343a292790a3e2fbc9f880e101ba1b0c0bb87bf0066168c94d53f181c200949f84bef8112075403380d10e4e20543fa872310621d1407180dd004a06144e2938917de0a9c29381f1270a36ba93cc72510421ee439188310e8a1c8441787cd03aa036406e84b3004a022403386c3088e11341ff8015090e06640ca848b0712069c26a93cb0b4617fc0f48df48e3f075407180e101ba12cc04480670e3e147ca0180d105b60b7c7308e450a4e0a9c6d7803102ed1efe06c80e10cfa19c40bd81ef07d60d9a38fc4cd03aa038c06e84b30112019ca0280d105b60b7c93c8e45080a193c15184471aa20aa43df84910e3e4e82a02c0670e461c9441888210e8a1ee40c48446a807133407184b30e461c9441888210e8a1ee40c492eb26694fc60bb81d501c60374044803102160a9c0cc829b871237da0c4c1d5004a022400a840503320e2493c4025804a0a6c0c480e701de03a407893ff27c64fc4174920f078a023c70883d9098e4cda97ece7505ee0f1436186c90d8a454497e540181a2497c0b653ff8d864ffa991c0d10e421c9441788210e121ee49918446a7ff3b348a88e02a7fb12cc0338659059e0bdc1788e731ca207dc9fe844707fe10149dc8ecaa7fb1ef43fc87630282090a9fdc185251e380c9fcc35f07914dce8ba86c326e616720c4c189004a1b0c9fbc5a10a82167240bc5f3102d456e174915aa7bf1b0c8a8920f1d99455e26086c30b42147c033915707fe10149dc92a108994ee636193af812a122299bd1ef01c9455e26086c30b42147c2ce8067089e17fc99b4817889a1bd68ab84da83130a6c01284cf03123b2405e80e305364ebc0c4c29b004a133c26381891d9a02f4071829b004a131c0c48ecd078a0f6475c4189853600942678e75099612bc044806703120b7440b86f5246e3b2c3188c15031e0344390882f0f9a123c26b46f5804a133c2638817053639d40c482dd099612bc044818500ce19e4338860f0dea18c49bd80d1031e305237ac0671d2e4a8437a537b8e4a20843dc8721105e1f34033937a902f0a6c01284cb102e4ee476592331d694ee69dc829b004a133c73a818927b718c460a53b9804a132c14d93db27723b2a9edc4af01120a6c01284cf1cea062416e8067031e034439288210f721c8441787cd26f71b0c20293da902f0a6c01281890996038c9bd88171d960f141ec8eb4902f009426786710cf2183c14d8e7501c618c460785ff102d4dee14d8025099e39d40c482dd099612bc071808900ce063c068872510421ee43af881703ee17fc23a824927763b2a0c4c025099e0a6c0c4937b22ea48dc739537b804a133c2638189053639d426584af01c603740c286790ce2183c76b82a3055206340c79357a6ae30420c6d2b30112019c0c691fb1d2d4ace16b82e11c913b5e03380751cda39142ff92b283130a6c0c4917526f639ca0c4c29b004a133c73a84cb098e19e4338860f03122f8c5ee93df0c9e3b5c73953df8536357c9078d4a97bb1b1c04b849109522f725f1d2a118212f765ef8be30c862f720c4c29b004a12bc0718089031e062c9ef91d10312193c73983c507b239c20c4c29b004a133c73a84cb095e354c0c48d50a7bf0a6c01284cf1cea132c2578e791cb606261708188a3a300ec2028491013a1c6438b882110621ee43e7931a85370094361829b01e247449ef53f5868a18c45b853eb898e3baa8e8c025053603a407893f1011e03bc9f193d50712039c36191d10b3a4fcc9f592110b6238429f9c07305ce03928e8c025099647429f8c6c31ad245446a553eb8d86) (ReplayFast.packedGroup 6 0x2240338c39018a4d34324893b098e132c73d8ef905ba3b92324c6710cf615f429c8648a69b0a6c1dd82e707920d7c0c39175004a02240338dc51b624d5416e8dc31dcb03449ad931b0e45192604486c30226149c64a8c9b0c920aba61cc0890d8e1b0c33886c50cf6133c2648cbb0b8614e473d8dc52832044c2938c95052a0aba14dc18707760b9c8ba80250112019c14d865926de034439188310f863b949b6808900ce0eec8ba82e7030e0a6c32c936f01a201cc01286c3187248ce1c48c0312421b6407281071e110a6e0c383bb22ea0224033829b19764dbc06892331d9a131c76752338e4620c43e1818719760eec8ba8025011250549b384c709964e0c9ad8ef89977133c2648f028537061c1dd82e722ea0094044806705364dbc068872310621f0c65d8ee59ce63b3473a935526b63b2a65dc08900ce034439188310ed21d1401286c318720e245fe819900264fba61cc18707760b9c8ba80250d864f2c73d86d926aa33343158e7885371b0c26684c91df23b3461c8e7a830f0eec1738073004a02243618cbb053607549fd920f02065044072808f012a24847648d5f1d96061c8e8429b85360eec919934c853732ec1dd8ee505364f249ac8ec8a5334a647655359a2ea00943618eef0b3a3bdc9f68e7707122ff4930c6311dcd0a6e772926105363b22772ccbb077645d4012808900ce1b0c9ac8ee526de034439188310f864db47398e751d9e4d6c2ce93ed1d954db639288210f721c8c41887c30e8a0eec8ba80250112019c36193670b42167428f93ed088e4f7400a937ca6cf00940448f0f1cfa4d9c9ad8efaa6b332ec1dd9175004a022403386c324c24dbc068872310621f0c14d8e731cea4d6c765809526d90a6e65d83bb05ce45d40398025030a1b0c14d810301ca24844cf86d925510a6e1dd9175004a1b0c70d86d90536300a930ccbb1dcb4f841dd4cbb87763b949198eb11dca0eec17383c906be0e8490793fb246645d4012808900ce32ec06292611276132c9ac82dd01a21c8c41887c31c1a4d6e202935aa6ef111c00a840502e2370a9acc3bb24664dda49dc93b1cf94986012808900ce19c433d857d1bee14e416e80d10e4a20843dc92610d864d6265dcee5077648cc2678ebd0cf63b941dd82e707920d7c33884cf0a72134c90786c50d8e170c1d093fb22ea009404480670d8637dca0280d128320a546668cbb0b0a3252a0cc6c318062fdc2c28beca80b1334772920f1c1a1c9441087b907760b9c93c540383aa3b22772cee51d920eec8ba8ee5278700943618e7707122ffa772c3bb1dca07549e14ee5877645d4a01936f004a022403380d11dca1c8c41887c328323b3c73a84cb1d961014a025419877645d4a01936f0112019c068872310621d14390882f0e123b9401294150712505e0cc800500f550568ba8e7d09964f7639288210f721c8441787cd22ea4f7473c4ee5a8060eec77293c384c23aaa9accc95089a190c64d4ee58112019c068872310621d14269857d09a2037401286c327860e246019359032e066436c8ee5034e042c08784071b4a121c02f843102a94f0e26993c30775500e1dd9175004a1b0c26784cd2822500ca09cec91cee30e4773541183aa075c76754038112019ca0880d12806504c16d8eaaa8270eec8ba94031ce1504626683bb05ce50269758188a80709841dd41898e4a20843dc872310621d1423a933503123b2a1ddc3bb27d30ba41e283d9269b483c6ff525da4ba0342992c1d71c251bd616c91ea87770eec01286f5244a1c7c76452998d86024c992898c8e3f39d472886c30cf219c438f46f58dea0eec7668e51004a1b0c33c867109923b2430792831ce90eee37a8025077612bc94c9225269a4e6e36184af27d14d3636184af0b3a13049cd5299a53247c478784c126994a66257922487770eec37a929903aa022403392252676034439288210f724e4c8ab86c327d316742d68eeaa7271b0c9cd859ca533009436186790ce2131c267938327d6397c38fc60f25050eee37a80250d860eec912871f1cc2397c73486d9020e300c4ce899f01ca0e2494c471f83aa022403383bb244a4cec068933b004a1b0c33c86710c1e4d3438f92838bfe331a38fc72310621da401280890d864f2c1c481f727de2ff21ddc6f50e3e4ceca0180250d8619e4338860f0776398472f8e6924ff1b6466485f508ba39921ddc1d50112019c068872510421d7c07180dd004a1b0c1dd85ff17f633241c483b10db239f493f824887770754044806701a200943618f0f1e124f2c26283bb18730e243178bfc8e3f038c0ea86f50112019c26684c91df2397c775840505be4e4a37ad2831872394438f86c327d216842ce92250a3e168c76486f517dd4fa60128089099e132c7648e751d9617fc2028475280a4f4e3db931b90621f0a61ccc39250712bc25984b7244a3bda61cc71f1872489499d86c30b42147c912808903aa019c068872510421ee45f793e91cad3b6e04a848497df019c5f74c3983aa1c7c012808900ce133c265933b01a21c843918725105e20c441087cd0f861ee461c8e571cb639a42029409263530e604481d500ce034439188310f861da4390882f0e1219c426786790c1e132c07080251db63b9c61c93d308e13b6e04481d500ce034439288210f721c8c4188745004a1b0c76d83890332))))) (q (q (q (ReplayFast.packedGroup 6 0x61c97b8e9a8643061c1908e929993181c6644321830e3a2c0ea808900ce0c8475382e301a21c9441087b90e4620c43e1807f1d360094361917922ea39b476b93cf26cd45e67538e9b0f6a131c8ab4321830e3a4c0c38e8b03aa01fc74d9397064239b203fc07f095e12cc9f39178a4770e241a28b6aa2f312cc25b8ef7095e194c33c8671132b1884305407f830e265405e807e992b0e9c181407f80fe3254764917500fe4f0a64ac99500fe009464a4eb18112019c068872510421d7c01291fd04820d0c5d64cc78d864a6a64ac6790ce2205c77b499580fe265417b83c9192a0d547584c95830e3a4c9d282f707920d0c0448067099e395c77782d303ae487406891791ced265603f80250d8626548ba93c9099a504a4cac07f280601fc4ca8cc701123254728939505a606347394c958112019c03f899505aa034439188310e8a1c844178709192a01fc663865905e20502663c08900ce038c26794111cae3b2416f80d10e4a20843af92eb1cae019c7479280932b061c749418d83ee4d8203fc187004a19e4338807f031a48dc06288178c1e2f8a0c6c07f031a009403386c3132a0754a088e750b4216745f1851f0b46205a4cac07f198e45d49b78025031a022403386c301a21c84391882f10621f343e1923b1cea39cc9ad899509ae4dac765523b80fe331c8ba936f0112019c068872310621d14390882f0f9a1c24012818d247632561c48c94a4771b0c7418cd109b61b642d1859d1cf9331e03f818d004a022403386790ce24cec307923b198e034291dc6710cf2183c99d86c30e421c9441788210e121ee43af8bef0a3e16845f1938900e2147c0338e69271201ec0038241068605ea3dac6710cf2183c3618e8b1c923a9c74f81898db217fc664407f831a4e940c693c90d8601fc0ea94110b42147c9fe407f831a061c044806703124c3c06887210e461c94417883110421c243a287b90ebe32541c48e51281a47ac03d807f0be60d0c004865d088e037c28f816902f636ea190c08900ce061c98780d10e4a20843dc872310621d1414680250d8646d448e8199021600540898447268a36d20c4c187064206249d982d31ca106260c6808900ce03440a0939f05e24c5c0c44141811239140a0940c8643061c7458e6d273e4e2a0c6c187004a1b0c0c69175064248dc3da81d5282239d473984cb1d9618c466547b5804a061c0c69175064248dc9b7808900ce1b0c06887210e461c94417883110421c243a287b90f6a32541c48e750c5a332a64ac0250112019ca0b47b58d8639cc7418cd119961b643218e7d08ea132c73c4321831a038c267832128224fe492a4321899a133c0c6917501c6061c01280670d8619c433d832107920d0c1aa835f0a7248ec3da82d124f2325414a8bec8f6b022403380d10e4a20843dc873326ee3af43da935ea4f33a7c2938db4a47739f473c8db1080a48ec293873924da111a190c4cd01c6061c044806726e613340c6917501c6061c04480671ce639b416a936c831b009433c86710642183c0c68cc783aa39d45f1c6c319a2332c3218cc6831b061c19080bd030e0c841dd818d051a022403380d10ce219e4307929324f239847288e6909960e249bd8be2a5270a340c383bb004a49e47288c391cd149e6044806701a21c8c41887450e4220bc3848025030a503403d85ff000a39d495481989daf3a2c61c8ea687774cec95980c4831b061c07180dd030a134c19083bb05460a9c15480350112019c06887210e4a20bc41087090f9a1ee476b84d1031a4aac7804ed78d864d1a1ddc6710cf2183c76b8e828643038c0c38067099e0c8406581d72822398474f83c507920f2c1a183bb276a39f21ddc0e301ba0a9c15181f1055248aa190c4cf01c6061c044806726620f241a183211cc23a7c16980d122f24a4a190c18707760a34190921fa5da0b6472443218776038c99883c906861334044806701a21c94410875f0f6a0c8472d47b58112019c068872510421ee493c43bb81c64cc426680dd030e022403383bb054e00c40ff9293243e0b4c72d8e1f007e01ec384882f0f6a49e290fc0e301c2061c0338e97243e101401f807b0e1220bc3da84470a3e149c0bb8db4a527038c06e83c507960eec15182a900ce034439288210ebe47f407183c9068603749498e48877739b472282d307754cc626680e301ba061c044806726fa4d3415381ff271639447458e2d05a64cc29c5c4d3030e0094044806727664e3406884050e4620c43e184770c6e11c29bec4cd01c6061c044806726e74c3c9b6d40901a14d360718187011239b47398e4505aa0eee975940c830f0eec1738187095e0a6c9a6865923e24d669cd8eeea69b0a6c25782e7097212fc919935527c948ce3618f031df24fb42ce429b895e1b0c25984b1281e16749f68ee6830f0eec1738187053607549fd920f27be504214dc29b271648ca94cc6311c1948ce14d818707760b9c8ba8073004a3b9432c929926b248cc4cf52999d9a39d4083935525320392919c6c32465267e3618e831ce639ec36c8107133e0392772d3eb1cee24ec7648eef18731b0c1c486d9180524ee77b864989923baa14dc18707760b9c8ba802501121b0c14d83c906860d7c61c9225018a4d340898649127616849b9851f05ba0aba61cc29b07760b9c1e4835f0686483c0c39175004a) (q (ReplayFast.packedGroup 6 0x190c95c8e68830f01fc0778187018203c49f180252762023c7368a210f6a3a4a0c3c02500fe03bc07480f10182050433c867124d64f540c3807322ea0b9c73e9355133e3b941328e810c0a17d4997418780fe03a4060926b004a030433c8671102d050636186790ce23a6c7668f0926720e2461c8bfd18063c0c31886431df22fec26592330c1d030603f80ef028213249128e9302821324912807f01de039c9d8808f0d860094078818d1d160e2448e80e505ea39249088e97018602fc0448067080a03045b592f302f605d428f810b088e066491387b681830504264922500fe03c4077818d1d160e2401286c301ce4ec4047891d01ca0bd47248dfb017e030404480670cfa19c41a1836723d60ddc0cb8762828301fc07880e901de009474d8ecd26720e240a082611d71050617586c30cf219c49758bfb0c1609ec75c407f830e01fc05e807f028212bc9d2407f828200943618593175a47c43cd807f07122ff460186471e1e454470d407f82822eb48f8807f1cea1c547674bad82822eb417a84af0cb12eb670f8ec91c3e325436193d9175a387c7774bad804a061c03f8141095e164c5d68c951c3e0e24719828d0d921b0c96d9211055a0b245624e33828212ec77341978ff2079c3a581a7032d387e64a8bad0b26050425786c3097e387c9e68ece9c3f050425f84b900fe061c01283891c3e3b749e04e1f851a1b243618efb24220b246b58ccd855a2b1264ac59300fe3b347758141095e4f2403f84b9097e3be476e8f02975b050425793c9030e3a2c2c98c951d252dee5d68b7a992b050403f8187097212fc74b8edd1d3d164e0a084af00fe164c8f8879b138a13049ac49c58d864f34787479b828247c403f8f091e061c56260939a8c934a2c753459382820c8473b84bf276e4f5c73e4321895e4e520c6ce9b1cda0bc49724141830e050405e814105ee01fc1e48321031a0b442c992f50686022472f835f279237143248cbb0226074c9a5459386420634168814105ee0f241a1807f0112019c8f587630ff21ca406881d7197619620c6c32100fe050417b92f707920d0c1e283cb00ce39ec0498a2124020a9c72f82a903e20b4c9154141804a164c0a089c51d9105062c9818d00fe3ac404480670642061c0a091752686034439188310f861c844178715004a1b0c64a8ecd1cea4d6c7658095242213143cd8d5e992b164c01289c587121b0c5ff4593828245d47388e77192a05048ba807f1cf639cc0c68e831d6202240338321030e4d0c0688727102a1fd439188310f861d140398025030a1b2436186c5199a2eb45bd83f922a227149b38edf0b2533368ba80890d860d0c1ac93871b62168408993d0992b05048ba807f1cf639cc0c68e831d6202240338321030e4d0c068872310621f0c01286c3098e13149b38e790db2101423886371999063603f8eb10112019c1908187028245d49a180d10e4620c43b4874505ea063464a8ecd099219742f992b11d91325617a807f004a02243618389124206640cb8013021e069c14b82a9055a0aac97a8d9d1ad238e49e4805d01b202c20c6c2f522ea39ec264865d0be64ac473b414180fe3ac4190808900ce050499d80d10e421c8c392882f106220843b887450ed21d7c0c68e1f1d92009403f828d1dca4cec75880890d860e245fe819900260a5c15692db192a1bce3798e68992b01fc7588089004a0e240cc810b0d862474601806723d63a3c1a18c9502ea4dfa70fc18d1d92063472b818d00fe3ac4044806702824cec0688721105e1dc419080250d86387c5e88ef719a232563618643192a2ff270fc18d1ced2f4604980d10e4220bc3b8925d240a0d0c0f88bad054a0aa417e418d80fe3ac4044806702824cec068872510421d7c39188310ed21d14390882f0e120c84012818d17a2387c1c48e51265a39d270fc6710cf2183c01280890d862ff460189210332065c5fd8013021e069c32182971b4a4c6415482ad00be35c407d80b097a3050499d807f1d620c84044806717a239447398e75012617fc90281f1054a0aa48fd4bd1804a01fc0a0818d0ce219e43078eb10112019c99d80d10e4a20843dc86c317a239a47228e1f22ae49fc7304e1f81c638ca5e8c07f02823ac499d8bd10ce219e4307802517c6009403f818d0112019c0688721105e1c24190939326323c3c9d184531e252f46012807f0282063433886790c1e3ac404480672676034439188310f860c8406e80e3098e13145e882a722f20a8a5e8ce8326ce17fc997418d8ce219e430786c31cbe4a0c784414180fe3ac40c3808917a219240a0930f1e0e387c0c68e509c3f022403380d10e4620c43b4874500fe192419080250d860e244908199032e004c0d3829705520ab415593611c3d3c1e03f8eb10112061c0a0930f17a219240c68e5e9d6307549ff941097a305045e88187261e0c84012808900ce1b0c068872310621d143b48eb11ca20e244908199032e004c0d3829705520ab41558e1f9aa24b1c70f4eb18e4a20843af84c900ce0c7a5e8c187261e0c8403f80250112019c36486c30cfa19c43628e5f1d9a07dc0ea83891d62481415585f91c723c1c13a836707ea2eb45e84141a4aa13249cb93991ce607540a05255864201fc72f8e7b1d9a0b7c04982f1054e0a8c0ea917983e20aa47584321830e0c8405e832100fe) (ReplayFast.packedGroup 6 0x19f4338864723fe06941b78031021604641538dad01d21bcc65d86311c1a48bc6b346f38ce219e43078e7d133e2472323c4af01c6037401280771bda374c6f292f1011a193c1538d4903e203a49c2459381c6038406e829b0d8619e433885930c8e3b4c8ff81a500621bca323c0250b26191c0a0829b26763b72323c0e301ba009403b933d099649843234edd81e212bc07180dd00ce1b0c76991ff034a00c40858119054e39dc72b8dc11b2e022c1a2817d24b536b6257802500ee019c6d6808b01a21c9441087331dae18c472d8dc318da366276bc0671b9a36946368e689b5b12bc07180dd00ce01d40c68e451b6202341a280d124be36b2769c0251bc53ae607884af01c60374033807f031a3ac66e18d9901163a0601e817d2479164e338829b0b2647fc1d980e10d8603740d280310cf2038c379d2ff19290ece07180dd0d86069401882a70232042c8ff802500ee19f4338836f0766132c3798e3983b237346e18a218c6236c2379d2f901e212bc012807700ce28844cf808b01a21c9441087330de6019c2ff8dcd1b4a31b61a28c6c944319c433c860f01e212bc07180dd00ce01fc7808e5b031a370c6cc81f7011628821d9d1ff0cfa19c41b780e301ba1b0c0d28031054e4be408c810b006603c426984af004a019c0a084d1090e122c64d83b3270e022c719c0d10e4220bc9d54cbb9c3648bc6b84c9b804a050433886790c1e4be40338f0f1cfa39846e38d9f011617fc0fb8a21868a05f49288bc087674be407880670766267c04580d10e421c9441788210f9a1ee41de499f9d0617fc72243b38ce219e430792f901e2019c48e808b076524767418e451b62205e36c83451781164e01280771bda164c8ba862d1ba9164e0128ded05c603c425780770d8619e4338860f1ba617fc40b92f1099637a42c993f0902f0094033864f248e35222c9c0251bda374c2ff86710cf2183c17180f109a612bc033814109a237a436c89b9076703443908725105e20843e687b924e90a6e01286c90d8e1b0c17587150f360a6c6ef8091241606940138119133e00943f28ddf0d8602440d281191b2205f49838067095e13342678ecb1d9e3b24202881685370bac32c829b0e2a1e6c01286c30ce219ec06e84af099a133c0a08a210b26379c65d8ef923fe06940468dc50a72042c2938c9b17da0ecc48e4a21804a133c0a084af01ba1c543cd82eb00ce191c04582db01a21c8441787091441164e01284cf0282133425780dd05361c543cd82eb0d8619c433d8593031a379477d808b05b647fc0d28dc30a72042c2938c9b17da24761d882ae8b27164c8ba8025099e050425780e101ba1c543cd82eb00ce1b0c48e91ff034a00c40858119192a17cc23a807f0f760b6c40a8e7d1b62361439a8e1f8a4e4d9264ac67d0ce2095c1308368923b164c8ba8025099e050425787150f360bac6ea82db0181164e01284cf0282133425780dd0e2a1e6c17586c3123a396c0c68de51df60b7c0458592923b00942678141095e037417586c3123a069401882a7192a0b6c662c2df1c89325638a879b05d6030248ec025099e050425787150f360bac6e982df01810a6e38a879b05d6009436486c70d860a6c6ef8091241606940138119133e00943f28ddf0d8602440d281191b2205f4983807700ce12bc26684cf1d963b3c48e8ec89803024490581a5004e04644cfc99f01c90a6e17587150f360a6c32c479b804a03a40788e111ad248bc6f3429b804a133c0a084cd095e037414d82db01161c5417580670d8603443908725105e2084384873314421e6c6f38cbb23fe06946e2810b02322eb629393651b39288601280670d86378c8ff81a51b8204646cb8921807a4da23cdc02500ce1b0c0608de51df647fc0d28dc30216046429393651b31164e8ff81a51b86042c1a2934a85371c5417580250d921b1c361879b0b2645d473d8dd50536024490581a5023224849f9899f81f2040c0e84921804a37548ff8db10d8602440d281191b0a05f401e807700ce1334267818d1cfa191c48ec46f102f149c03c84470f6b486c3844715899248920c3c0250d86377c7398091030d164e912879b05d6009406e84cd099e164c323818d02820b7c38a479b81d203c499c4715811a12bc175802500ce034439288210f7203046f38cbb25d647fc93e8dc48c8f00943618de3030e39da2c9c0250d86374c0c38e44831b00943618de51cf2061e94b81a4828307640ee8dc723fe37a2060d2eb00ff019c04686fd08e9009603f80e701de03c401280c1276237ec74d808f017a0bdc26491e5266d03069f4802580fe03c407780250182061c0a093e31dae3a7a0a0c187004a01fc07780e901e203040a086c30cf219c40c682e726aa164c73a8ecb1d9218c41328ed30c0a17d46624593804a01fc07780e901e203040a0818d05ce4d540c380e70d860e245fe892127e6131c2c98c392611164e01280c1031a1b0c33486790ce21b1412c826104ca17ac78986050d822fe45fd8613180106360c3802500fe03bc07480f1018205040c68d5f1cea48447658631032f394473a86c30cf219c43078ec90bfe33120c6c07f01ce1b0c01281870712248448e80f101820a340c680e518062ff433e86790ce2183c5fd86431cd23bdc2fc8f13061609ec1b38b7a831b1b0c6018bfd0cf219c4772860f17f6))) (q (ReplayFast.packedGroup 6 0x3b4c8ff848503b23702242c07f0182082499d8ed30d8602440d28119127647fc74080c1267601fc1048ed3012247fc49d86c3034a00c408581190e6a12142c984bb097a12c44e28f088b270e1c04686c30122069408c810b127647fc03380d10e4a20843998593011a24722c9c0671b6a36246368e48890b1b0c04881a50232042c8ff89b917dd0826060807f004a01dc10491750c8e47fc49d8e390c8e1b0c04881a5023247fc97c92bf00ce12142c98eb11cf1164e3618091034a042c8ff92f9004a01dc033808d0de6034439288210e66164c2d0859d0a3e16c40d0816c8b274be4033808d01a21c844178709004a01dc8ff86c30122069408c920b034e131c76e859323a218c465d44858c8e1b0c04881a50232042c8ff92bf004a01dc0338485011a034439288210e661bcc4be863127124d946d2497d80ce361470f8e7c8de728846e6448580ce39e46e18d991df6022c0be852728010a6e74b8e6d0c623a9a104c0c100fe009499d848523fe08240a08c9b07663b72104c07f01824cec24286c30122069408c810b006247fc49d873527ee030499d807f090a02448ff893b0d860694018810b02321cd495f806712fa034439288210e660824060807f267612148ff897d0d8602440d2810b0cfa19c41b7893b257e0a6c3798387123b0aa448e497d8cf619c429c86790c1e02347808dc31df64a84293897c923b019c8fd46f39d2e4bcc6da9279011a0aba14dc485012247fc49d86c3034a00c408581190e6a4afc033829b0de6247404593408e6b038c1538dac890b19c433c860f257e00946f68de51ba617fc2428c11076a33da242c5ff011a00948f18dd8818303049e480c11dae47fc64d807f01823b5c04891ff12761b0c0d281190cb20bc408593b300ce365c2d0851f1b3a39146d78d811cb6022c0be816d0e5e1cd441788150e121c9c24280d09b3b030432980c10d86365c2d0851f00fe3b5c04891ff1276069408c865905e2042c9d980670be63c1c747808b03ee1d8c9ce87f90e221cdc2428dc3068a05c2242c67d0ce20dbc03f802500ee1b2436186c5096211b42428b7b22a20fe26cbc07f01823b5c04891ff12761b0c0d281190cb20bc49d980671b2e39149828daf1b023984045817d25ba48f26cbc07f01823b5c04891ff12761b0c0d281190cb20bc49d98f070ca636740fb808b00ce17cc9ce8e8f09761d8c6e38d9f0ff20d140be926e9177370445d8d969e0f361445d8db09daf00946f28025272a3ae66ea862f00ed3a0672d8d9d9b86366445dc34502fa22ea64dc0250d8607640a0927b1b5524ee077929127610a6e20284b9011a4ecc3618091034a046408591ff00ce034439087230e4a20bc41888210e121bb4399875f053624ec104cdaf1b0208249b2493b8d8602440d28119021647fc03381f7003200f46ba834523d50a6e3618091034a04648ff8d851b620a6c72240c180fe009403386c301ba038c25784c9099e1e6c0a080c123fe06940188119054e325449d8ee71b82365c0468e80927701fc07180dd0d8603040d28031054e325408c91ff004a133c0a084c90caa17cc49d4c95a61e4d0c736493b9d7239ec77c8e9b01164ea22c9c79b00ce36144908db0890b1e6c72f8dc51b3a0a6e0be86f881830094267814109921e6c25780e31bb237946f38de305aa030203fc02500ee019c361829b00fe377c3f28e75012206949838033023236440be848501160b743188ecb091212bc26284cb0f363b3c0ed923c890b01fc0c382e51ce501fe14d86c70d86164c03f917505ce300449d864709a60254242848927024fca03fc593004a1b0c03f8c95012a12246f180330349325603f829b2676164c01280770d863b4c04891ff034a3004085811905ca2fbc93091ff1cf236c40ec89b897df019c6e68e831cd207641a292091dad26e63618091034a046408591ff004a01dc033808d097a18c47228d851b6205f41a2816b0e6a205439380d101d237dc9178d52923b00940a086c30122069408c810b23fe019c7418f0f1dae022c8f88735102a1c9c64a80d080ff164c36193f70ce20a6c33c860f2676164c01280670d86050403f8095091200cc1ff91df1bda37a496584c10db211244dc87b910421c9406880e90f3648446a4407f8ce20a6c33c860f2676164c01280770cfa19ec95f807f17de47fc600836f0a720b94379808b193618c49508efb1b861b6448e4c9b8d8602440d2810b23fe00940a08dcd271239a41a282af192b03a465d4bef8ce219e430780251bce37b46e98de90c8e041c36c85ff01260b944db80e480ff0a6c95f802502824cec2c9807700ce1b0c33e867101e201fc04891ff034a30041b7810b02320b943798c9b0116034439288210f721ccc5f78ed70a4e493203fc0f1257e00946f68dd31bca17fc03f4c018d921b1c3618c008c8f00949ae45938b26191c07180e1053645d449d91ff0d8603740d28031192a19e433892fe9dbf022c157493b804a01dc6f38ded26aa4bc2323c0250b263b7407180dd00ee1b0c323893b1bc6069401882a71cee18c477393551dd53b7607180dd004a01dc36184c72706132c6f38ef9034a18c401882a71cf5191e338829b0cf2183c2c980e3004a19ec32393551e12379c72f8f030bfe47fc36c8dc50a7224762938cac8c8f00940a0829b2676038c06e80770d86) (q (ReplayFast.packedGroup 6 0xc7e1758209030e492c33c8671063e20c43db875d0fe20ecc23184858c1619521dec0710cfa19c40bd83bb84f20d9a1d9c551253a12bc03880250d86346c6948d2f0712101460183b30b1e147c969817a87671614223431f8aa212bc38a87c305220c7c7668ec9080a11c424684591d8d0c7e26787690e8a15443618389018e18e45fe42918ed2009468d8d2903ee0e24317829c8183373c91287150412061c92584af099e380c7068e1307124a7436286c70b861b0c2a880c118062fdc41885850f6e4e4470540c18ed21d141c480c1243108260128d1d04f239c20d0ce830cf219c473b860f133e4cba0c3c18705b60b647284187998a39ca065cd0f04f23772064c5511d79031e14b80c1802607dc0cc8e5b0aa2398203fccb10ca9009603f80c701820bcc1e4835f004a0324907928f0196132c60040c9830e009603f80c924e2030403f8025246e032404882f300e6482c1e286c50d920f241aa83fd03be0394267835f018e36d40ed8e9e804b032403f80c105e645d49078c01004a032c26780c4819301fc06082f307920d7c8ba80c724ae4d8c32340c1818203240c3c07f017a01fc17b93a681930324060807f030e02f2012c02500ee4a646fb418780fe47fc17b82ff25d2032e8ff80c71b56076c70940c98182031c05f80cb00fe00940338dd31bb20324049920105de0a9c15483c5079207c491840c9804a3794063807f0c8e375417b83c9068603243b186590caa1fe426485f30f7a379c23a8de2818f01fc06381a1030e08242429236841301fc06381a1030e0bcc8ba920f04121cbc60084cd1bee0b740624209818e01fc0d08593030d068603f80f1077a456c49d4187818e025436180c1030e0694019848901c612bc26683bb063d061e06380c100fe00946e98dd905a6082405e40c780fe009403b818722ea031c3cd932b077a24ec9078715031b37dc31880c4818f01fc0c382f307920d7c1aa83c522ea1b24362818d0766482c95681a703420ff491786f924e2031c01280771b1239b46ab803d02fa0a4462746f99b6a0b446d841a1876601fc0128077241e06846fb829514110ece03f80251baa0b441d9418d80fe061c17983c906aa0f1403980670d921b0c36286f90122482c0d292ad02161cbc1fe81df01ca12bc39980d1011602340c6473380fe0bcc1e483550686019c39288210e661cd4646816a8e6b01fc17983c906aa00943ec472f80fe4ab4179917500ce483c60081a11bee12bc04580d11af600f44e146f980fe061c2c9c2f307920d540128ddc830f01fc33e8671030e0ef48ff893b09b32d7497383d906d50ef6077807f004a0ece5328dce830f01fc361867d0ce2061c16783c507920ecc04891ff034a0bfc1b5803107b20a9c90f8df6876701fc16783c5004a374c1698b191bb1061e060807f017a061c25793a500fd061e03f818726020c7e3618091034a042c01891ff00fe019c1e482ff054e0d0c0d08df70116034439288210e6605ac6d54187818201fc1d080251bb237946e98187097612f42588de925fa379a0c3c0251bca023403f806701a2487439286471baa208417b875f25a60f22060c07f004a19f433882e9078a0f241ec877306d501fe01280670d8601fc0608ddf0fca02448ff81a5127600c4019810b02320c7c7658489090e3b2407184af099a1314265848b030e0a9c9b78ecf0116076c39a80d0863f009406087e51bbe1b0c04881a5023236440be807f12764c1c03b808d063e39448ba8e73192a18c473a83b32622076c9b18ece876712e4764431f811a009406087e51bbe1b0c04881a5023236440be920b034e01fc49d93070df21c2c4188717063e076c7678e0327fe48bc6af849101390c7e03f80c11d1600943f28ddf0d8602440d281191b2205f449d86f90e1220bc397872105a60234085806701a205b425784bb0a3e168476740c180fe009436180c1063e01cc8ba8c95090a0ecc3618095004a019c338867b077a3bdc7498de31cee03bc8ff81a5011600cc2448487095e1314265848b01a23bac77785390e42331c36c882f196a1f342bf84d8877b1b0c04a80670b260ef40d2893b0066042c08c8489090e12bc26284cb09161cd4068808b010e354c91793128e6b019c3908725105e20843e6873309ae37145d68f02877b009403386c31bb2369c9258ded01de130406887210e4a20bc41087cd0f720ef49dc83ff088e147c29385a11bd1164e012806723fe37649258ded01de130406887210e4a20bc41087cd0f720ef49dc803307fe4e3a1dec0251bda13046ec80ef098a132c6f38de9077a331a242c4cd27910c7e36180c1004a0c7c1d9c1410996168429a8c9a863f01fc9d986c301820254012831f1d26378c72b80ef23fe069408c88ba863f01fc06093b304121b0c04a867d0ce219ec18f91ff034a0dbc0198489076613142658dc51cbe3c247818539068a1b642938ba4863f4ecc104802500ce37b46ec8dd325961304077940d24a6003c1214209804a019c266939f277200cc20391df1bc237646e98dd5008203bc03d8709105e1d6c18f40c1804a01dc060848522ea191c8ff8e3904123b9c060848522ea191c3618091034a046403f893b23fe4be4033808d0b264afc0684593804a01dc8ba86f300ce1c8441787090b2618c44908d848b271c84417870900ce24846d244858412) (ReplayFast.packedGroup 6 0x154474f47b98d920b24361867d0ce239b46a98e7d1cf615442488ad717b6318c4f583b104e60d9c5c3459781821cbc9d985970ee701ac0ea80891bee0e240fb87670e4620c43b4829705521d6a3b3ce11096203440798dfa8eb7013c07a808f0d8e1cce32380b48b2f1b2406086c70d8619f433884a9039a1ccc26785a10a6a0dbc2cb47338d920b243618df70712384c2a88a7917b62b1404c8d4a8e5f4ecc0ea8089004a346c69b8d1d1a4201ac07984b1071207dc068872310621d143b4829705520ab41558d051a2e023c02c83bb23e603dc68480b1021e069c0c9471f9e1235c4789849122f5164e2a88c390b25165e36384a91bee0e240d08dab068a37d21ddc0251a2506863618b7116d611ac5b240cb834239f2060c0c1004a032a060c0c1051a0eec3df82b91c5a0114728806b0e5e1f2473a8ecb01124cec04982e5054e07c476484050bfe165c6dd811303a6006437688310e461edc068927d01da4ffc7674597804a165c69446f18e3e2f0c3218bca8b2f030404982e50eb60a9a1ddc1d501121cbc060809305ca0a9c014864f0d8e19f433c86710c1e0eec1b785970fb212a43788e5b1b863c049508345177618dc5c446f18d8e193c254809305720b9415182a9054e00a404481d50e6619c433c860f253a07c414686f10ece1dcc13c8e4c8ee71b1c25483451b8a351c6e0849117ba17fc1d88c6e8ecf193c146871f0ee6501c3b38e5e8e3f1b0c38f8ba68ee717fc7758d650ecf12445c58643171d1c7e5dd846b17111bc60448dcd1e1249ac98a8ef702261bc22cbc67d0ce202240ea83bb06de1cbc33c860f0b2e396c6e18f012542205c77d45978182024c17282a700520ae432782a305521cbc04481d50e6619c413e83bb0cfa0dbc2cb871f0f71165e33886790c1e1b0c2cb8e691cae398473285510bea2e9a2cbc67b0ce214e43618597174e2e6c6e593891ded165e2a88f0f1b96165a399d2bf253a009469987330fb206221ddc6710e5e4afc94e80c101260b94153803100520a8c154864f057219f43b987d907761d9a3ecc1070f87131c07247738e5e030404982e5054e1d6c0c4c6710cf2183c01286c31a3634fc6979155031234e2397c0c101260b94153864f004a1b1c33e86710cf61c542548773099e1cbc6f48de31bbe37946878dd31bce35243ad849106de369c29c83450a4e2e12397c0c10ee6133c363864f0e2a12a404982e5054e0a3401286c30ce219ec3978d291d963b343df8ecf1d921d6c24885511b7614e42938c5a8ee70b9432c472f81121cbc38a80c101260b9415182a9054e193c15c828d253a11a49e287670eb61dcc72d8dc31dce3be46b38efb05be0d14089879b8a4e03b4157477388d219c433e836f253a0224327871501260b9415381f105460aa415c877302261e6c2a887b9861a2dea3cdcf031dde38ec6b586f1880a011424880ed013e006437887188ee71b1c25486c326e237146a3849117b6318c1d88b868ecf00943998d328eb700c4014867d0ce20eea399c0251a3634dc68b8d0505be011424880ed032f485404f40c18cf219c4060872f26ba07547658e511ce639d4318860f1d92065c2ff818f181d1cbe3978ddf08d20502397c46928211c7e2a89371068a3982060c0250182082638f8d28818319c410486790c1e1cbc9ae867d01820dbc1c487331cb6370c78092a1068a2dba399c72f04124d7433e867101820dbc399473594d60eac53a473387121ccc3ad87350ce219e430787671cd218c439d8e4d07d62f523b3c3451b8237343798c128eb70e2439987351bea0d146e08dcd0de617fc99447358ce219e43078b7116de18c47348ef70bf209f47894733804a346c68693f51a7d1cbe104867d0ce203041b78e731cf239146d883451d0619e43388e770c1e267c2cbc62b177508261048eb91bc9082606082090cfa19c41b78469077a165c38fc2791d55165e33d867108d214e438a83890b2e1cbc9b8871f1cb63b9c77d83450a4e2da2397c6c316f62dac5f683eb140a05a46dc471f8d8e4dc42a88e61068a2dc42358b650c8f116425245978cf619c429c86c70d8a170c2cb84851c19165e3618b6b283239841a28dc6890b154470943bd8cfa19c41b780250d86346c6868d2922aa48ea104c67d0ce20dbc7398e791c8a36c41a28db10d8619c433d84691cee14e473e85270aa22e6a060c20901824d741de84848b27164c787448986160392242c31f0d8612147658ec90e3e15442448ece890b19c433c860f0712121472d8ee71e0217fc60844858d861214244c5350b4112161c484850c62306436c9234890b19c433c860f1dee3c3c2a8827d09090ef606082090c8e0c7c1de80d90912165c0f783eb04fa3ad433886790c1e1cbc7288e751b9618c4679472f87124f6c76246479c1a030410486471c051be63b38eea8c8f0e2433886790c1e386c3188c0f1bea17fc70543bb877605d22c9cc391c35122626884d304fa12247658efb1e020e2436c93bc891312247678f0f071218c491a44898ce219e430785511dca12140cb86311ce91216361838918722fec73485f91e250c7e01286790ce2346c6948d331a7e0e24318860f182634ba060d22505d6009433c86710182343c13e84848183133c0608103004a122418f8d39077a0ecc1f58ebc8913040c0128d33077a4efc1d9c54103dd)))) (q (q (ReplayFast.packedGroup 6 0x18ac39d429b97ae314c1d88b80852f02240ea80c12766031c06486c3019645440c4831f097a0a5c14d858901fa49ca2c4c6c322a2162407b92728b13009469b86c71a0a12a42488be1074e31da14dc6790ce20a6c13f860724c50a5e14b8e86834306841d38b8e863f4ecc0ea80891d4e39a4784806b096203cc0688721105e1f3407980251a7e0be607e934f03dd062636286c322a24ecc0ea80890d9219e433883cb07ea062425e8297053609fc30382f925a2397c18187770ff21ca494e877c85f309fc1bb82f91b9633da17cc2f907624d4c60842f9977a190c5e1429b804a346c924806b0ddd0a5e01286690cf219c46908e4904e609fc71386070bd63a8c2fb85e519c90a460128d1d07124f6a0c4c3cb0d8645440128d3f1d4e39a478480fd04e612c40798e410b120a6c6b882a905564a3474181e305f21672065c0c7004a032c6998f011df61b641488f011cb619e433885928197062406480c701820094322831f01960a5c69c85e904fe3af22f4ce610cf219c43038f0d0bee498c60883a719ed0a5e25e93b303aa19e433885510db21f942f48089004a0a5c07b81e703de069c0dd85a31a12164408787fb032a1e7c3a642978d86266c14b8af301ae03440f787270b4620543fa8590863f3a7c2a8831f0fc919169d981d50112009433e86711a7e39a4787806f01fa01ac8f885510fca2dec139834306de39048b581f303de069c12085a30ec61fe43a587f7032a163c08593448313031c06080250d9219e433886c507ea06246998e5b1e023bec36c827f0b27181c77f85f719ed062636280c10d920fd406380250cf219c406585930312346c73085e984fe181c2cb41898b2619e4338818904fe0ddc30385971e1a17dc6768c108b2f15445f14593863e0f2c9d981d501121b0c7348f0f00d615441bb8bab068a37340128d3f00de024c0ba8031054a0aa48fb845f1e11162672080eb05660a6a18fcea71d3e154436c80251a423a9c72486c30cf219c413f92891991032e06080c9004a032c68d845f0e65032e06480c70182032c18f845f0f710c861558ac4853739a403591fc8193383406080c72766075404486c3019237ec14d8df51c360c849fb44858bce3392190c06b264e024c07184c70546384415480f323f50be6035809301c64e0c15182a923ed0a6e06386c31c36384c2a8929a848701ac121429781261b2491082a281931b1436480c107f2031c9d981d501120be40648297077601bc14d808f01ea039425784c7253a37dc1c486f90efa1c8c4188769064207dc3228e6886430a743188e1a853737d406093b30e5d0a5e06080c71bee121449083bb27661dcc2c98e6081934ecc14d8e491cda46d43248ea7124e30645ea83ab0c8a20c43ae924f1d25031e01280c705e2032403f8d33052309fc75a40c98d920304063809305e20a8c15381ff059a0a5c07b802927660754044832101ca1324267929d00fe0a442c4827f01921f922c4c2f1004a346c8aa924925d62f42148c0251a420a4474f42979c1a030406386c901260bc415182a703fe0b340f88029077603d407284c9253a37d404481d527661d9c39288210ebe4bac12142918aa209fc3f240c781824ecc0ea8089004a1b2436182911a66396c73c806b03ee0e247068297018e133c8a888bb058a09cc75a40c7804a34cc1c48e5b00d63a5c9d981d501123bec06388310e46118477c83bd89920ef2230c0f3096a0342063c0251a6603f404487450ed2031c154928d23e6069c40b8d98852f39e474b86c90d860b246b382ad01d62b1414b8acd0ed220c439180d10b123bec8a88ef909663b9a1dec6790ce21182148c0c10d86165c4be91510f7e26e43f8845f020a1b0c8a880c1276602240128d1b077a455403581f70fca0a44418875d0f2e17a49698b7a8bd301c4047838903aa022401286690cf20f2c990834302ea00c400f810b03321d2440a876d052e0aa415580b51a2e128413a837d0bd208ea3f8c38901824ecc0ea80890d921b0c16489c30fe20ab40758ac511622b1c2a8846d1cc203440fb92c4938700943619155199a34124dcc025250d1efe26480250cf219c468e846188c21efa4cfc5bd03d125f62cb84c90d864f34242472f80d6075404486c9059237dc1c481f71bf61cbc6a582ad01d62b1c14b846d242524ee39380d0890b03041dd8df70712121433486c30cf21f9422a827304fe17bc7038df11c2e179c5fc49218d920b246fb83891bf61214397c6c3158a0ab46a5459781821b2439785971c8a0e244908733099e24ec45d82c504e6393249dce491c8a397c36486c7059212a46a88491055a2b0a399c7331cc124866fa859781821cbc36185970f722476267927a8efb12c43be48bb809e023c07e86c70cf219c405a84a508b61efe30586528f7301ac9d981d50f721efc1c481f70e663c0c25888ba8e671ee4027808f01fa1b2436385510fca09cc1628732917703f40448e9f01e6034439188310e8a1da414b82a9251a47cc0d38d9f102f043c0c947bf809e023c07e93b303aa02243648e6d1cfa39ec07984bb0aa203443f2872104e620bc16287cd259e02d23dcc6c90d8e1b0c16484a90f720e243f887bf1d363c0c156855115891fc636482c90d86355c6b58551158a27ac13987e58d9219f433886c506ce0fd45bd47bf8d8612445618bdb055a) (q (ReplayFast.packedGroup 6 0x47fc26c407781460ba41e28077061a480203bc187014619c40a0920f0d921b1c33c80d1039a031c03b807f08d2183c0628be3182a062c550407f80ee0ba433c867104de09f403f8607018a165c7308e7d1ad638ec78682d9056217dc96140d181fe028c8f782e9011e0394068922d01450346027808f016a137c3ad40c78146483c06384690319031e051920f1b9e028c90782e9018e03746fb86310cb20312063c0a3241e4c940c380ff028247bc174808d01ca12bc6fa8e131bee352c03582d90aa218c40628715018e384470580d1092210143958471032f1e7c3e541878536050605182e907b20f12060c82f0e85028e05180c11d69032e8f5829314b5030606080a31d5503060c380c1241606cc917808d030a19f433891ff01460da403b86c502821b241fa81a316f611b423580cb22ea32546dc806903b2068412e89eb1c5636346ad804901d6065a0d0c14101463a1a065c0c1030a19f433891ff01460da403b86c502821b241fa8187034648bc36381a101960a420c3c0a31bfd032e22f84a88147050406091ff004a028c6998ecb1d2e370c1338273276601a472d8e35068a07cc12087630ff21c74065922f2416359c0d3808701d60acc022809a819703040a08e0d0147061403b91ff01221b24334867d0ce20234104826704fe09cc1b780cb034a48bc07e920b059a069c0d98387067e061c17c80a313d60c7c1e581e30f1a023436181d9064247f425784bb08da1674730834515690c8633c86690bd603cc0758d511ad235bc6a6834508aa2adc2f38d60863f07bc2a583848147061c36482cd019619f4338836f011a1b0c7248d891aae389c73692f300920ac40f98241156a1d8c23587f90e3a028a17ccdb51a8e35d44f580eb2599069670186c50d920fe48ff867d0ce20dbc046818500ee2dec23791ff01964ecc17c80910d86069408581191bea37c46bd834503e601241208019138e1d8a17cd1ff1b5508260128d291a26068e046920b0366069c91791ff004a1b0c6908d0d15e6341468482d500d2076402181a301361c5c41887230efa034469b84bb22a234e20d1c02505520ab41c38d1c828300940a0826104c634920c4c0330885050606091ff01220094361867d0ce20dbc0d181a500622c840c3820901221b0c0d280311642040c917818500ee47fc0c4829b03420c7c0a0845f0d8e12a417c431f8cd21b148ff818500ee48bc04886c3034a00c459081890ce20a6c13e86c10cf209bc2f581a1004e040c18580e500fe32c475a831f09be1bc4762431f8d8e12a4378871e83130fac13c818882831b0c04881a50216009c0c2807723fe1b1c175871501ca12a425784cf02820a4473c8dc31df2359c77d8ee701161e6a148c29116f506860d08db885370094692418996f600943638d1b1a66343468e834508d618c40c48d3f0e2a12a20d1c025041203040c291ff0cfa19c41b780770d921b141dd827907ee068c327845f0d8e12a414d41a3877609e413781a308be0eea17cceb516f61bcc2358189068a39143188e6883471b2436283f7018247fc33e867106de061c75a86790cfa083c5bd806f23fe032c0c2807701221b1c046846f08d639c46dc81a1031212a425281a3009e39340fb91eb0ec61fe437b8425006e042c00c8d7b009237c214dcb7b1d6a11ac6dc81a103110a46235818883430d14726418983422dda065c06900d636ba060c0250182032c68782671bb9032e0608025019603048ba86c903120a6c1c4829104d6099c12e82c51d6a0be49b186710cf218149ab8ec485f30e243618e871d7a154456282ab1c550a4614d8389031203048ba802505220be418f825b1a490c7e0128d210d921b0c68b82c506410be6012936322a90a460128d33052234fa14dc0c122ea009468e82671ce1062606082630311063e01a8442831300941308d24819734a41338eaa818f38440768d4a81831b0c06080c71bbe37946ec93b3011a032c0c491511bce12c4079818f1bba37b46e9806b004a343c33c867104e609fc6e886071bd607cc2fb8cf7240a0ed4608418f8d8624720c4c0cb018e379404680c11bbe37a40c48ded0db20a6c6ee80251a1e19a433c8273031e11546e88deb0bd637842f38cf0853737b436c8de5004a343c03b86c7198e11ac3238c768313062401283bd1a1d06266f4933f1bbe05046e9806b276637640128d0f1bce03cc2308721105e1f340c482f8831f009413f8d0e8313377c0a08dd900d637a42308721105e1dc407992e28197373c063c0c10112031c7658e511d16062414d8e750f92032c9ff80f3031e0c7c755418f9cea394433c86710c1e3b245f185ff031e304218fc0251a5209cc71681f305a601ac90285f70f41032e065829b8d862474728808928223b3c25d85511d56009469486690cf209cc14d84551d8e17bc9cb8e2d1d16009469486c90d8639cc16282ab15d6179c3d0429b9d16009469482731c5a07cc169806b1d9a03cc90285f305360bc432a429b9d1603cc7168e73052f0aac8fd4189818e380a065c0251a523b3c2a880cb04fe3aaa065ce750cf219c43038be281930bc432e40c78112030401286c303aa4ecc06380c9019645440c48d331cb63a5c7808ef900d612dc07980d10e4220bc3b887cd05f24b8c74b4189818e030436180c90196454433e867103120c7c14b83670536) (ReplayFast.packedGroup 6 0xd1e1a38661069d343601d849101392b461568ad0967301740ac4ad181362b4459c4d098dc21b5a682c1d30226064a676d35109ad305e60b809a999b17b43854cc980d25002663c2ad03ee2ce2662c061006d068e16882fd03462ce214cc2d103ea0aac14c4cbb898217d42244cb1823e05e264dc323073a0cf264ac2ef0781323607c80b498df466c3d241bf87ee06fc36b4c6d8af602bc0e84c63a27a1b6a62dc58518a70a3c627c5a70dde20f261cc30d07f93066114833a98271b8c36b4c0f8a0215820aec1190339055e0ae801f02ad30162199186980703ec2744c01815e0b325fdc68108dd2fde2c085a697df13b41d2850c97db13ec2364be3846e0cfa5eec43d08d92f463578538977716142d34bad86320eac1a54ba7872a1b5a5cdc39506792e3e21e846e97171e448cd80ba971315f42b04b8783c60fda5c2c5ab23121ae25bdc7ff10020e94413850f0cbe1ae25b7cb6f06652dde0a6846c96e3174c2e8803696df198435c4b6b89f6157a5b2c6890dad2d7634a8b218d722c6652883ce95e7053c19f46e98dd204f40d74aed86360e42575c1ff05412b5e18683f4835b022404381ac958f209c35c4ac589de155a561c2ef07912ade03587bd255e481c95b800f04852ad604780f701c92abe36a84a494eb15b42b24a6b80b602ca532d2d90f6d296e2028a21889228163da807a8f8704143e1472f80d2149c397916f02e127ae02089c781de01ea4e2c57503a1270e02780b29373047c0ba499b81b2035c32c497d8bea19320b5c1d9068a05aa493c11903660672490c0ed008e125c04f477d855607d43be491d8e1201ea1f4c10307d24a8a0dec1bf037a1e3245dc3df03dd22c60e086d6906f00fc03d48338bb21a121f4c3e907d6040c8f981bb00ae0b0405987e30aee1a2c40d48318af21b5a417d26d088d20a604582db23d920861ce833a903f15cc252481b87e20fa436b481982b215e40e648178f16090240ac67308d11f063e0824490230c8c19d480f8b6607ba1f2c3e50dad203601d849700f2202e60b809c90130bac18a480587b20f02401c30d25911fee03880e48ff303a401d80788fef0b7495b47f58aee1b5a3f8c38903aa064a3f2c2e90fb11f8e0aa815d02360cea3eec401088d1f56121801708911f2e26787ae8f930bdc8b447c1a54e11323dfc31b07151ee624b809c8f67149c0b847af85ee196a3d5c03104751ea60a2821f006d1e8629a817a8f3f0d0c157479d840208ea3cdc07b0f331e2c2f447978e1a01ea3cac68d0d0e0e123c6c5bf0dad1e262fc875725691e0e20084488efb0b4496b82988eef10cc8c991868ee71c3498e476d81160aac0fa82f88ed704140f44769a75a01ea205c6f7079d102620584090d091d9e0eb87148ec70bdc1e3475f8dde16921b6c36d02ed1d6e3b58e230bd1072602b81c886db1abc1b3436586ca19dc1b64759848e1d5e9538448819701ac065400b811a002a17cc2d105f11d4e03592048e9f01ac92e4749811a4ea23a2c06d24a51d0e0458c048e8303c426a473b811a4d6a0c8c2df03211cce036924e8e5f12ec93e472b810e313a394c57922fd1c9e25993348e4b021c9d04025804a455203dc06700f501f6033807c80f3019c03c41938112064a120c06b0481027e043809e8533022c14c4195811206520ccc0890331112e036844a889301b4224409b810e026a239c08d08e5111e0368446889f01b4227444d80da1132122c06b048909260358248848f01ac123417180d205c20b6c06902d905be034816e82d701a40b54471811a11c204ec08701390a76045829c88ef023423b472390521f8a390c8290f111c7e419874e8e3b2084404471790421d6238ac82f269117ae41785ea8df720bc40846f9905e1f0237bc7ab0f511bd63d587948de71eac3c146f18f561d02377c80510051bb640287dc8dd320143a946c79032203a2f7c8370bdd1b063cf880c8ccb1e7c3ea464f8f3e1eca324c7f91015191e40a87f48bdb20c42f6464590621eba315c8310ead17c640f86648bdf206c33240198df600622f6c6ed003117ae374801887730e240ea82db077117a603586f48b2f044c0348aae8b27024c8c8458981264602240c095090102e604780b8816b023c05a45678d1217aa19fc68d067d120e04a8482890f0254243425780e6095a153c093054d0a8604982a08547024c15142a581260a922b0c6c30ac1158e36185628acb1b0c2b2455f8d86157a0bdc07102f502ce04780b28163023c05840b7811e02da0bcc07102f105de03881768a3b1a242f844d98d1217b2237c6890bdd11b6345851c867b1a3419e43418d1a0d0219dc68d067511a634386c0833f02440cf419d81220672230c6c30acd01de233807688ab01cc89843fb804a34e21f9c0251a650ef60128d2e8777009469043b5804a346a1d7c0251a190e1e0128d0e86430094694431f804a34f20e4c1bb03910be61d78298858701c457642918dce1b5a0e4c0f7011e02c40f381c9072e0b120e4c0f7011e02cc05881e903ce0b0c372914482eb01c40ba41c783921b540e3420987360b120d2c3ef0dad068e9348768834316cc8b3418d8b6207a20c3c5b103d505062ce859f0a021592068c7f90f39031616f806b03aa4c8406291ea818f1b3436a83f4818b1d7c410879880ff0fec36783f280ef028c33e867100ee))) (q (ReplayFast.packedGroup 6 0x4fe232ec0d901ae19723b7c49f0e97101c240474387120ab43a18193000a004c56847438e9648e43b7871b0e86001c04d4d6b8aa20662568c2d115a1359e0e9811302e1359607b81b50161357e20786849a9b0b641244d4b80be146c2214d47836e0572543c1d902e1298e58c86ba943f2f0c4fac637171927565f086371829261e638863f15fd25fe31b8c5892db18dc50c49658c6e2a0a4a7c94f12ca277409d8a8692cb04cc09e8a1e929f27d45318135166d24664278867027a215a488c911110a04ec4484911826a04cc46949098d5e1a1247dc6e522e523ce32f86611af5170e2ba85c291d70e0c459461b8b9e186a471c32702920cfa46ec39f015e0b2246bc0a70951233e214843b006d062600f818891970eac1e748bfa176431431890cc916f1a94459c6e308d122ae4558d60915f023c0498237059522ae0478093061a08a416348a184520d0244dd0eb1f760ab487c48978fc214aa447c1352391186e30d918691170e5419d488785663e92441c169208d21de371862908d1218e7c682b120c921762f886ed0a1921662bd84a890ab18fc46b4571904a473405d439190c622ca0d2c91107060e442b889331abe22bc1be81a510aa15e442e48559156215418e88b7027621620d2c37d1156215418e8697034a22dc438c13b10d106961be868b10ba0e640d2881890bb0df44558855063a21744414869a6160cca431c637117d214618c8133066515c61c183910ae223cc1be8863119e0c64428888f10bb04cc42cd24106652146467831910c6023c0488399227220948e68333025604ec0e78579123115c61c183911a8e023c049809106fa15c41cc881907d60f6c42c8d4d10ee0df41cc881907d60f6c42c80db012a023c049802f10a221a442e887105663dec1a28f9a90e340e41a290b890bb095c133885c90d3023c04990df05663e9a42ec5f303aa0eb442e8fab1f463c5c3a48fa890bb17cc15980451e82438c0748a5b21c121461be863910a12166047829310ba0e244ea885890bb0a4c4c388599212214647192410e5915c61be89111a8e034c016801d02a621441f583db07ce07a4450885d10d2359c42c868b0ae20692434c02d003a054c047818b071221c47b482ad1ff9217606981e907ce0f6c1f5802d003a054c049809110d2232c42e81331b063f3c0c588fb0ad20692434c02d003a054c0478093012221dc0c58d6510e23d8c159886890e3216443e887102662372434c8691ff23f9c1a2825b1fd521de7c4901320de41c41a282b320ce096c830485186fa0e0c1c88d4710ee222c4288293113521464438851248202ea428c8510126216480d81690a7a225a43bc02d003a0df40a9808f012225b46b5837d129e00b400e815312da0a4c47580950122352c2b2856310fa25fc275857d12ca24246c0887691d700b400e815312da0a4c475494f805a00740a9896d0526253c016801d02a625b404780911ad73e1415682b120ba09b482c4d67811e02447ad82ad05623f441368fcc929f23ac2b6863f129d359604780931f4606a47fa49d585620aac7d8498d904a47343964987811e024415882ab1f1525b60498d6512da06a47eb496d811e024c7c9491181b602541e480a291d7263444d48d78c72253a449c4ef0a1d21f604a80910ad635d2434c87d1f7e0f6c7e448599126235c42c813d10d1235e09a813311ad224e42888870276224a43ecfc507123ef2230c6a323490e4649b8911072223ac452818b133221f42b5896d1ad60c7404a8091027a0ccc3bd8781227a1bb48e489870a02275423083b11acd21f649b839111d622940c58999122202540488d4b0ac615944c3857d09d613ec4b68d8110f936263c08d858dda47226c0c6a302d204d4295919f0a1d23ae488831d07320254047802d003a02441be887d11d620641ed83ef014636040e781590d161b5a6c0c5790ade25b44cc84ef027635ee2878d71866635a637987de9033023c016801d012220621c8c08f005a00740488d69114a0e641be83911ae2231c6bd83eb103320640e34d7b811e024c0488d7b13820a4c7c482b320dd35ee047809301223e1c83082ad20c50e461be88eb12220c74108826d0e5a1dec92183911af6231c14989c09af70e640478093059135d627d85649ae30e646b7c08f01260b2a6b4cd691ade069c047802d003a024c048837d10fa054c47581331eb63f341588fce9adf069c047802d003a024c048826d06fa21f40a988eb02663d6c7e882ad1f9d35a6463808f012635a44638397011e024c13682c89ad70df44754d69861a0b1a6abc39b1aad359e2be91b09abf0e5c04780931abd3596049809120b5296e25c8a5a931b062c4c64d61937a18e44614d5f861a0b226adc9ab0c6a26f26abc2290595354e34b8d528e0b468441d434b8e0a0d2a6a9c34b0d721c16382882c974f1a345d34d51905644e26a6c6391211352e04a80910a0215926a4c697063a0e8c8d74d47805a05d261cc397187134fe36a83fc841b016c05a420b841608343424d3d8afe34e63f487ff0b4d34de25c8405089e4f4c23b4d338b62167a697c10709d134a603581f30bd512f625e84050bfe113a692c08d09761c52690c2df03ba4ada10bc1f3042d347607c82bb0169346e34c86dc9a2f040c0724835906a208a689cb192271343e08280f71ee10d3e2598a050899) (q (ReplayFast.packedGroup 6 0x462435d46338b96190c3194c538b0a0e9c6294efb861a0b3277cc15f0a553bde09e8ee69ddf18742b34eeb8c6a33ba773c69523b53b9631a8ca49dbb10d42564e079c0e44e276bcfff201a1b648044e7b8bf239ea769c22d0a39293e1168566948b291431a8a4e9d9f18843044ecd9c8a2a82765c6270a393b267438c4c9d8f11743044ec58232056a75cc635129d3a1e31a8c449c8b18d454e4e358c6a33526f5c635190935ae8dd850e8ea3209c3a84d21937618d44d4497d96ae18d45ad479781e21e5a3a1c2d50e851ea611787a89053075441442f981160be2387c0f10e1d22ee0798302901b01ac690434f81e20d3a397c1db0e5d1ee6260897c8a5b1a54296479f811e3a1a39dc10311751cce0228e348e4b01ac72246ff83ae35aa10bc03f042d0fce07687b887df0ba468b43bd81da20321dac4b90e750b7616e8732875f16fc1f743878af637aa17fc3ab236101de0748724804b00a406f82a7004e477c925807100de0ebc1c38113077a00ac36180e1275e0fcc25c807700e60ed4169802507f6168428f81d301460bfc37f879f079122be1cd88ae9d6b17fc6cb4eb18112022c5764eab899e0bc40724ea783c6170a751c6810c153a7e19886630a193a6e0778d969d2f1a0c1b54e9387b60eca0e4c3e903913a3e200844a9d1713340644d979442365a6a6c1f71a9931c66348ce90c7631c2634c6370c6a31a2296c4ed0a5933e634f86950d3633e2395c03b0e553a1e03780f50f913a0e0f982df0481270e07a89c29d0313ec2b04e7d8bae00da73dc69123ce1b6a2c9c2050b2539e602685e7083d39de265855d0b3939d608f92949b4f0e6c6d3465583fa095a329c65301c61952739cffb1e3609bc7f44e7183d223ec0f34d7b8bfe35ea38bc7190e2e0862736c57708d939a633686670a7139860da80b29cbf13bc28647078e0e1b6a72dc75d04850fbe1f78df49caf16b42a78598833f15740cf4e518d1223ea724d11b222218c48744df783b6149c0b645bb83b237da2dac5b50b75391604581f70bd939068c38e3b8cfe11b233dc65b1ea116ee2dd86d6804b15f4070807100de00ac013867b0ce21b0c1d793b923be14e4293802512e138e638480789c6b0acc04f4e2d8b9e461a715c3a50a210f961f683e49c4f07cc1204e1f80e219fc33985388de71f7c37983369c371a0c33b85389c2f037c37283c6909b12fc03281db0a4e2134664c0ef05a61c546648709000a01e2709c1f70ea520d616c92b4877720d4495407780de01dc1dd4e118d2e49148d34e0d804e006c346868b02b101de070807300de00ac9dc807707e5382e98580ba9c0f20948e691a683f707ec0fc85ee9c071ad42f788229bff173c2b34dfba6361d726fbc2df278d18368e683368c13183433986089beb03540f74df1807648f26f6c011089d2f760be8fde89f313e42bb8bdc9bd702bc2564de9868a0f3a6f3c4fb0b3137861ed81ee9b3307cc6cc4dd59352373e31e88c09b630e9c8e94dad880a11c24bac8c511d2084c4d645718ae21aea47ec0d503de37421bac62906e90dfe38080ba86eb15142a48dd51b6225d40b48dcf02fa36b406a81ef06fe134c03780270036119420988fd1bc20dd447b4de189da46f428848fd804e006c1ba88fc92eb373c6d88dd502fa0dfc269806f12ea1524232895b0826169c3bf85129443005c0038a209bab36b406a81ef01c201c42cf90229b9f36b46e7437586ea05641bd8dd09b6336c46dd8dad01be0f1c070854510ca167c43f885b075644026d6c3831b5a1b8c31484690d4a375443a910b00e637848644de5883e19143854de38e12486c2234dcb94ca02726d6c6290dc60dfc269806f1bbe15142a4846508260e0c234868f0d4a37548858dcb1b5a37862fc91189b5b24044b1897b09da05a46d64ddf8d520de445943758d520dd46d24ddda63e0c026ecc31707420dba6eac0e10d4e167a6e9c645083937460388dc700de3cb26e6c027003605541ce81589b8f3f640be901e9b87092457881709b8303540f7839903d1318e0378f3686ff21e407085450b3e370c0388dc706fe36ec6e08901110625ea1bfc0e10a8a167c06a807106fe0e0c0f7902286ff1af407085450b3e21e46e18dc70a9201bc013801b1b9a373c1bc837f18c605640b48f1d12b604ec46c4dcf81c2167c06a806f03de3cda6e6c0d5004e006c0be838303de3f8c1c081589b970354039807100de009c00d8f3f206a05f48648ff3211e05641bf81ee9b8f038406f80730be6196c6e290d921a617d486d4dc59b8a449c2fb91289b8b17e42ff912a9b871afc22e911498c701cc47e88f91226240434d860d0b4a19043fecc630ff9370607080df00e61a9432c860c8ebf1d7c41e4dbb81be01cc03883650d5222cc1e24db190fe1af46d84db9875646c41e686f7107d36c6039806f070223ac1bd885710ca216c18c83ab0d3a1b7c41c883f239a1bdc1988db1079931b61cf8c6c9b6b47341994db184220bec1424919868a4282488c9111231245648a88cd0276217a6d7c56f0dad36b6295919f0a1936ae0b489009b4f08dc5fd833a9b4b01cc038832306d5367e2768d9d233e465a6cec13b23911c3e38787bb26f2111a6ccc2d30ea5365e3a282429b2346b41e74d838cfe1a0c1074d8183e635ee17082428f2f13543cb87d09aeb03640f74ad185e6) (ReplayFast.packedGroup 6 0x2c761d18b1ca4df066c937456385ca0a8a0a0c1410ac53ed68798fb5056642ca1f9c04707e54a460ff82a4a51f101c01b528d821a05b290bc2ef054d47b60bb836a8d3333e434c4c1f85b6307a0a2c39d028933fe8f68564983f0e2490b4b0999fe2c225d6c69d17592f3660f83a3179945361d383ce92130c8c484436d86da0d925c1c56f0a0e066c5c192050ac92e0e2b792730ac2120c0cd820286971a441a591b8828b453493d8144907720ec5c1528b85ce181a0a2c14506794a2601e8078a50f0dac941c1230d094a0606b83c499ff33fc1498c1e9e1f1abc787527f8ace1a042e885d3067e49f60a28036a4f70c94193803697b30e742178bd8a2830ca48a0527180e6037c938435386a61a128a0c32b006d332634891408e0f1a443834c9980d633225ecc14f146d2e0e5ec83b117052f3e2c28c98946f238c19f8325006d269e4d3899d0afe2622518c0af10b128a63418366944f289c5188587145128be51b857f145d2de65e783b116f120ee1d583a716e91c86390883a9a131aa493c411d8aea342208dc11b023a1a1282ec13b20b949e61958366a4eb15ec25552738ade157a491c9230b0a246a938c071078a0d92937c5070ac132b63498cac961b2c341d88b1ea4af00b492b526b8d221a5465a52698d221a5c5e552638c262d6234cc699195549861088280a32b161c8ca525f97821ad292ec6e5174d46562799194a4af00740ac91e6a4ab2c141098b5ea0b30eac82c8fa28b4303642d05217821e485a929c457050939f62ea8e7ca3e3175c8f8442b885611b22c5c69b02d20bfc2c5852a9faf0a3c7eb883a912f225c4115251843e08bc01b524f8d5a0954926c5d50c1533ae57c863919d5492e09591c8a4932bec26a4aff8c7a18d457f4b018c7a18d458051a181e64b828adc69722b517c635183190be1155627991a10aa9491e1d291c8a4870c64920c13b066546d662786de8f5701743d5519f870646d269ccd39225d2bde8cf86390c6a2bda3fec7fd0b4d325e2c08585192d46ae17f91ab18e548ee34d869d1621289e2c08585144d31be1e78c6f066548de8e6873ca3434684295523589be4b52919c12b0a2548c62bf85a68e4713cc2bf8723178935c609d8d70a45f072c0e6922d80ae05628a0d1410d7148ae313922584621362910c14b04720cfa90fc459050d487602d81cea43315f429c521384b6182a908cf87130d482e31288eaa1bf04ec86f520982760cda902c4cb090547fe09d8892a3ef1aac30551f1849e182a8ecc6ad0c15462e34b91d91cbd2aae8c586b8954f2a9c5554ae5991618e457251ef86321a5c1a451ed8996167a6cfc5851b3d2f0634886970d262f028cbc17706c92d362e9822108dd2d1e2799196967f2cfc5a6857f168d2cfe2c28581167d47ae03780d501c213a4232481981a607bc40c51e78122023c0e751e583de07328f1c1cb039e03dc0f74feb9fd612aa8efc2e50541476e2088036a3a3101c2414add99fa18e45834987930e18dc31c8adca39f332c31c8aee98cf33ec31c8b049663319c59851c18c722af28dec4eb0cc646f230dc4370c3546f68e0846ca377187c23451b58c3e22da8d9c6b3154246be8508cfaa35b4b2423247238fd61c8c8cb51a5880e121a8d0c7230fd5467e674863d15fd324e2c08c92a337098c3044ca18b0e1604650519182563fe28c4d2c9095946062c38c9ca2ff250435c51798ba608842b34c5d8c6e31728b9c56b09f601848b5c05d08d945a617d83d2a027404c35a51678276143a8adc319103a472a8abc13b1f09455607b80b0a28b199c3358604a26335c4289512b8c921ef2893c5850db52b3e31a8ace95c70c6435085ee95c32b84571863d19052b8e31c8ae195c218d457151158d5a0daa6b4c4ed1ad2469a888c6ad20dd1bae3759138a1c70c649864acf8c722b3a870c0970361437e6b88d9c8fbf1f7c3788182a1b705a43ef86f102fd43661bd8468a173016405c4d5f842631ce18c8330881b10346af4c678c6e18e456f4aa78c7218dc5534adb899a039256ccad918ce18f431d8ada98cf2bd431f8c6696632c0431f8c7295b318dc31a863915b12aae555863f1661428609e8f8498af18dc31a8c56a0e30bec162506f84aa182a7c2c8f31f091c061d58700a0cf18d458b4c218c6e18d46105063881e1762830c673230d41762c291b2a0b71aac3025059881620fa80dc22d05891bae18c86ea9ffb47347fe5013904a1fa48974ffd81760ccc18c8b6c9df70e5c77d4ff99e2e1ae27fac147006d3fae9d784c509593f9e2d391890d69324e2c28c9296ef15dc21f8b768f231e447ebc691158d3f461bb83649f9f04640a94eeb9dd633ea7e6c3a31a253f261d58d12939f273c4d0858513013f160c28aec9f7b00cc01181589f6300c48ee4fa98c6a33c219ac31906693e9e21983869a131a1c6844fa59aee1ae27d1c69d07561b727cdc40f275d3e4e08281cc9f1b0c6c701c5cb0d26380a7c5c0bb239e24aa7c3c4330c353e1635c8d6b904a47341d28d6a9ad335a42874e2d8dd61aea380c701234d186630c8e2c9ea318d45ab4f418c86322278ec64316b13c5e30688249e1f140c34247e789de2b143f3850c9e1b140c0b98bd09def13b477b4f098c6a309a4a1c13512853c1e33386d69dcf13b47734f03a3b2144a780c13b140d304e3438c129dff)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25bc276813b1b3a3f1c7e58fc30fae1afc2f785c50bfa182c4db46bd8b020de44d0884913a50de63bd858101c2167c0ad89a100e20de4807890f11061af436d8377208d1b6e037817d06ee3d3235ec86513a61a6c039807120223fcc35e83db0db60dba432c07110c9220e06a807103de21966318fe302fa408a1bcc9a106ea25c47f7837906f623f21bcc02501aa0de44d3477b9342009c00d81590ef61524807477b86ea272a36dc0730d0224d405d877b227a1b6c32085ff0c1e26d2424c8e9063205a497487fd8d361c1414746bd80e21af4441890e8d7b23a44e9807300e20d941b583a1062e46fc1474581934221ec97683748a674bcc86445238636248a0adc15b0b021af4070851f0b3e429c2918df482b7148c2c086bd01c2147c2cf80d500e6056c0f7908e82b71af42c0837502b6274c291853313421ff448783ab18b51ff634786ad136a17fc3fe46bd82b616041ba88488b03056c2c088490d4e148c4d080d5004e006c2a486bd02b207bc6e892ec9093261435786ab136a14f44c8458182b6268428f900f0a461aa44d085851226147c06a807103de4bb40b486bd203d14ce4d0894906ea1a9c4a585851279056e291802700361acc0ad88650a6624f4357853d070a056447e45338a46056c29989a10b0a252a0adc5331342056c424886d0b0221fa424c53302b6212434792eb0d7220b437b86b30a4601cc03783d305f60e1447e812b24c23fe2424c6af12e1056e97586b30a46009c00d88490ad615bc0ad81ed25fa37441c286af0a994bf642790a112cd2126299884925d54bee108828490931a3c4d086b9105a1bdc1e9882b0dde16ac0798065079e0b540ee84b50cea15f4412878f1092157c070802b1c66122c24152eb8a662684359852325d623b446480df01aa0eac1e381ef070a4252975c6af25d6236282ac93d075623e26e0d1d70e0e0b8c84790a71e6e3e942608e7b1d350c4626081f3062114ce4d0868f22fd148e4d085331b82148c82a898925f3250489d50559b82415429187070c8201cc6e086b30a663b3c35850558a46370403980711fa20e848eb4905920a18e44564f5783162f127aac06f1eaa17fc7ab4d53827a469a424ceb11091045608a810d0a1d26be18c92c2929b4b0c44a489786360e32291c89713423704299868f0cea25c4291898912460c6c97692c310d22254095813b0ade256c2f0c46d086210dc4a6863b12f1148e6a98523134216146e0853312e2225c34786730cea44ec41291cd074a24e418d872d01762074108812b20aa229c2b7895912de461420985e108de26ba6a9c89713423704299867512e2354c2c292ed25ef44ec41283a5239a36744b7856b25ee04ac4acc46d086210dc4ac863b135d4bde05d89389aa714cc6e088971aa623e44c489a10d1e19d435c8825239a1e3c9768923017604ec4ad898912e215f403980710ad615840c2892306360e341d08fd09aa7262418c8d530762248a82ac13325d9225e4d0853311b20384038859f11da161444b904f10ae05a488583771191225e4d0853311b223b42c280e10b3e37040398071112e40d482a892b10561bbc4d088d9177623b282ac8d911da161442b816911921c1c35685f511c1225e34780731cf6238435688c9112e149482a86110c121904383505580e2188482a4e7b8bfe39ea44bd1d7068a225c89d52f380e20d1482352f186ea4bae2c288ec9b834bac6e085330a99370629989a1004a0354013801b06ea1af44b8815925da269e6e88dc103d215bc60949719342269c2c2858112e14bb643f858510d54bae2a489caa5d30ec449a500f93a616144c24fef91f2161448945338a7a14ca68dc63b135123d647a863b11fd14ce35586af0d4e14cc4da899191d225ac013801b10f6056409d890f13a6037c0398935079202ec1d8877b1fde403c89e85ff1a3514ce47286af0a6623dc8ab885a8a671a3c35c88250f1e47349748533132220941d2896723fe21e2299c5330ade303c0c2892f01764bec4b7813b10fd4ba648891a6a5cf1abc1b98da4a5cb01cc861852721914b8e0be8f38a5c301cc03892dd8d0219cc1b5491d807e34a448e52db88ae11b296bc0f103013336666807aa5ab02cc16651d980e601c435691d90d020dba969c6ad1b494b4671d846ea59b0bc493ac20b054d1c3e259870e91770b5c45d526f815e49d2927c621249d48861ce92209d4f1b94753473381d61cca92dc56f24dd1d5e08b8176852b01a492d41bf873206fa065c29501950c462ff87571af50c26188830901c935c66ce831b1ae130661cd8c18a5970e6c36b51cb8d2a472a963c10525dd4b1618d92c3826621a295fc2eb1a2d4ae667d863718e94796048808f23c94ad6047809509554ace04880950ac905ce0b9836aa55b12ec2a88daca55719d433b8128a55310f48c340f581ea02d2953c5d1085e461a3a1c0eb0e854a8e340867306d14a86913870a8d331a4434c46038c061a124e2c39903c627125ecc44117b14a7627d84ff23b933e62e982250acd32fe06b81ee994307440e681191671315602f8158979f32845e78cbe979b2f3462a4cad99f232b20a2c2390289371e6e38f2ca53710f4256529985560f3294bc42f09fa11b286ec6cf03a1221e86e888721593ec67d882a0a3cb034c8f2528f812a4a3a94ac3ab074e2ac2949c4c70b3d) (q (ReplayFast.packedGroup 6 0x30d602d86890d16101c90e4c2d891a316a0c7c6890d1600840c74beb97d617dc2fc8ef497d7399c2fa8e5495f72bec26b4919802a111a2ced025123242420a0c59d028203921f3c5ad020a0f9c0f7419d824a06725cccb9917d60e8c6164bf597ea2e941d18c34974f2e9c1cc81569ab7053c7d549539ab6254c6b049bd84aa0a224a9c611045a147421989bd0c6e254a7d5c39d0af2479a7c4c2311cb513be27781350a1d355e89c91a3226511ae149846a925b023c0498d5688d702540478093012202647d58f8908d6062c49653398aee10f495a44a9812a023c25441418d86037404a809102814cde0898828a66b19dc3408604a66705f47ff533181b6034c18a532f84ce182a996c4590a393a8e33b8ea29f8305a47e045699ebe179c7b545658ad2159256bc39715ad24ce12a860b0d020d9a0d2c3770349230e46189bd052624ca86cc62921b14cae01a8033065938ee2bb843d1c762e3a112c5d3044a2e3a994c4cd0f5d28f6343868b0d1a2d7c51e8c8e93fb27c44fe813d13b141be335866720dd4c9e9318b56a64b15742cc532181e203bc74c4331a7e6181a0b7c10d02dd07e60f981f906614c7e0f98244a48b1a5c9228c72a63301f498ac7b50d794c4e13a8d22a61f1ed403e530da4361eb28acc4b322b21af290ec49f0885372e07686bd0922372a3a5c6d10d121b4c34584070e96110c2ae921ca6170764946530381e24c0a546c6870d16323a534ca8d027629a2984c1750062095a983c2c515ed4c16344868b260332143098c88947b04ec5294a2f81f20742513ca27145e28f297fc6ad06dd41c68659049068a440a1e6c3a322660f34146907090631a2c1cf88308173015c01b814701714afe26792bea1b31aa486c52fd870a0a0a792c0671e494bee07780f31e693c96034806d1e494bde0778fc2a31b1a542bf918c81eb013c07a438b87620c741c552f3899e4e92978c57908d920461b98810a5db024c17892c6a5d71b4c36881caa5d343f42fc90bea5af0b7c123526188fa1042514c6751451476616985f91d0147162fc82df0eb141ce045808920e53ad62608eb49bcb010420184931bca46fe074807aa3530bc4153519f86ee09541414717808a0acc38b8732a21700c40a9416d822605b2871c1130329429e1cc81cca047082c15050118a9e132c3a54fcb89363f2a807c2ad05a20bf27f1c405097211227e5c4c523a10e3618e838c95932ab405d8ac8834707d415581a29bc30b646f04fc385a20c0a7aad0c3068a43f2793c11f02ed3bbe02881589d3703f40f74e81956e112473dc011002e1d4a326c6390c99103e20785650ac2136420392049cb7173c7774df580d201ac1a64de18e4a396a6e2c11702f1370609d8db498c703bc6ee807a98b712c426b4c0380c208ea40ac3810462300c19d86cf102a159a601c6810acd2d1e09a8512934f053c64d440f8cfe15842b2840f24091f7e3ef8512933b132c24049918aee12b24a4c395129125c61ca8231129125661c1919f1bbe1154141494b86e247124a4c3711021250607984b523f924fe030928e927b127460149238bfe17dc88648b185a63a6a382c69d0e0a46c2441c1e903ce15cc40d4877838622c2424c0f309ad1ece03393328ef703cc18084d70cca1de236dc195254201e235fc09305da039235ec4b9080a111a0cfc11f033d0f5e1f183d70dad192e0ed87b28bf715ac74045c587321a2c41845818d2e4bec871453381aa3782291c77723d513de34a8e0a876f11bc439437991ca0de4291815b0a660edc2c089a10d6603842cf854d0b8a13dc48545c5a27620b437b869500e601c4489887f06ee252c1e783a106de1a0c18b92c30b8a21a22c0c9a1227620b437b80e10b3e16041bb8df50bf626dc4a58621079e0e848ec45fb8d2a01cc03785850e0e190435e8dc1127d16067f7891312021c1c32086bc89ef44ec41187e1227a20948e6869500e601c42c2828f0e0e0e8432082e30c960dbc18b85fb0bfe37147aa904f0a5211740ec84f7224603c42c0817d066516064208294876f0c641db85808bf701cc03890d3206a17ec29285ee876f0de44d0852301c2167c038806f076e21e235ec0731d9d0ede89d8823227a0a3c1db85850e0e20ac377873f0f0a1a540b4834d1e4e413c73d84c11b2e4b5c2d4458186f2148c2c0887e8bc31ec420f4581a276208c3f086950d6605a42a6858125ee25c45a3899c8b0313ac27d89710a5514ce4d0913b104644f435980e10b3e01c42c085330a9a21fc0b4904712e213ec97b458193421a5435980e10b3e01cc0388581122615341b589390d060c5c43f8e0b2586171609588a70af225622c0d13b104644f403980710b0a0a3c383910b21920e843208e7b06ca3b3c480453380e61614299828e8a470de446c8523025626243488e0b1235148e1bc89890a4626844a091b88a471acc4b8854d09f615ac2f0437986f226142918027003615240ac452386f221ac1bc898511b2148c09d854912b5148e1bc898506ea25c446c898901c2167c0ad85230b0221dc1bc898911b2056c070859f130a0dd44b885230706160647c8319127a4154637452386ea0dec06a807300e237441b2836b03d2148c1d086830ade248c2b0818523510de64d0837925e223a21bcc77b0b02056c4d0807300e20de4351831902d21af41ba85850a92) (ReplayFast.packedGroup 6 0x1bfc78a80ef1eca3d741ef92848dff09247ae46d9895e11222c8c11f1eb6042c01885910db248e43e384cf099a1bfc7b947c78db248e42c88647023e3d6c0808f6100621f1c2f98f6d0c06075416d810b00660e2470992cd833212e47bcc54f275e3dba3e3c6570b211bfe7b786ff0712180a241d3af090615b42b046d98b22047c7ad81d501120b6c0808f6100d6191c49d84af0ec200c432b85f3106a180a323c027005a039c9af80e509923dc22c8c11f1eb607540858027005a00c47bb8f7901ce4d7c0728f71098e13147b68f731ede1b642a885910f8e0ed43014591a6be3dc42638f73098a3dbc2a880c32472191c0ca8591034e168c8b88f5c9ef33ddc0808f611ef217fc7b64f79823e3d6c0ea81011ec201ac16d8031054e3d8c0fb83891ef20a743188f6f1c2600cc013802d095e12dc24192351ee13de604482db257a47e43c4c4c11ed904068158100879313048d18f150f72099495885f51ee904067b68d411a86048c090803104ae18047bb811f1eb60b6c08087891e2a0f24018935f01de3dc47b284c5098e09947b78f731eea15447bc8603854e3d8a1e4c78907923c52080cd411a86048c090803104ae18047bb8027005a03943018f15234604047b84603805a009c07280e7024604840188257023e3d6c16d83c99a82350c3008f77098217cc0448bb925610d8e32581711ee6147c2cf85b11eb90b6e9b782db1eee0b5c9a7435f86c605c216dd36f059e042c0188603099e13347b68f731ede0b6c12b834306be3d64293864b06c745bc35e435f80624dbc16782db04ae350c6a0812306c60d7c7b492cd26d10b6e30185f3099a3dbc2678f731eda4dbc167810b00620a9c7b182db1ed20f2456883430e5e3d62301d36f059e009c016803101ca0a9c7b19345267518063008602a6df3d8416c8f63059e4db601882a6a6d707745dc83571ed1359e17085270bfe359a9b4c2db1ec54d9e2f987271ed94d9625b82e3256d4bbe17592eea6c71d94914926d0e121124004807ca33709f48cd429781160a5a9b0d2071a994d7e078935895bf2b7c78a535d88ba3dd28e2c3450bf2149c8e280170f814d6e07793599eba092478a535785ae0c0a9aac0ef26394d4e293844ca69f4d2c7b2534d979a3dd29a5c2611ecd4bb607887b2a347098c1358f650c9a3dd2124c2490f13099c7b3424984923db22b4c0f3185909267b08adf1eea17e422c8f6b08021e247b984bf08921ef490388351ec615a47b3827304f23d7c1248f648ad32b7c7ba845f1ee215a47b6512b84f63d9a6e1d12b0c2d0926178809301fa01bc9768f7119620392009c1d900d20d146e192b7055e388c00982489b8700340078dc2a2ef03cc16782f305de3d847b186fb1ebe20d48bb91a2a6930b3c17382e91ec23da40fb83451acf09245788d66a68f3d641af8f68a68b4d1478a80fd1eb94d16073803f00f61c449a092591eca4d0e16891a2a683040c7ae528382424a0a3c5c78b00f53c3e7bb83d90ec505e628f852702f12df60ed81d716f939de1798d431a8200c40928e770d0a3c3c35582569cef00c417986011cee095a99fd21b1cee11547b685f308994cf64028f66a6773d9c12d8f5e83c307847af530981160b6c95b4cc584821e2c98e4409881233127d5cf6706b23d623c4c06f01fa11647b5845f1eda3dc420084b308c63dd44a98569099e039416782f105ea3d8c3c48f609a4b14d47934cb183e60b4c07984cf099a3dcc7b7808d096601b465887bd255e481c95b824103b6075c1a18b7d96fa3d62658c40508c611242fc8f748ca301b47b280f3007e01ec384921b245219447b082d303e6204c1208f770686133c2668f731ede349435e81db03ae147c7ac8cb11eb519467b280f3007e01ec384921b095e19442f987b91eee133c2668f731ede023435e851f0a4e3d649848f2706be3d6c7b481d51f55194623a8f6f099a19447bb529581fa343c78a921d807e48120bcc1791eb14816078807a9efb3df4224456988b23dac2008f770c9a3d941378568a3cf03cc26d4bd38c9a3dd456f8bd31e29468e1558300a0570d647b346518ca21c9a2b4c5f50ad232ec7bed12b0c293de620283b50f8a4abc65d4e7786aa3d9a709c08b1c251bee37d881381e61dc61708eb48df73c540f0c2731ecd067e3e58f6903aa07647ad8f59033e078473b465188023dac32684571ee9193616b80f30ca20c042fa84b30df6204c32646fb85ae03cc32883010bea1c7431e86148ca317d416b80f309661dd43b88779255e1bec3328cbb089a194442484db07fe10142c2848b1ede48147b947b99eca0b5c0798eb51ec21ee4606c25b1ecd1ee67b28bd31eea0b5c25980f31ebe00fc03d87090e261bec33287b90c6e21225e9c2d701e63ad47b08bcd84d23d9a5dcc175023e05ec7ad81d7171714d47b94b7d93723d6a5b6cd7b1ed92b7e13f8f6695ab17fc20084c1089d2b365c58896957f2aa455f863d15832ee462383a318192afe31e8ab395662df41d88bd295670eac1d38b6c955329645598ac107622b5252cd295157e0e8c56646558caa0a2a41dc83b1799295e89c8bb893cf279c15882ab1ef9279e7bc82ad2055279631d8ade93af275c4f28a590276295a4f2c133026a2aa24ebc9e713ae04f44f24fab85aa1eca72ac4011975316e7888ef10bfe398a030c0610885))) (q (ReplayFast.packedGroup 6 0x3dbc03c84cb0aba12043898599091619942c8c5a309a90a56034829526ea4c441a1926d0012095c2f98726877307847b98027005a3dc43e18f5c85bb009c01680e726be03942638f7083c307847b082dd26b64d3a16ec2dd07720d0c01881e11ec20bcc12b8ac31ec6022c2f981011eb2076c7b6806905b64dd49369352877307847b082dd05e604047ac81db1eda149c16d810b07720abc04591751ec50ee67b6935b0c8e0ee47b285a11eed0b760f08f611eda009c01682dd0b22039c9af935b1ee23d9497782e71eee0ee42d0c5f504ca3dd22c8cf691eda042c0808f5905ba192c93281e11ec2076c293806905b60abc9848f6305da113a16ec1e11ec204047ac81db1eda149c16d834326963d947b3935b04ce096c78a8f5f007e01ec38987c70f6649b42f98dec83c30b747b28f6d0c063ddc2ff859102023d640f085a1077116467b681011eb2042c17282e91ec63da41a285910c95180e16e8f6502023d640ed8f6d0a4e0b6c08582eb0c8e113c15785a186861812281c3df0781113e018808b0c050e262ff819885bb4d6c0f0c1011eb2076c7b6852705b600c40cc85ff1eee078404591a91ec507860808f5905b6076c7b38f6d0a4e042c1578343068a1d8c7ae4199956e39ec22740d1805a06647b281e1004e4d6c1c480e51eda03440c3c4b316d903460688f6903323d940f093bb0112061c7b081011eb2074c0cc8f6526b60b742f982db0e9d03460cc8f65030e3d840808f59068a03420ccc1991eee009c01682eb0c8e0e249a080e4871306647bb81011eb2074c0448f6d00d20b6c25784cd099e4dd47b78f7324da140a16ec1991eee04047ac81d301123db403482db1eca4d6c1c4937524da0b7426684cf1ede3dcc281c4050a4e111a16ec1991eee3d940f0802d004e0b721c4cf6503c206647bb8027005a12bc16ec65d01c90a763e58f7281a307849ad8031053a0344301429d9eda009c0168d9883c34d6c0cc8f77030e3d840808f5903a63db416d810b0066038c17b82f11ed23d8c1a28389053a4b340684199830e3d840808f5903a63db416d85ff098207840cc8f6526b616841a28a591ed106660f080e31eda061c7b085ff02023d640e9810b05ca0ba47b18f6903ee4d241c483451ace147c16e85a11ee61d749af92271ee2395c0cc41e19eda061c7b085ff02023d6428181e126b60ee47b28605868a4cf47b441e19eda13040c38f610bfe04047ac81d3011201a416d892926ea481c93685a10c0a3d940f08d7b1e2a005c003844f02d248f2302c1011eb2061c7b08f671eda13040e982db011201a449492070bfe09b46c08f5e8b433db426081011eb2074c16d8089030e3d842ff874e8a073db426081871ec217fc0808f5903a6022416d83430e9e0ee67b681011eb2042c013802d01ce4d7c0728f71098e13147b9872f1edd061e7b681011eb2042c013802d0062061c1dc80e726be4d6c7b88f6505ce4fcc97787d904ae13147bb8f73068609947b78f750bea1cba1dcc185030e0ee40808f5903a602247b682db0a063ddc7b3826904ce3dd478a85f52561140e04481011eb2074c16d8069030a061c1dc893b22da3db4085803105ea095c1a1864b1ee6133c1b143b99eda0404013802d006212bc26084bf1eee3dcc17a825701ca0cac09485070a0616820c3c605269903467b681011eb202240e9810b05b60abc2938f7300d224a406891f9244e1fc41dc81a70796061c7ae4605830a3db40808027005a184430282f515e2366625784b301ca2db66878f5c95e304040c286110c0a0bd432385f302023d640e980891eda0b6c7b3826725623c52302d2ab266a181433f812894b30ba41778f651ec64d6c70947638ec63da23f2c1011eb2009c01687e5020e3da49f983451ec11d8e1ed87628f8f0b6c22a8f6301161eca3c4c9eb1ed518be317807a8e8f271c317c007048116465788d4c88ef4d2c7b0429d8e8e388c0fb81a3868a0902080cf6d02020a747bb82f51ec211dc1788f6303ee0b6c1758f65048617e47ba82f71ed217a47b38343023e3d6c1c4935b04ea3d7c16382ab14b2068a23bc101053a3ddc17a8f6100d6047c7ad82f71ed20bc47b1838905d63d949ad847701c6022416d810b00661d747119227259a4ada14ec29d0eba04042c88f6505ce3d84172862e853b047c7ad81010b223d941748f6905ca3d8c1c482e71ec207dc23b80e305b6042c01992bd244e0a740cc86311ef116467b685911ec21bfc78a8067023e3d6c08082f31ed20bb47b1935b08ee035c04482db02161304494882924b2069c3c483cb03ce3d723c4d35b26ad16469ad85911ee6130c3c441e1a6b617fc6cc81e08f1311dc035811f1eb6022416d92b7255e24a49038f6d0bfe35ec3a780170686113c28f817a8b231e249ad8477023e3d6c04482db1eda17fc2c8462f9ec607dc5b644778202035c08f8f5b05b6009c01680bf03ae07547b98f5d1ed21f2412482f31eee3c547b08eb51ed904067b6862f1eee00b4013847701ca04047b082db1eba039c36cc2491d6a3c52317c4770cb116463a783430f4111de7b681011ec216449b68f63095e01ac08f8f5b01120b6c36c8f77099e13347b98f6f03ae15442029375032e18bc23b46d983ee12bc08f8f5b05b635ec2ff87651c2649b40eb86d91ee610142658f6e8b2316447b4935f1ee2) (q (ReplayFast.packedGroup 6 0x204c7bb8127002605c47b482f7040a0a747ac87fb01223d6c0eb8248853b076c14e420582023d840fb808b09661bfc78a80d105a64d6c03380130e2a4adc99187091c46147c98e824102d208120b8c1011ec207dc04584b30dfe3c5406882d326b6019c0098171256e4c8c711851f04820d14102c1771eb105c625986ff1e2a03440808f6105a6004c0ec8f5902e209043b292290e12271c00481770a3e20ba0b8c1d91eb20d0c5dc410182020bd47bb80d102e23dc45e98f6c82e304041768f6305ea3ddc068935b0dfe3c546068f5f0efa4d0c31887751ede1c347e58788820301cc0b88f7124ce3dbc7b681711ee201cc0808f73098e03944a9935c820305c47b8807326ba034437f8f1512a603942648f770bea0b5c3a481011ecd05c603980d10dfe3c545e68f7512a603940b88f6d0c9a3ddc10284cf099a095c7b98f6f06860bbc7d5852706be1af4002926d0e2648120b8cf751eda17cc25786ff1e2a03449ad864d1eee13347b784750f7a4abc92c87d123ce168c7ae81ef07964bdc1828f630552164a080d36b03b63d62068cf6502e211dc06885f91ed9034637f8f1506a601c40398f5902023d847b680d106c624041a28f691ece09b47af803f00f61c2416d8f0e86c70d4c37f8f1500e63d84080834306c63d7c1368f6681a31bfc78a835300e63d8403881010c223a8c06883430d5a0dac1368f5f06c74c7c01f878a81a33d9c1a980d101be2012068c6ff1e2a01cc7b08f6d02023da416f8d9709663d9c7b880d11eb90d4e23b83531eee1bfc78a82e102023db42608d9686a7254c37f8f1501420bac7b880e526be13347b68f6f08ea1ef49038a5b007e3d7c12c8f61106a0ae47b1429785a612cc2fc91e70fa24abc71187d484934b047b9417989661e0a093cf6d1ec2049c7af82971eee204c32683b8824f0b4c036935f095e004c37d8f77099a133c7b78f73011a10140938e8112521c5495b85f9240e1c249578f75088e05e41a1862f0791049e00981db1eba3d6412481271e2a1af43de926d240e1c4c14a862e852f0bec0718cb10ca23c52102cf77099e3dcc036935f095e07f41028f5f1ec60b4414b8b7d05df076c0ee934685bb039c03d42dba452486c6bd801719750a561a1817483c33a2c0468f6e833f05dc0ba85310a6e0d4a0b8d12b1ee9049e00981258a3e05da080cf5d26b63d949af8f711ece03461f592848143041c977401380663db40688f5b002612bc25f84b9076a3dca009cf5d002602847bb844f03c23dcc16e8295024a3d847b681011eb201a416d8027005a092495f8f151eca4c8c09387bd24da481c389874702ca4c72093cf6d024a3d84016802701423ddc0f08f73257e3d941248f15116217cc0808f5905b601a414a801305ba113c99184cf01ca1af40cf8f6e8143004c0f08f731eda04947b082dd05b61b647ae4013852a04947b08f6d02023d6416d80a102e2049c7bb85ff00263da417482ef1eca3d8c8bb88351ee21d9493684bd15aa3dbc8a78f6a82e3038c14a81251ec207847b98f6d02023d6408580bf26be4d6c7b88f650fca0bac17281711eee3d8c39b85ff26c1049e14a81251ec204047ac82db02160bdc1788f691ec607641a28ede81430a540928f6103c23dcc0688f5b02023d6416d810b0aba3dbc046812706c63ddc17b8f6903b202821b1c12701a23d6c0f08f730aba3dbc2a78295024a3d847b681011eb20b6c2ff80131a6e3da431882ef1ec5049e071829503c23dcc0808f59021602fc9af935b1ee23d943f282eb05ca05c47bb8f630e624c6c0934295824a3d840f08f731eda147c14a935f26b60b747b88f6501c616b43f282eb05ca16647bb8f630bfe35346fd8126852b3db40808f590a3e04947b081e11ee6009c016829503b23d747b482490b62181478a8f7706c61f0c7b888131eca345c1ef8d7486c7038c699429586c604047ac81251ec20a540b483430c023da47b6806905b64adc38685a1024a3d840808f5900d20b6c0188e130ea63d8c0f98589192a3d7c15c82a9079647f47b245a18bf24c741dccadf1ee90a560f08f73052a0ee47bb844f099e4c5c2d046019eda04047ac81251ec201a416d8345052a113c95b870d1c4616842fc8f751d0618bc1e48f5e8b430b6c092874f1ec10f2613b8f14877304947b08f6d05b617fc3a7836383c23dcc0688f5b006602347b784cb06c50a560f08f7301a23d6c01980e3052a02341dacf6f06c715749d74295824a3d840808f5900d20b6c95b8e23052a3ddc17885e91ec50a567b682db0bfe091a092c1251eb9049e0688f5b1eda153c2ae83b51edd04961248f15024a0b9c17a8f7701ae07847b980d11eb63db40c687b9033645447b8412583c23dcc0688f5b024e04940808f5905b6042c013802d0062350c6a082dd052a0d8c7bb8601089e133c12b80e506860abc0ec8f5d1ed239dc2cf81e507890d8e1dc85a11e2a3db49a587b8852b0ee40f08f7305ba03447ad8f6d02023d6416d851f052a059c1b18f771eba16c43018f6f011a0f221b1c1011eb20a540b3816903c23dcc16e8f6d00d20b6c085844f099e24ec8b68362852b0a549ac45a1a3463db214acf6d02023d6428f83b903c23dcc16e82db021600c42d0829503b23d747b486051eee48343dc4605899e34ca301c4cb264916860f08f7301a23d6c019808d0006) (ReplayFast.packedGroup 6 0xcac9434bd3896e46825c1c01f17052f3634d9194977303bc52d49098d1a24225c5c6911959195632a8288970f03dc5354b7d81ee39825b6c05d236d05b60e9816c87c30f541f086d6966b0bc4575475985c21d62579c6751d2d2bc677f85a695bf453452891b895b71a4c35c4ad58746296255bc43d254e461c33f85d325e22ddc7fa43fd87320c4c0ef83fc950f05a45434aa589d63be41a54a8787620c743fe4a59863a1182502c6271da5279e116894b8c4e1cc249fc2551fa124ee09a8ee6925344ec528914c91070e5c186901a905f33440c58aa4902f33d43218cfa9027021c03380e91be120167118775253d1f961b681748eb313042ff87588e371c6c4f38f7a8fb30dcc0ab47d5820607ba3e3c6c31b5d1ee611e82fb050518160b486048f1718946ef478985e6095a0fbc1f71bc11e0e0b4903e8efb0c7440e47638966135a3b0c06900ce06022acc06d0ab11d4e0c386068e9f42ac859834520591d3618983fc8e93053428d91da8bb3113c2ec91990042054a39bc10311051cc6219851c8e5f184c34992de8e37025c4f39029056640e237fc0210062055237ec0d703cd1bee19c8b38816f03dc05b46d985be4bb232ed2050966378a328c1cd00ae072a326ca050d79191e8c385d11fd518be5b8823708dd1816099817f246e469a300c4cd0edd16865e78ce28ab3395426086fc8a6f2dc426c453397f6478221fc43f1cd914c636684ac899f095476744bd8d7605fc39f882a88ef0e6c5f14471873608a4408444f8066008c0a943f987f204d409d8a6687f32a2c0998b3a87cf0f9c542813316690f9e09a813b14c10f2604a807305ea2b6a1dcc095099603921dac57f1a7100460088fb31f320aac7d64389954604cc5af436389c6457a1afd045200e05f47a5435b8afe32d21a9ccbd192e33421a8d1710b3d0d2e33a868306d10bbe3728399170d0bb616c8e1285bb1b0c2b682db8d1a4b2a14ec39d15e50a561d8831d02d20d2a120c45125e1078618c8dc12395066611a8151067d065e07d80b0830f1a04339836682e308b472d4127896a077438a412585ee0392080c49f234900e61cc83f8802712d407684910aa206543a69239032e1c6c23880090139004600890e5056242c2008c2b3055a42ba007c6cd21b900361ca894a800b016c94740039eba000c00281031eca0b547b482d11ec60b5c7bb82d31ec2033c0808f591eda0034384933f0a3e149c3028f72801b00140818f6500060b4c7b092952675000e0018f6d030e0012001c0031ece3d741ed92810009000e0028199000a039c37f8f1500ce04047ac8f6903b2000c95b8e230e2a1c240068f61068a1d1a006c00d02023d647b481d90dfe3c54033800501ce000c38a870900223dac0078039007e3d7c0fe800501ae035437f8f150026095c2f9928f1ede1d247b6400f82023d647b481d90dfe3c54033800501ce000c38a870903c1000e7b481011eb2001406a8013011602340078f631ede000c7af81ff127e3dac00887092452068c6068f608023001437f8f1501a22db2001c2fb02023d647b481d9000a039c37f8f1504223d7468780031ec20d14092828508ae3daa001c005001a3d7468786ff1e2a022c7b180110006039c22a807b0e12486c9b3400d9ed200140938f6102e22db40468f6f000a02247ad800d00060d0c0808f590dfe134c9a5810903c21c2491f8a870a3e3db43258f73040b16c430141e18dfe3c5416e800483334d047b2417182023d640ec800501ce1bfc78a80670e2a1c240cc817101a23daa0cccb6d000905c60808f5903b21bfc78a800501ce035406980131a8635047b3835106b605c47af803f0f6505c60fe8408824f0d0c0808f591ed2076400280e70dfe3c547ae81031eca3db41248003001e205c4e34125808203443d98709001e48a41204101800a4d047b68f65024a3d8416981010a3e049c384921b245205c40f08243002e112a0b8c1010a3e049c384921b1eca04947b082d32452004c7b884b3088e005c14a8240824f004c0ba8f65024a3d84080851f06862e2c16986ff1e2a001425f8f5d1a1e48143a38009105e1d92092c013205605d2002c0051ed90406009817681a30104902400580260344066800481a3049c7b886ff1e2a03449ad81011ec20b4c0f08d96800b0014092800500e2066425c81711edd06660938f7101a204047b082d326b606640f0c5f926b905c60938f7124ce049c7b880d102023d8416986ff1e2a4d6c75a8f7726ba0bc42fc8f63106a1d94914926d0e12112c00489c6800b049c7b880d102023d8416986ff1e2a4d6c7ac8f6702e217cc0f08f7726ba254c6cb8749097e3dbc7b98f5d0b6608140028f690a661f22002c34525ae1d84914916d0e122a1c00289c6840b049c7b885b30a3e0684301855907ce073c0c641e18dfe3c5406881011ec20b4c9ad8eb482e33d6406881011ec20b4c37f8f1526b6019c0b88f770bfe13041c489b30ea61d3c38a800702d238e20b8c1271ee203440808f6105a61bfc78a935d0bf21d247b78e8b1ec620d4914870913d611447b5412781a204047b082d30dfe3c549ad8813024e12cc7bb8d970be605c47b1809305e203940388f59040a0784124c0670e2a4adc3d993230e12388c003931d02d20902102c1d9053a3da20b8c1011ec21bfc78a80d105a612cc9ad8d970be6)))) (q (q (ReplayFast.packedGroup 6 0x170e42080710db212fc82185c3079d1c0e0778fa48db301e4386880d079d14ae038806f1e46149c7a443a9a27620b437b88230fc21a5429583cf00e6170c97285b1210d0bfe039807123ae0bfc1d083a88b8701cc03883a1068a0ea61b2885a86bf04546dd8f8510f504566dd894500e201bc013801b022a0d7c28581591b8e23f42d88541075223a44c2813b1f8e400c2939008875315041d4915700e201cc38143a980e2006c013850b02b2150489c8825239a490c46c81691f8e352448a435f822a2514039807100de009c00d85c30f06234c0ac884b1b8e23f4942854106be256c89d8825105a473437b83cf07420d9447b91a702d20ea409b90431e4640bc25986d88f0704541d94703919223641b2913b07422c622e1c1151b7625ac1d9c53d0a8e0de208ac94501be01cc78a83b3210e4264381811512de170c47b83c71dcd170e039807106ca4b4c1d08f0312c504561d9811521361c0c84c8073210e251406f85c3212a475c1e392d3136e17fc3e5909e8b8701cc03883a106ca244c6d783ab11e104564a280271e2a006c1d98dd102aa36ec2be81150a9a1e0c2e192711c2e42543d3891392260e8c49c47a78e060ecc08a80271e2a006c6e881551b7615342be878324e23ad435c8825074a04ac2e18e17212a472482a478387663c546dd81150a9a37446e6868d004a16d208ac57d022a0abe039807115e62f4208ac06f076601c42a089a11e5a1c0c6e8812b16f616ac078901f03b6147c84c84bf00e6421c06f83c7212a0b7c1a291c5108e1aec1578825074a0452124c2d304911c0e6dd89ca876736ec06a81ef07661c0c2a089848e0736ec78a83b312d61e0c095894500e601c43818169121e0d941d08d850f4d1c0e0bf92470e790ece1d987030686251406f83c7126a05a44c48adf12350ece06a83b28e0703540f785410f0604ac78a894500e601c45908eb511f223dc38186b88f0703540f381ef1b76251406f8c9b0a820f043c189d311e22b7c48949d3928a36ec06f83c10f0601bc49a8e5702d20eac5fa493580e2352481f83ab12711e0e0388985126a243c4e983a70f053c5606a8f150a8e07ba78acdbb128a038403890990a7a151c80f8f15130a149c2cf909a9e2b01c44d0901f213201cc8438f0f1e2a2c861b28da507421a3c5904f159d6a1ae441586ef11f2149c2d34f0f868a344a381c70323913c0e2ff8cc89dff053c1ce92f10d060cf277cc6971e053b9e1d590949d9f15147674dbb9dce18a46dd4ee781be03540398071078e152c2a289a106ea3fbc0f79087212a0d1480f4edf874201cc03890709da715141c08ecf8a960de275ac6950d2e23e2755cfa501de060a720c43d0aee3902318d121223e18c48774e978066009c63587a91021207e40f89c29d071b3c0e54b49a2ea0b125a0c09101c92cfe59f8b41169103ae0758fb701e63eba075c0eb01da43d20e3c56f23ba071a740c497008e10040bc930d083d39ee043808d1f1d2e9634a8ba49cef44dc23645078a0e141401b496592ca2a826d8cc0b188a36c46784e6d99aa32942c28cf099f70a14145825706b233ea730c1db1281395e9998f4491430e6c450481382fa204a532c507025124866878a65124138e60498eaa8ecf02243b34ddd88c6402a5a9c03f0f2d000616980ef0002318a53ec0ef1bba27aa4f9c0e91d691cd639a89f314f92d065a985871681384e8c08cd6931b263435a47f58d161fd26fdd139227e3e8a17cc2ad05f136d61fc89e1027a27e26ccd16f02d9205e40b8d0099d71f74020930e98d70dcc64d4af98d0613f427f9251053927964f28c6b0c7e2be24f2c63d13c92c065808cea8cc30f4c7d287a30cc236d25b7c4010cb929861f38a6094a30e9c528497f92fe322a59ec5eb0eaa0862592ca7f165a04cc5084a81811e0b1a528c3cf14a224aa539c637166529b61088dfe94d30d2c1798af28e6b27cc39a4a25843a08ac01b49f394e62a041d88a6c87cf0f9c50e813d13e51e961e787a30f4a47344138b6e93f7475444949e393c629a409a81331679278e51289e3027a27ea585c3ab074e2c2a58ecb1d164933ee8a0812887130e245294c6f87460e32539c3a7074629ca62ccfe525c64092628c54518b214f467d839f0736314262cc39f0a7a0e6c1cb89e712fa31bc31a8aa1235e322a3c8c7911b31314650c8b3307f231647c28c74988f311c31a8c509be33ea467e4de3976e18d45e14de1948618d45264cfb9bc20e6c1cf853f0c6e2d6c67d8aa1182a293467e8691258937862a28de11bc618dc1cf8deda366322a6f1c63719f5378631b839b16b536be1d391d695832a745ab8c85214233ba559cab3158131be54e8c0b188a2d5c6788c85074e0c6c09e8c6e9b5b18ec6784b89830a2e226ccc3a7112d365e33b866f0cfa1a0c93a4d818d0219dc33e8683041645d48d486069acf13cc2c38528974b1a5c3488ba499a72f3c6694533846214ca663c2d3198d068e16f81a29a9b12fc9a9469b8d36449a6a1c62120dd3506075900e909312dc4244b8380622e0a69ccd5b10311d0e0ea87429a6f12e46d64d0f89661f720ccc39b033110ae2bb842a951b4c145464ce3807646fa658c6ab249924f6262893c995b13349ca46bf80e61afa5c5c6b317152dae2b58b6a902b189440a4c958ce219e4606c60b0ca52fee1ce927e97c7) (q (ReplayFast.packedGroup 6 0x40c427580d500ca26cc20d9019104a20ac0f792850b620e9439f85410a8e40cc81a817f12f6258c07884b30a4200f40988a21199a100428641118492030c067816509d604444a28191083620ac39f817f007a01ec3849229048e3524492441b89d6064406a8071004e006c89d913912f6240429e854125ce258c0f7815911c204ec7df424982ca04440c8811501aa01c412481ef204222c480e826d202e07cc20d913b22721f0220dcd7712890926088816509d625140c885410a8e25ec4b1913b0d2a208c3f0852d11623e920b2c111032213ac06a807100de060478f86f103de20b42a0913b12f504460c886930d7220ac39f80d500e205fc0c0803d022240840f792850b62168c826904f01e212d4124411183221a4c35c882b0e7e05fc0c0803d01aa01c42ff85f902ca07bc94285a302221054829411181aa04540c886930d7220ac39f818102fe00f42ff85fd02ca07bc2d8928510462094096807100ca115c20d9051209612fc200827b207a0b4c4e380ef0e12486c3b387dd202a14840da81fb103a3e0408880870bd5106e06a81910d261ae4415873f030205fc01e85ff02ca07bc2d1841581e212cc124d2050e26199426d416589d6038406f807102c9064609684eb022a035403980710492105443d81910a8e14f41d98579029e26840f78985073a0dcc8f1890f030a05a439190192042265c2fc84fb25b6409220aced30229092676989b4832306444d0854b139506462d181910b86045211fc63d043506462a289ca82cb195c813412d89d60354039806f004e006c0f3812d0a3e151429e815502ca06444da887b12d604d478c8fd51fbe17e47f2862708ba115c4d68fe11fba105420d865c832304b42a089a102ca251429e84eb00ca064411f86931f4a1ae4412882b105a1c7c37786f7035a169c2d58245879e12d407982d503ba47ec31f8e32847f21d409a8962832304b42a089a102ca2514013801b0a7a055428f80d503ce01cc038806f1f7e3c647ea8fdf047e2dec2d385ab097e03c40c888b10e8a28847d286970489064634985f90d72298c41281910e3e06aa11fc0d503ce04b44a28027003614f40aa8fdf00e63f540388fbf047e13ac08a89630bf20dcc531834511ed08fe0968541128a059429e854509d60454039807112220e140ad823f12c6219c4698693258637643d2423f81aa079c0968541134225140b28027003614f40aa89111fbe01cc7ea806f1e3201c47df84eb21422dec47088450b4e16ac34981db097e03c41248fa482cb04b429e85451122228c0b2888512223e120b2c12d0a8a228c29e81150a82268427588990d26213c8bf86b910561bbc2d584b51046210c013801b02aa147c06a81e700e601941b988890a7205942ef817d01e23f547ef823f2645177e444913d01aa079c4a2807300de3ccc79585ff1f46229a29cc11506e622242ef8944825b045409685391da6228a29cc12d109e225429c8115128a1c0c48883730db22222381c12d112a44ec41283a50a724724448412d8a7204543c189a10a9604b443d886b10ce44ec41283a5239224441b9885b128a3f2443f412d8a7203540f38027003605543c189a10a962514275811500e601c403787a712c6212c4b5895b0d26210480c8f1f20423efc2fc8703088a04b4812891d04ea405a420c945227620ac39f84eb12c61a4c42580270036055406a81e7022a01cc037816902c623dc1b988d312223fe47558f191faa3f7c222891c8f4f14e406a81e7004e006c0aa87831342152c0398071026a3efc7ea89cb026a251408a8f851e1e24ec47c837311b11e0e08a85a30b870de41c0854c8a7303540f384eb022a2514039807100de15242a383b313420dcc29c890110ea25ec4da869702d2406478f90211f4a4be42c188b08a730ecc2a480d503ce0454039807106e614e4487887b130a05a480c90210bf2409431382fe8a731a4c1d985390b851b660b485df9a9222322e1c94500e601bc7d282fb050a189c6904539822a0dcc06a81e704ea08c411485390b3b23fc31e88ac8a73251403980711a260e842ce8613135114ae341846c89d701cc310860901c2037c32c43b78632437a1d1c3a3253244ca1d4c61324890d7e1cf8c0085ff26fc31a89ac855f02fc03c41ed917218f44bc413f84520a0208ac115027e219c2a38115027e219c29e80d503de268408a813f10ce36ec43d894510d60de489d832f104a0abc3c7885b03da15e40a7839d03960614637885e83db36ec08a887b134221ac89d882b0dde1a540f685a6827f04546dd887b022a25140398071027e0bfc1d0836510b60eac43f42ff934215045ae886a855f01c4039836507424b84579802510ae24244358fd710fd04fe15792e100e201cc57985a3027e142c08a8dbb004a215c484854c83db04544a2807300e201bc0f6901f2132421c796884d1f490abe15785a3128a045406a807300e201bc42081ef10b6407c84c90871e5a1a5c89c834522fe20b425f81db0dee32641e842af8a3e168c2858dbb0a9904fe08a8dbb128a0d7c09f832f02b621ec1bc82af0afa0bfc348887e85ff1ae4411913d05fe21fa157c071055e14e470f885b09d6140434b83190dd644e44368211104a462c40e84130bbe0eda09fc13f00e601c42a0887b10d61a5489d84ed105a1bdc1d4857d0a561c0c2e192e5205d) (ReplayFast.packedGroup 6 0x26842d587ff10020e9441386b90cbe1a5c464885b22ce23da1d7c45d042d091e10b845d048d0dc63478da50491091e009807300de0df4144421780de004c123807306fa085c14042498d2e1a4c3108900848f23941238249002601cc037890b06ee0a2414086270c4208444d4892f13620c6c397429d86e20ebc4b04249848e1a5c35c8825239a01cc03783b3053a092414282110e5a245419a42498766115c4b386970d72209412491cd0632346c4a8838706e20ebe920887286e3357c460429d848e01cc037829c84931a5c35c8825239a092444e429d8c4e1602124c8511aa60ecc433424785fe01cc037862708ca0a14219822d12aa18fc462421b874200e2098d2e10261085e08a82311ba907ee37283992575064609d8e0a82cb14ac19f413f829e0a7434192f0827345b4387413780e2386a098c013004a01cc038837115e62422096c54712210456009807300de0c3409f4111829e4bc2032c56b17d9004e43c811509d606440988541042e20ac39f8825239a151c088816502d204b447b837311a6004c09b8183007e0cda009c013128a045427581910262150410b882d0dee151c096811102ca05a447b837311a60f3c41291cd03f2068c91487090eca19943ae83d31096258c0b1869510461f842d1806f00ca271c2f684f5088a3ccc29492851ea603cc25a84da825b04440b2816302d2064434a811509d604c42a08217104a0e94411812d0aea004c012806f00ca13b48e4817d0272091c346839d043609240fd81a30eba10542f684451e660ebc36b441586e6211a124c4eb026215044a281911632085a123c19109d604c42a08217104a0e940b291c9027606444a288cd15be23b20b2c4eb032204c42a08217104a47342a3895b02ca236409d80bb123508fe9148709138d086e4bd83731b55085e35c913b0d2625ea098c0130222064427580d5134207bc09884d3042e14f410d812b0b5620045bd882715b6258a10dc23f0b56200441386bb237217e44db4217826203540f7811103221acc09680e10a9a0de4123824102ca08fc27d821a8263268406a81ef02220644359812d02620de41238165227620ac377823f0a4e085c2d4423f80de2f747994217832225140988379025a1acc1238165227620b437b811102ce0e742a6857923c603540f7801301c201bc259852710ca16642ad83d308da4bec22b91d925c63f920b2c0130222064408a894506e63c3c47c4131826203540f78013022213ac06f806f0a7a05947998f3108ae3ce42fc89630fbe04ec47092e712020d141e28f2e82cb147c09880d503de044409681a701c205f411f82170eaa18ac90d80c10e16338c1248fe1214a428c7cb86bd036e42a482f876f03a6044c0b242498a7a147c08a8027240a002401f82491fbe1bec83f42498966111a11fc11102fa14f428f894501aa07bc009819100de0194013801b065e05643d286611f0a3f7c7f081d905be4bec42584b32645085e088817d0a7a147c06a81ef00260454013823f042e005c00381f30cba3f8437d9080842f004c06a81ef026214f4088817d047e04540138217082a1bec7f08fdd0966115c12485f91fc9105684084b3049241f42fc84572105092629e851f032213ac3e08ef912c5085e10b8012847f04540138fdf0df641fc0f98217807e08fc10b4131928a03540f7801302220644359812d022a01bc013841308ca184435d882d0dee04c479990a502fa03447ef8709048e48a429e86fb20fe07cc0d183ce826325140c8806f0826119430886bb105a1bdc41586ef0e7e268406a81ef00260444359812d02623cd40c1812b021a092468787bb22da169c6f4864a84930384037851f0a4e153479b8de725e104c6200841301aa07bc08881910d6604b4070817d008204c42a6824725e23f8427d865d04371664293886482630104200819100de104c23286110d7620ac37789a10a3e19742d5401382220644359812d01aa01cc037801303de422c795817d1faa04c4846821b21120104200865d0a3e091e2a6814f06f1086e06a81ef00e601bc795908b03221acc08a802708ae146c62a90910a9a1bec197851f20f200fc90e834f0cba1c2c30980170c56086a098c0d503de01cc84589a10322134c228908902621c2490d82470d262e12123ce8f1a9a4be2098c0d503de01cc228908900de3cac09680e101be338c4f58f91210a13a449e926f0629004e0398013250a16b48458249211d004e0888131025a15d42a3802500e6004c124841502fa091c7ea908f1be637342d786d6848f168c0d380e100e600ac2d890d71fe606cc0dd906d1f42074c089803b19c61e5c384848b0922030412390d4882b01cc0378f2b0b623cfa124c111026204b42ba85470a82168c0c884eb022a0094039806f03b6149c4bd895b0d261ae441283a5049205f409d8f2b1a3223641d791c68493224c2c787f3255e1f7422384f10a21004e2d181a701c201cc037802b21a23cf4845817d0b623fc486981b30376076c8358f9f022600ec67180130f2e1c24867848b0182091e24081658a9e0652098c0730262059425984b521a616c4845416580e6434425f908d0b62435a098c073250a16b484584bf211d04460c881310d261ae4415873f00e601c403781111e4240c406a901902fe07bc942803d0b461054819413180e601c403781111e42))) (q (ReplayFast.packedGroup 6 0x3672070c0ad0595037e91888010d2a2b1a06ac13306fd030e1ab817a813317742f1885c80e7084477d4071861a0d7a037c0af059500ae07c831480531d6c66340278a4e2482012c013029649f200dd28302ed004e009801b0706009400d8ecf0036151408a881503d90096012851f0036273c1ba40258a96006e00d812d0026009c038815906fa02640ad830d004a0bbc6e78072804b0264014801b025a00ac03784430af601c4706815b002600941f040738026006c096802700e205641be806f12c226b409580290826153428981310dda354447f406f8026006c096802700e205641be807300de08c4313828680e3004c04c839902b60c3406a80270036030c03880b5038e0742038c0df00e2004c04c815b004a15ec1f240df875e030e009815b00e200a418680c30866261a061c0130132056c014812d004a00ac00d84430af6206a038c6891a4100a6009809902b60094039802904f60fac1bb826d018647ac2bd851d053a0f9403880df068a37ca06fc01302b600a41f583d904f6030c8f580990af6009470083e480e301c46d440c380de056c014827b08ca006c096802700260df40ac8099061a035427180b5138900a60ad8013061a037c039807100de00a410d8137039209c40709043205e3c8c8249041080217e402082a1207620d43b2922924da1c2422480c300f50386037815b043604dc43c81c904e2004c29980e101be01cc0b08f4f1e8e3d2479d85f90802085c14e875925a619ea10bc06f00e63cec7a4815b00260c3406f802902d2112c3de9207106a0a847a1416182b6086c43c80130d1a0264012807302fa058484382491fd9058643c8013043614cc0ad8137039209c410b829d02c205a418680df00e601c4014834505fe41c47aa90fb25d21004020844b05421edc39290e685ff056c10d8137039209c4009830d01be00a41ef90972132427402084010bf2112c3db87250542424a10bc15b04e2004c03980711fa24b4c1ef82ff042e427214ec15b00260c342ce41c9802602641cc815b061a0f2c06f807300e200a41a090ab054242b483d83df036642cc3a780c520c904de10d868d002602641cc8211068200a406f815b061a0a84012837903920f7c8be812d053a153409b857d0a3e2684039806f050e117443c812b12920dc420a8f5507a60d1479d90c70766430220ac07300de0844143861102b6004c1868071207612f47bf82b111890f4e7a290fb21fe0ece0208b6e86e3243c1b8917e86f301cc84b8379210e091c84c437980e601bc10882870c42427c0ad80e10b810a7610d8013013200942ba925c84930f7c1f881be843721e410d862702b609c4308801b025a009c0ac8013061a01cc0388dd107be0d941bc897504921ad441291cd07662394096815b00260c3418c829c8767232447f821311590de603880730026056c00d812d004e05646e883df06ca1d3c485421b803604b401381590132056c009830d00e601bc0148287047621e46e883f103c6148a096c099025a086c77f83b28437004c1be83b2825b02642bc868b0026056c01283e508620ecc0ad8013061a006c06a80b5013215e41cc8073029e00341a08b9b03a209c475183df1216272c0ad827100e601c410b9070813321e4009812d06fa0264013801b043614f40aa412d825a18e44dd421b81aa37442a081e8825b02640ad8013061a23144548853110204cc29e8f851169026604c8071025a01cc009815b0036009c10d815310f237441ef83651d6a0de44c083d3121504b604c821b06f2004c1bb8eb5082a216c42b8319025a21a220ac09900260ddc75a815b04360de4186890507a622544d788d887a70f4c44281e10a8e22421e9d13b104a0e944d7888f0766234a04cc01b004e086c0a9837901aa056c009830d016201c443d88c5114626144748133000602644aa857307a6105413d83770e62243c4ba8fc0882b21ec0ad801300e601c46e883df06ca181448743d382b6004c1868025003600a4136823b1ba21a2440d421b9396056c009837d072a086c1a0827100e62e6c751800d042e0ebc1ef91031dbe242a1d7cdd110f1086e009837d02b6038406f821b12e2252496982710cb60bfc10b911d0436004c03980711fa20df40ad894904e20f7c9698217003603540ad8013061a02c403783af21323eec19a8f4e875f01cc843433585c227ca10dc02700360554285801306fa03540ad830d016201c4037821b10f623144518985121e05a48218f231efe00ec67180990e162554322843120820c46200841c84373ad4009815b061a1ae4415873f0dde241410d8878848f1004188421b804e006c0aa8547004e006c0aa812b00260df406a815b061a02c403889a103d2426428d90970802407c7ca81830b5605a401d865c842f085c30989b0842f08c44d4415b875e01cc037828900260ddc10d890f075e01bc0398285042221ec12388e9042e134c03883b312d604ec19a87810dda1bbc449899707a626840ad83790a0248642d243d38a8236744c2421b80260ddc1d7806f00e60a14123821707660f4c37285bd0a823ad435c88230f0a1054469895b10ce23dc18c89af08c2086c44844158a823ad412383b3082a1ae441283a51222143c8e4866310d6253446c4415842e138c0098247042200941cc85b50d1223d437588e487a70ecc009837709a6) (q (ReplayFast.packedGroup 6 0x18e21c806284072fbc41c4191882646120c3cd4b08c902b62438435015a3faa0a4c15102910606244846c82c330bc31a8c30813313ec2e0401b8132060400d861302c214f464441618c26292c8ab84da8133058400d81810a7a064404c818712f906461b98202830f455c85089e082c305844be8181003614f41f280998c6a322a00dc1810c26026426d81810132184c00d8ca9149614442a38c888133060404c858f0036151c04c81870b52064204cc01b24d60cbc04c85470bf902660c3818124d608540c08a090636006c93580990a8e288a0c3c2550d5a006c4a9818706ee0c8c2ad82f714ce493c124432386462a4a2adc1870302006c2ad82f792a60c8a0c3c01b0302061c5498a2d02c22d1493582f70a8e31ea17bc13b0d723fe443488250bce198c7154187803606040c3855b05ee299a2adc9e10a22151c5454187830e05844be4187803606042a38187142230ac288c4ed02761a5489d8825074a14420c3c18717d22b7c64845118a223fe20c3d13b104a0e940c3401b8302184c00d8ca90d2a292c2ad821509b5156e0c0861300362a7c0c08613003632a40c08613227620941d2855b24c631ac095814f239232222adc1810c2644ec41291cd0ab6304226dd26308e218f457e42158266166200dc18100361ab44a98255249e136c64f8a3b0d2a08541bb8249180e4b145a842158d2a28ec61f913b105620b47d2873f0dee0f3c1d082d50b020dcc5a881331ff2060c10a821318c5136e0c0858309b5163e5a284710c7a2ba22c1c01b249e09540c086ad12a6184434a858306ee09246f085df16c216148da863d07422ab493c830d0b1d177e34a92c50bbe30722c1c01b0302160c2d492f90b0a2d822c1c695034e0cbc2c18b250b3317947fc45838d2a44ec7d292f9105620b42c186ef0dee16ac1e782d50c7a18ec3bd4191967624ec4fc41878bc6461200dc599003617aa04cc4ed0131006e4a983770d5a095492782490c22064434584cf0c82325466483a1127e061c00d41918d2217f42ef8b5118fe28ec0c88c068bfb31ec5a28a2d03222fc22f5c5992372208c89e84cf0c8217ac61f869b186514462f385108bd7332438383a7180e16145f845998b323b322ebc211232116660c0816124d62d8460e86b9104a47342adc5e50e59136e31a8cae87cb455c6f0418187ca15040c043e5994a0f940c08a43153a24ec26d4149829200da297d3a70c110bde1b982f70b01136e2a38c8487cb136c0c08953171632946728cf107ca0e6437281e306ee0fdc1d083bf026e3a9c2be8ae723a50f96678818107ca33042c3913b0e0e208c2fa87e11acd0f96521913b104a0e941f28b5718d60dcc4d3812b239232121f2d13b104644f42ba9157190a13ec1f244db948605845ab81810a8e455c64243e5988a33c46058db117121e42191c37705de07ec1748313026e3a9c0ad84ce830333542d481808337066c53241618d5a0e7419189530c2231ac74b8373102209540b0836b196205da0c0cb570302290c1f28ce50d26290c35c88230fc220941d2855b194a36746058c851c1604ac26d8c4506ee33c47368fd70b320e842fa8aa50a5e4bc40be84591e91136e67286930d7220948e68c0b0e5a0844705812b074a3674642882b0dde254c3088fa524620bec66084fb25e210e42138459050a094412680370336136a0c0c25516ae18440c0837719e2302c3488a430322177c642853d194906066228a4303020f968ab853d190906065218ca52276209441691cd0dee0f3c1d08c0b0e5a08440c042038c22095465886ad12a6350c88884cf0cf21a042eb818725e64e942648f0d0406020414383e508c9177e35685850e0e475c32083a10ea5170e0a380368b831a2c36191730f3916d60a38012830344ec415873f0d2a493c12a89530c223e9417d828500ea02040c082ff02be4bfa2c0c6ad0c2224ca2adc55b1c8a2a6a2adc5a91816156c5ab831b0a7a329434a85808b5311c457b42f7878a0bdc267424986460034124811706d516961868af68b3b2f8c8f645998b0a1c1a124c2491291163e225919e8b034b0c521455b953a32148508b5683cb07943a644839ab6120a1c6c169063a0ec41c684608a7305a43fe438d8f0e1c143c7857d071a06142fd42a586fa2282105c20b054910fe094843f006d08d61cd846d02ca13fc27e8235044600da29bc0f114b5009e8868fbb2232445c8248027220d14ce06c81e68a573dfc81682b1207514a616890ba8a4747740e74521a3ba429a287d16906bd01be1cf806e8a1b3c9c8f145079372478a280c6ff067d0f4e18983d28027004c73b44f1802638e2275c01316811386009850689b7004c67d448980262db2241c01315f1112e0098a24888b004c55b441b80261d2220ac0130a6d1026009862e8773004c1dc43ef802639f2002c01300090f9600984088143004c0504125802604921ecc01316e10506009814087a7004c24440b9802602e2184c01306110ece00992c6875f004c95f437f80262fea1bcc013251d0516009814486eb004c93d437180262f621abc013146d0bfe0099140853b004c91a42498026494210dc013119d085e0098d1683db004c1f741c980262ad20e3c0130f85058600987a882b7004c3e440e58026039209bc01309c100de00980368263004c89b412d88f611f424141158de6) (ReplayFast.packedGroup 6 0x1acc1c281571d72402a297c94f0c6a27da1b8c0250d660e1403886210a8e07ac84e429f82663782129c05f0fc508266ad837082a3094c1838280804b188401240e180de0d7c18382a6804b160c3b281510b0611c4114839b02e2173449680e104120a7c6588ea30d560cfc8f880250eb50386496822907361a34070429f8b0611c4114839b0b9a0824751833f02a205c4359854d09c60a7c037875a853f14bc14f831e8a5f0a9c37f852f14610fbe02f844281c3228460c8d8101c201bc01187e2863f46a430440e187361a346c080e106e90826114917504c208220a8c5830eca160c03886b30b9a151c373839b0452238c49684310aee05940a883ef05b619c433e831f1832117c27a45cd8de6160e7c48af68ac72e645bc83ab15be2d9a282c563050513d6310932f08c91366116830d051511860f18575138a0464853434d8bba2d5a121cce9188a32142f18b56825f04bc3c2816908c20d340f982df04861d742f685cd09ea17ba120c5d5084a1414930423995ee31c405786970d721bac41682110dee3bec2878ec8846b0c344c3422f84522bda113c637184504b6678861319ed01c600d82271bc6089c09680710af208bc4be8c7115ee381c218839f015e0e1c09581cf253a0902117c227025a01c42bc8953029e31c457b84310469089e09680710036060450f8953025a01c421b813f030218441f281ad9c0e1bac095821125e219fc26c413f829e04fc9788239044d01c60d68759035a006c0388de3045e3782038c1ad0036378c09681ad227220b437b858318e22bdc11480708b0731c457b8ec90452143a26dcce919ca33c4193c6431bf508be2eb897c835b0c9c096801b0c2208bc0d687310422136c50186eb13f1136e8ab9134864f006c3088b9709b62cec3758211064d136e30884ad84620c9e398897e835b0c9c0d641b98aea1b5c0dc81c502f604a2193c12d045f254c308821b244208ba10dc681064a0c9c10d9224858305a45d642a5858232320d6c01b07ca1d3c30886eb0bae08442c1412d825a12b430882310e620a940d68964854b006c50f41ad825a12b411884db054a06b226dc43709b50a9609686110e6244e441283a50bbe25fc2098b46835b12b409686110462160a096cecd054a151c00d8de30d2e04b46f081ad0e0b38d466e41ad8d7220ac39f88250e3e1d8476481ad048904b61528547025906766528613195104b6256837d054a1d9c382862f227220ac37785a70b5615f42698c7115ee37c42bb84310a7a30642528c970d06067409647678c2212b457b876586fa0e543468229061a30646c082c4854b1d94256837d072a2bdc11482a51df6015c3f14765895a006c57b839b04521d6e6f08ec91d9a378c34b8755026a1d666f58c8a8eab1ae47d2882505f61c7c87082cc8e9f455c501470398c218dc66545dd976e321452181e1194912b62ee87030e9e1d5421b86110aee12b423289e725911d56381874f0ea710dc2ef474f8e0618443a78753226a1cc23a9c3e50e9f1c0c3a989e70e9d1d4e00d8a1f1c0e25fc09e89648e071c0c4be470599aa184c66d47038e0a14f400d87030e5d1d3e00d87528e933e1c57b40198032193c210462f80362edc3098bbc8bbb1d243a786110e62177400d87551c8204ac3178e0722691d563a4874f0c221cc42ee801b226a1d4e6f687530c7229723a9cae50c7204f47038abc8e9f17744c347498bba2bda3a2cc650c6e3372397cca516ae2a745db860514851c0e00d87028bbb1cbc2a3874513ce1cbc3a284d3003614f45d284310aee25f400d86b9104a20ac8e686ef237a1d2431a85dd22b62f0a3a4c5ab19a91d163a2872f8e921cba3a6c6950d2e2e723a4c9e70e091d16638843714091cbe638845114091c8e62f8637195d1c1600d86b312fa2b04381c5e50c6a1bac5e146f382e231c2378c579029e08d421c842704520d5a36cc2d318c51a4e21884ac8637324c18d467ba5fa115416246618042087496a437f8d261982117c9530c2208c41bf421f829608bc10f867a82970e74410834102960dd233dc39d004a0dd419e4501864a1402339c37f0ace1a0491046618d2a1a5c5cf4181887a060232fc13d2261089e11381308cbb20bc60e45cf8b9e4aa2328c50f18e1192e35c8825074a47342e791871bfe104c1088e9e8c5f47045e145fd827a36222f5c2931aad178e89c90a10dd620b454e82110dee143c63445d78d2e0c6443845c182e24842288c05900ba07421aac28b06aa0a1200dc01b0a2210dc26d85d7086e170226dc23109b5175e00d85110bc610dc502861124d6261c39885d71c8106062bc86111c8214740a381808bc714f428845df940a261a2e9c731130d17065ad8a050b5318e455645998e6231da2c7c30d03f5160e52686370e622862288c01b0a2244d400d8511045a160657291570ab7293431c89ec8a23006c30887310a2211c44c3451180361844398851107cb0f94599451180361844398897f1f0a04ec50c8637149908861198221006d136e308851c890f17442e98148886b035c07184e8885b33f431b8c7683031844953868912a6461c33f86790ce606021f2c63716b50dce4eb863913ed0cbe21691868237466408d42458d7220b437b882b0dde169c2d582451f490c8e00f80b48637384c65c42f78eae0d92124c651016a429a10ac45108d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5409584f88443469c09584f9150604cc50c416780e21a5c35a8825239a00945968b25234d0096097822102ce00940d68227064e3f346084227983a17ac58341678442059c11342398c722b942ad92431559089e03886970d6a20b437b863915520f3a110c12f044206b40dc422182ce06e631c8ad282cf1acc1c28165025f2bdc09782290c6a3a1c89c882d0dee20943c7811118a20f34605412f8c6a04bc2858242825f059c09780251e1218d46408327190d059e0b3812f15c1059e03886970d6a20b437b8825239a04bc7848635166e31cc8d38211129e143c62b412f8a7a04460978bc30222059c0dc819183c2261a088c12f195e04440978167004a01c41bf86b50372322c41283a5032228120dccaf7025e32bc088812f02ce0094038837f0d6a322c41284ed0372292452085c70efa281a0dcc111025e059c012822900e20dfc35a81b91916208c3f08785104a0e9456a888f02d214b4359854d154201c411080af00de0d8c22a817b0ca6115c22c90371f06415c19a8f288443302431d8bde837320941bf8c29189230c462185c709da1df45ea4167825e04445ad81b9025e2d6c11080710d2e1ad441291cd18e608440b386270ba508860978b5b022206e4038816702e20dfc35a8825239a04bc5ad86b3070a04448d3816513bd059e097811102ce0dc45ad80710d2e1ad441291cd15fe320c9218a4082cf04bc5ad811102ce06e65ca91571401059e038812f0d7620b437b8825239a2d6c088831902ce38b48d382110ca2277a097c1b9025e27d46f181e18c4e08c439841b9825e04440dc89ff1622455c5c841b9825e07840dc822113e23bdc4ec4221927629c20dcc6b3070a044403882270d12189c0b28ec10a9a15d40bd9049130e1cc4219832f256a0d8c8c38221221a19fc3408527037216bc88c4227825e378a0f0c12f02222e5a0b2c62702e208b41cf8a0519f2487c33d816385ce095a097c163025e18dc31a8639142a28ac4f389e8825f058c097811102ca31ec0f082270c4e08c43988987227220941d288af140a086c209923308ed089e34b8af7073608a454981350ea907860b181651dca189c1188731130e06b61188627115e19ca0b2c163227220948e6816524862d120b2c163022231ea0b1d139104a0e94088816302ca288c6f08627035905960f0812f02ca24ec89c88230f0a2b5453d41e1825e44e4411878515aa058c012839d182205942768163227220941d280711c06078418b823124960cfa0f0c12f004a18d426d41ad8322454a0b2c163022237ac31384ac82c7058c2768165035a188434b89f922b617243258a42835b01c452589f90632380a0b2c1630d660e14088816900e205940bd904882cb44e441291cd248624ec313845708ba299c1a6863b15fe0e1c5994163825e0444511913910461e140b48b3b175a3242097cb81025e3a1c31382310e62089a097c07102221acc1c2812f02f641240b18c25141a175c593416382d22842097c6271866284431a8c2703c22ca2088c11104720dfc2a3812f120e240c5bf8245176104be09784370d6601c4313854702c607ac25e416384720dfc03886b5104a044409784370c4e28148e68579027e058c8de863915723e34558412f9bc604460b281110c4e10dc09f8a05035a1024553411182ca08e40388547022204bc567837f073e34e42e883a3086230821d1c5790d6a18d459485ef188104be626811182ca08e41bf80710d6a0e8c09781110c9a17b42e58579090504462f68110825f0e8c2a381650af208e41bf86b3073e141c69c85d1070a178c30e80710d6a18d4411812f0b9625f4571845720921494886461d8bc615e403886b5104618d44be812f0bdf172c2f745e38bc610c431a8c5c8bc701c435a85790c3a172c241c5ef12f90e8e0b2823906fe01c435a882d0dee20943c791cd0bc617b40888b5b15fe31cc1d18af48223120c08845ed88622b622f1c54702ca08e41bf80710d6a20b437b8825239a0e7c69c85d116b631cc10886508ba30e7c37844bda13a454c1c2416580e2059431386b30a8e07ac21b8a05213a17b41c2416595ee178c0388239097a1cbc743822907360dfc77286350ba2277431b8a170aee10c40b2812b0ea9174635a88230f0a2b5460545c38af211bc9688b4d0ba205342e1464d80e21ad4411861d0c6a04be4d98a3f025e2d5209fc231027d187631a8ca28bdf20948e68823237a2b8a097c6eb025e381a243cb8f2672121a2f6c2311ac2261c5c78487890e38ea0a5c39b11c6052c23786810331178e31a84bd989a3f246f8421b8c4e086a104c6c9097904fe1048d5b027d177e082880e8bbb00cc5c1432f8ba20cba27ec0891cf510ae27e842a8837145c20d45cf85a620122e6c06719991706020864c8b070b4c3a344bd8d9e2e9a05cc08f01711116265874a88134ce4222414b915e10220a2c1450295059e6148dc1141d058e359838500e2151c35d882b0dde2d6c58889f1162a48c458984fb02c64bc421b906682c7427435d882b0e7e069c09581bb036612f40c18fbb20ee058c0b38ce3254206521d1c3a31811141e6e2850686e32ed431e8aba847308e430d8de2847300942e083710b0608e22e0c97d16b629cc30e85ce8b07187453686ea825f01243c283191bea04ba1b8c02506e21acc1c2815700e2188480589f70b82) (q (ReplayFast.packedGroup 6 0x2a844288bc2822b04ec08a42098daa08221c5c42b087d0e060348e6086c7051c20d40ad804602b21abc0dd0f390b6e0d383e6854b2ec41d48cd8846b4cac206422187321f1a09ec13d046a0b6c4c3839f044210dc69c85c28443261c5028987027a0e7c11a86b305b61b9c11080710d7620941d2841305490b6e16d8987140a04f44c3839f00e21aec41283a50aea0374209843b24ae189c2b383d90bba0a9209ec75301ba01c44bf83e5027a25921a9c0e307890d0627d8065124e0e8a097c67f025e4bc2192c0e5049204dc7538595064508d6192823506810a9e8ba8d97054e00c41b643418c4e0ddc996828a86474774191833a8493078c2ba839904910cee0f1857508c21482192ca1f00e2261c0128883051a1a5c35b88250f1e27541c5842c86430c3405e42a592fe397c381413d827a23cc6b586b4844745c40e440a5814a3e4a013c89b004d0806253847b01c90786100883280b301641524199825603ea0a4c19907360cec11181488297052c5d1869f177d052e35086a3195503ee0a580fa8323045c8f640dd832203742388356832307840c88eea848b138423e8a7524e606dc949885883c30784122431f84ba0d9216dc4371d950b2e4e088a5126e231c4ab846b133109166388191102a4ae210dc45700c9065e21c80648323086c0c88471004906460c88af681633fac02b81970162129406c8f9a84630a0c2318280844f10c44c840dd8436009406e8381044e08c431387312571089e10d802501ba0e047754225a2ea0c7a0a8c227148d04766e384bc81c311640b140dd81ba205407040dd843603741cd84da81c303741cd8af681bb037440a80e118322bda070c0e102a2037433e811c81bb0374329821b004a087e1e182ca81bb086c06e8c1902a22084310821f01c20894012883b0786168c34682db04ba117c12242db8aea0c843c69094843f0964304899b1011037631080e1044a054410d8325043e037406d80250cb20b6a192c621266a3a8c17a93a7064a086c0708225004a109495c42258dc2089219ac0e3078d089e31e89ee81c3054410d80e1043e47942bd822685b7254c04a80930786270441d863081c30b6c0a8803501c2078457b422999223d0464540e184520382192c68306690b6e16d821b004a4ae2113c92d044d0b6e40a8c70852700fc29b4291a602323a117cb9916f20e9c1d58b6682c70a2c0b18286844f21541c84165918e0a4c49b415182a2152c1178c19043619f41e1822702ca4252113c5bf0b6e0b6a0b2c1510a9608bc10d88a1052208a4113835300ae0d8c0b284ac85bb0f344f64245a1e6440c85f90ff052e43f2096c12d1a0108be10d84da82a308bc148834106761404113835300ae020427c824505160a1c183815104ad091631482910676089c10d8681245609140128a44848b0cec148822709f218a410d8681245618843088245078607ac84a42458dce1cd4559883b0ac62f0492f8825074a13bc12282dd0649091665e8993131e091461b44f98d0248ac10d81eb07862afc84a429184361524148822909b7009463342918d1a0cec33e83410a3215242a3821b052112f650c863b148512b655983258c762e3463b83b117c10b2e41d88172209054660c83250452054415382ca890f477c2c982888907205c88d44779752330a220c6810cee2652217c6291bbd104622c845705110e8e67f8560872b31d431d8cee86fb18f4677421b843608be118822e84370e8c1be8395043610445a4828288532f3c2d08cd30afe32da208c4630821086e1be888b1156086c57b441186fa222c4a488ab04360e541d1828b0502188422a930687f3132469743cd8c7a290a1d1c37d111622ac10d85a485b30b8416c90f0852b302c6788a43176e0a54652414986ea05221cec57709550dc61b885f70bf2443a1b8d0c30bea43321adc5b90ed50d5e40a8af686a71f8c1a0434d81ae07a219fc03d0076000a19ec2890f120fd218bc2d51025079637281e485cf0b9c18b43358d0210420a4c14906790c9e447877f17750c5e64f8ce10b0e0d4a173cc9706b60d4a129d10f219a17e488e42398fea261a11bc5170d09089e1298340844b1a941c091ba84431b0c2b78b6481f738ec99c843d0aee4a5c7f580590026089405880d901f64ebc8c741ad886201920b3c0f100f1059611b88af0736369c19d842908760dd20a5c43d00c904be0a6814707b1044614d84631d8100960128bc3004a47040a58025022231440b28229025e2e0431b8a0314e249a45c684870eaa04d45cb416582223144097822d029600945c08b1b140629c493481330ea9052e01291c1004a052c0d68de2829700948e086b3070a0594097cde3004b04bc0128fcd182904be6268025804a04bc7e48adc825f06e4012c111025e059c03886970d6a20941d2814b18a2009411086270462293c8a98681082611dc09585130eaa2a2a110c14b025e01c434b8167004a1ad441283a50c4e454c2098a7f14222d1c615414b825e059c496811118a208c40a58441085e146c1ab4167804a04bc088816700e21a5c35a8825239a08e403886970d6a20948e686390c6e0884556416782ce01c434b86b5104a4734012812f022208b462882270d2e090c8d3875514cd090e6da83f91445089e038812f004a059c088822d18a21a5c35a8825239a18dc1108a6714e6) (ReplayFast.packedGroup 6 0x9941ef909c8153168c1e581fb0486402c78d8ffb0152401a0aeca4516be306c6598d71191d02a612f84571fd24004801803f01a212cc3cb8711091a496480288bb26524032053c6e506ee2b5c57b407f8a8e009e21780270a9900ce2b783a2804f00cc0418081085e0ddc013924f04aa0bfc0c881c90359009e3458033010610bc1bb81df035a009c131875707c20d92013c377006610bc04181df035a029c0a3802708c60a0c17b875725ba0efc07283cb00fe0aa410e844b08be485c3298363099611fc8ee812d0036432c88c90f9209241cc88b82d9070101fe053802706ee00cc217808303be1a2c0758463050608440d68757025608c4347807f06ee166c580801b0d6e085488c40a7804e0ddc019842f0106077c23181ad05ee0e840ae84710b3610e400d82e72231009e1bb8033085e020c0ef81ad0d160204126825104ba04c4013835d06c22b4407286850bb2051c01b845f081a02a4217808303be0ddc32984d10b3601fe0538ad8804f0974135824d085e0ddc03f875703c2116405481b30376117c23885930b3604b400d802683c30ddc8b2807e83bf0ddc0e4c577018e0c34137857e835b1a2c0408063049a03ac27240c78e5206b2031c459002500ce1bb80330d5a09542568621085a0c34143823b003e11048f640338b4a10bc2a6842f06ee018c144861105020844019868b01d6077c0958757018e0e642bc81e1039211c40538d4724462b620e4c59b0392426c5c586b7042b3c5c59f41e18af21a2c1eb40c782ba11c406341df8c22086c96d8579018d03ae33a84da818f0e8490184390b360b9c83a83bb0cb9018e217854d00660d841ae824d085e0ddc345806301d6031c1cc814d028e00dc28d840d03be11949498b6b033604b20efd17504be4c1a063c0eb00660d841ae80c68393166c214909a835b1b3469f40eb8066018c56880ea8337006c84e40eb86ee371c29681ad0979018e019836106ba0f8c0758062825b194c2cd8429090503ae2e280c78d1608da031c03307c60d841ae824d077e10bc1bb85c50d160f2c8b8835103d207240828063018e0a2c2328515084e0782063c25f1df5018e2c980630516300c232406395a2097c10d87af00c6480c098838b1db60e6c2148524806710bc1bb80c7006628a41b282890eae4b6c2a64033885e1534075839706ee00cc1a58251018e01fc10a812d033606ec15382c883371a2c1ad8b02825b03ac1bb807f018e0944019834b042a0a2c115842f08da109c218844b05fe04a45be812d03be066c072859b095e0b9c7a69101208e43dc8048fb903b20c5a096d17106a2196c111801b025a0e2476b4223a20643e47a7910d22323eec824900b05aa12fc0ee8812842b097c96d8efb0376088a075c37700fe031c019834b049a141c14592db23e604ac3088251085e08540d981a703be03942c9845d095e3c9407584811f6a221c295933710c5120663386bb104a4734564421584a245c40e481e9020a1a4c217825f07360e52019c42f0a9a0ddc0638f2700fe05dc09183a30b3600cc00f875704a2093421783cb06860854236845708620a2c11d82a9072e12040d381cf057a0b9c874910120ea307c80444818b3645c45c384810cb613f42ca801b0729165688190f91e9e445c83b9119223a0b5c03381d5128115fe1cd89e48acf0a040bb85638062007c11d4537a18612fc86445259e9a43dc0778524846f176411b452d8b36371c513909a8a4b392487b90e90eda42d20b2c16513810f1653483c482e71abc0b945218dca0e5c186888315ae079433092168a2f189c372851303f60ff43bb830b0649144e313842f1662143e2718433235a457a0dcc1b91899141e11d8c0322d5140609d8c8489f347d43ab81ca83231ab40c844ef9a7a2f12230c25501ba118459c8eef050d05ce1958172889f113c21544e588b211b221cc439107a1bbc66f8d01177632ca21cc4291a021a6436f423188721a2c1ab823089c30c345804439829a10e497842459a12465a100cf270745029e218853d09f609141268365077e0a741d18341036e029c100446b83f60c2c23583d2832f05340cb44db8cfe1a0c2ce424580ca13ec5bb8147048a00da230c32b022e1182101c2030d3511c62b58470895b18844de447189f60e8a235c595026e3a9a230c255222906460c89114887f0c548ae8a2e815310ec1cb82c5059a02a4098845925e206ec90b807e843b093410e8282878b0f141a5443b81262a02216c031065209348f641cd815e0e7c2bd8c6d085a07321ecc57b01563b721afc6e722950c8e15280248627087411585b508950a9606e807380e20c4c2a38323062610c41c8807303be0c8c2bd831315fe1aec41586ef104a47349378387256a1314184853d11ba0d7c35f8cad042218d45ad83411d8e0f64152872d17ee2ff2039c32307222bfc35d882518da04ac31a80af16b601cc30640a78106029a216c11918a90c4e1c8832315fe0e642bd80af061a3bec46e8211051a1aec412863516b6183409581cf030a1e3c31a8b5b0c1a2bb47808be6821319c478340a7814e0c4c27281088837045c91743e7847a1822191c5db18e10926191824887b3473431a8bc718e62d6a1e6c94313f10e4603883910bb637c21c8c63501ba2d6c4958825239a0e421d4cb4f14722a644288bae873704f46384391949a))) (q (ReplayFast.packedGroup 6 0x42ac24b809f0f6239e420090c2813f125c02380ed0e320adc04f41f5896e12d486683af219103d686580dd1f3a125c076908701b242f414180f520d2039c26b87cf25b20fcc0d381e90a8e3b141218fec81eb254c24b80ed210e036407a85691092137426b90c5219a168c25784b5024a432485f83b9069a0bc40d38743217503d624b804701da1f443e787b125b20fcc04f81a703520aa41568fed2176055c07a850b0bb6108a00cd0cb01b2122c05a82a905b209bc68e8019215642ec20b841903ea2cf216cd0bd0506031415e8528803309bc68e90ab217601342f381f5003108ce04490bd0506031416a82d1217e08cc85d42a788be431a150d0c300da12cc06c87a100360a840ad84f1217e20a485d42a1a18643341b88dc319750a7606e815684ef021c15091a90552433404d82e3242909ae06e815884a31c4c6714239892e49241f9423188b23cea073c4b32185036606c80fd210d036611c8f9d0462431c86184b31e760364073424988ae430210bc51f1a1d036611c8f9d0462431c24b90c101a6036406b9087042e1042073c231218e039c6768ce2847303dc84342378e1a338a119c2bd230508c60829086845714d481742239b46368436b421d8dc6188c3bb4171839e0a347e241298a661bf427587fb0251040633c86c30d9205c41168a4f0ca611bc10e80a302020b3413e827b053508761908b2a84373e9c10d849b1409086e219926e842b0a745184209929e0c8c4f141ff90760c8c55941fb8b0a1d7c34d41f78aba26720f9c51b18a907c62d48b5a8043008488541e58d66006c152838483c313042ff93631af6005c003930f0891077e04587f683a332ec2fa8f7d0f7a0a94324861680e72f240398bb683930534098419b84221ee20c8c69d06921c848d8415da39a0e94199866322cd054619f8078826f01b404684b9256d04261698e26815302a418d8ca681eb07fc06e823a81971614627869a818f12c42468740818b03cc8fd8e330552122c07a40b9a47e486c29384bf123237da054c31b08ed029e3ea81d08107019c0368f4880ff0b344eb40498992196a014c32b2339000e1bb80030052189c02486e50a8e020c03f801b014e02a413781fb02ae0dcc6ee40a9929604f2053c37721961a241a18289050e3d3c15c90eb0bd248a43848ce31f762a248a4805881070ddc2c789e70a4101fe1bb85168093012431383770bb60f2c1a1850b086e186c50286530106029c00d807f2196441c88e90eb0bd21d7471192290c8a1dd438480a904de43e445d845f222d02a61448f4f0082338c2118fbb09160162041d2910a0900a60018377049a0954014826304d609740408083129604f4054804903f6148428940a9929604f43c583770a8e10dc09880c7002610540968119081d00a6001878b0d120ddc014862709b202a40ab82090a9a1b9423581e5228e0922054c3770c4e136412685db0796142c21b8487014e006c03f8f4f21d6441c12c804121f203bc03d870b0e22191492c84230842350424583ff01723eea053c78b18cd01fe09e843d0a3900a612880030f160ddc31384d9005201fc00d900b0a9a1b94053877707fa0c92053c3770f16189c00d854d04a2275c287813d04b22bac85c889a80ff0ddc28b80498f161532014c00306ee189c26c824d086e00a4013823300261b3436a8238805310dc2a3806504aa1e2c1bb812c804f38ec09e400386ee009c372807f014e000c0ab820908d615d40f184f9067648b4195810906d5000e1bb80a700fe009c21780a9010603141df813701ca00a4186826f04fa0f7c1ea800308d615d475381cb08b2056c26591dd1f62133c08580490336205a024d0cd201a447485b9113221243b41b88049080607da001c0c5004e0ddc03f80a701520efc09b808301ca00a4186842f1006032c13e82fb01060394257813700ea0d0c4f18d8b1fda39cc803900b000603ac0f980ed02a217cc35690232336400c7fb815b0f820bb4584858d201105467f684592002400c2f385f919cd00a625783770b4610bc0fd80290197006c1218ddc80530ddc1e589e31fda3fec80382d301e600a415482fd0ef219948f3402986ee3fec80380f31fda0efc1e583432592000c0a8828302ba2bac0f88ff70052032c17c415185a60d0c13b8fe90b9e389a062c0a906ee029c03f80270dca0f2c1778ad702a20dcc1b28f27018a477c018817682a30204372837715ae0d940bb80310476118c14140a986ee029c03f8027085e02a41d083bf026e064418683df07aa072423585751d4e13e42be8dc7148a006c1dd81508393009c03f80a7015206441e984af07be0c341df813706ee168c21781ad00360dcc78d9007201609c47f4839b09162d4a0d6c9e31fb10646013807f014e02a41df813706ee168c25681fb0a5e3c6c8038ffb01de3fb42089001200601043b884b3201a1e5c994848d200902a61bb86e507960bbc1b28ad71e4e02a40c88373018b0d0c7f68fff1fa603147fb41918dca0ddc56b91df00620ca41b640a98dca0ddc56b856706c9029e03f802706ee095405381571f7a11ac0f182ef0a120d741b0833b245a46646fe8684814f094412683770b460f2c054808304c607ec09b80e5095e029c121815d9ff6401c07991e70fa649641828fc3055216247fb40a984a2029c09b837704aa10bc0ae801b0152) (q (ReplayFast.packedGroup 6 0x421a00bd087002e069c00681b303c641a4073902f0a821d5a073c5bd1e7603a40338087218e03d4073805881eb3cec00587090ff101660e9800b247e030438a85971a0a0b3c1d68343078242fa00bc01701ea03b40748059218d03d60d3800d0b4603d422f90c7218612cc11c40f5834e002c79d83bd218e16f4843405f8e1a1fe2006c00b00be0604860800d01ea069c0aa848b093a3e740238059032b1fe4074880a82ab017c0f4800d8302430402f800d218a065408b81791e761174865826b02aa015c02e82011f3909ae0c090c1001a06540bc8f3b0082431400581a704d63e743fc80e90926202a135c195022e003406e922c832b40bc0ca90c4840342ac2f38de4832b0604860805f0016117c79d90c3097233ac02f90c30a3e149c94990c88303114402f4179822e014413541459e76002c3b9405f80be421a09ccd991a1d03d6006829c80bf431c006800b01b203d4860805f08b2115c79d90c3028a06340aa91612192042c8178527027237da0a2d0cb12a6431c79d80f12186002c0d381bb03663e74834803b0ff21c2438580c125b20274686848b218a101c6a5814503e608dc085902f03a602e40ca9011219103d600690c301ba12cc0ab81a703763e74023801d892e03d2006c00d218e142c005851b0a3243042a482010916007479d84632186432c0c08251048a05e2128c4010f6e4abc32287d1049339e4855826f217a03cc3b14245848a290a0c0c181140a4622122c61314a500760058041003a4c0a100c51b21820034863850b0016430c200824504923cec02082012605092600585491436118c03890ca848b146c24a90c08403374c385400d801a14f40f6929316d5003600681e981b207a20f6c00b0b36289c86441e9898a13a20dfc4c709d100360069086803b430c3858645062100362bb848b0a16002c218853d21824ad43ab902f08be117479d90cb2186010418887ad0c9e486c05c87131caa43249aa90cd075e42f2005c00d218e421c06c85bd03d2069c843800d218e16f40058f9d003a3cec01d80e908a2430422e8ce321960a2486187090e16100490d92d919760274866848b07f105ce06e800302f5002e00690c70016016622f8f3a801700348638059093a43142458201210e05cc0da906903763fb408781c3034e392c726817d205e4a140f681bf07ae206c86490bf217a12ec2a882d501de002a02cc01d001a431c22e824500b20a1a122c00d218e421c0b981bb1fda007479d90c308a24304200845d2196070c0be902f040206fc29b81b520d207b401e8089021e023c85e80ef0b9a1ecc51082cf07660dc2100d08702e6070400690c71c9639342dc4173801a431c05bd08701b2267a00ec2a7001b003400e908701b216dc0f4400d82e6168c00e90c30966003484380d91c9639340fa8f3b01e208048f980b722aa3fb4245801f00b605f426a90c1205e1f442008177255e147c22342019c9a392c06c9087003a39c20face71259105ce00e908701b207a200ed0c30966003484380d9037606d40e18fed20d205cc79d817d007a40bc00e81ef037a07b60eb90c9037f4b0429a81230402166a0decf3b0112392c72683d7103642fc85e82d525d9007600690870382070c00e4173801a421c0e081c31c9639343c680d9210e07bc00690870386392c72684631036014e86590870796430c259806d217a03cc02990cd06e24d5c3bc86c100ab01c430b4053a17a06d483480890382184402983e3217e075416a80c480a741a41fa879f2192075c1194031a1861af422690c50c020dc200bc4592181003600b90c100a60034817908701b2392c72684591e7605f47f6803103ce06f43ea4031a10e005c8608053001a00c481784591e7605f47f680550a3605cc177829c82e7014c84383f1001a40bc72580d9002e430401884591e7605f47f680551c9a06fc0f4405585d2140a018c365241e421a00ece4b1c9a1e32006c0172182116479d9087001a3e740298177005a07d40bd80172182036422b90cb00360074862828306e2182467a854b0e76091200ec491003900367ce9087001a014c0ba802d03ea03b4861806d210e0b0c7f68043137241a40d48175021600c402a90bf03aa20a485d82e504ed01560ba802d07be0cd40f6400d8a3e014c00b90c11f3a421c357817304a23fb4021800d034e0924865895300360adc0f6873b0a86430c02a91f11b9633d486284cd06e10ade1248f9d002e43040298251001a069c7f6804302e6147c3f2832900ab432c4a980d92186372c862837900aa3cec1a7837105070bac26687fa8493005c124400d9fda421c06c8e4b1c9a502c0f385430a7600344f1801b219609c439b839a84a3005c86080dd046f045c0f940f581da2bec04e4053802e1044860401d8076481438592d901da02743cb81a70b4607a200bcf9d092e011c20984d3002e014c07a8237012a43142538403083a0374285802d003a23440ac813b1fd908de79d849701da421c0fa8ced01a103d600b8f3b1f3a027e327825080a7005c79d90bd1f3a08dc24b87190fa201dc399884905520ab485590cd166a42ea00bcf9d092e011c04f801d003e014c85584632196179c07a90bd0e661c5c38c80170bc103d68618497008e421c2008e81083e0dc43d683af2436432468785270a3e05dc817409f88c6432c07a8f9d04de) (ReplayFast.packedGroup 6 0x5e41d9094802b035c17583308017005c22f8f3b001a3fb401e801f002a4314861800b2631005e00f90c3002a43140068fed0016431c35e926d0e26005c79d803d02cd005e00b81a700863e748438019002a431400f90c30d7a1edc27390c70a82116423181392195006600b9087034e010c7ce81c3218e392c726801901e203cc79d90bd10363a6a00cc015218a007c86186bd24da1c4c00b9087034e010c7ce81c1038606d404790c7003200347f6800b01b239349448f3b22c63a6c0b980310916123405a90c1061a116c0294031a10e006400a90c5003e430c35e8017034e010c7ce87b7263606d483492ad01cd005e00f90c3210e0054862800d1fda002c05b90c7002e459479d803d01e2020a00bc0b7218e007c84390c3002a431406c8e4b1c9a168c00b80311f3a03b424891588063270c0fa84a3103d005e05b90c7002a431486184b91e76421c00a90c5001a3fb4005803d01e2005c03c90c10e26199426a848b09222e1c7ce401f803e147c8438019001a03647268177005a048c09081730251007e28f908700320054862800d1fda002c0d3801f1e7600f40bb804f1e4e048c83480310b6216f486490c703ae154407886da806300cc0f6401f8a3e421c00c8015001a392c726817b1e4e05dc0758c9b20d200b40018e9b0a9615948438015218a002c2d884632192432c2a8801b1469006600a90c52186101425c908701b23934817801f0032147c29390c90b6206340f781a70062023c22f846301ba000c86390cb00a607441d790cc80633e7422f8042803300648178015218a430c35e800d1fda043400a90c5080a12e400580d90f6e1eec98d916d08e605bc6fb816d26160d0c8649069217e02440ad8ac3117d007e81790c3002a43140068fed00163cec01e801f00b21af200fc0311e76006481790c30a3e149c864800d1fda00f400a90c5218612e4005801f218e03c46768078803f430c8438015218a002c0d0801f0a9e128469b8f9d00be1f12018c00d1fda3cec01e8019205e043400a90c5218612e4843800b218200c402590c90a3e01b486381a10a9e34dc3e2870d00f901b600a90c500164c0c07887130cca30b200fd0870b6203640df4019801a3fb4817810d002a431486184b9210e002c06c848b0032431c00f90c10062432426381448097012c3ee80598f7649b48b68713055e4a3200fd02f003211448634019891600548629087092212347ce90c100b62e1c5be81a7038641a400c80f1046100660e9800d1fda005486290c3097201b4843808d0016116479d803d00f206f402c8708802b421c06c80cd1f3a0054262849d018d005686390c30016005486080191e764c0c38986650e1a03c403380e9019a3e74059902f02ee3c9c00f9069011202fc0eb90c9099634ca05fc4b3012a036495b82cf01ca133486681df05ae42ec3b190bd09163472059c4b301d2013c00580152182006479d93030e1248fc38680f100ce03646fb90c90b62180c1dc9069059e02240e992b6809f00340c08fec803303347ce80152182025406c804f08c6430c865806d080212cc00c825101ea11241b884cd024a02cc85f923f017e42f416a877b0552359483481d5046502fe04a800b01b20a0c1d7902f1bee4322059c4010f5a1f34124401981b203347ce804f218612cc00a90c1080201b423190cb012a00347f6848b01662df40d390690112043c00c80bf03ae074c86482a1205d04e606c804f001a3fb4860804b0016343c128848b01662df405a81a720d228140878a2b082e050a074c0152182002c09c8709260603a479d41398a3e0054860921b1a1e430a074c51f019a3e7400a90c1001a3fb4005804f08c6430c865806d0802343c259825109162df48348089021e04e400c902f03ae039e29a90c8819b005486080e70a3e0334861845f218e010c07684971a1e12cc0d392af0fa216448b240cd81ce025c79d80e91e76147c00a90c1001a3fb400590c302a21c2490d923f0fba033429b928d0455039e00680151fda055483481a90086117c79d90c10096002c0ca848b01cd055600a90c1001a3fb40058f27205e043410290c9218614dc018cdf70a4e1ce493687dc802b00347f6800b00623e7400a90c308a2431c02180ed0352421c83484591e7605443848f27205e02e410290c88063101c0068fed00160364018849f00b602cc0d384591e7600f422890c701e201e438584e702aa110c285814303030434087902f1e4e41a20aac45701b2127c1068cf9000a055402d80d9093e02cc265925b2349055624f91d0828b16cc2744083a62a01e2021c1451e76431c0068fed0086002c041414588b2431c860800d1fda010c00e90c281eb00347f6810d021e40bc8348f27042e430a00ec4b30039020e24c81948063430c02d849f01b229ac10684070a3e00347f6800b08b2114422b853d1e76431c8658443007a03c42598cf900f2051400287090fa2042c90d80f5006240bc29a925a802b101c28f809500160364043845908a2115c8618f3b0106431c86580f10ff212cc0a287090fa2486c223844d002a0dc407a84cd205e14d486487fb024a0b3c09390be81eb002c387916d096605b46fb906921924b3c0fb40e7801a3fb483481a91e76002c06c90c1077a431c26280c78b7a13a200bd30326a2031a006c00d0a8e0a7400b8f9d0376)))) (q (q (ReplayFast.packedGroup 6 0x1a340ab813e808b00343108187266200342f9851f0cd60284083831501fe03e48fb826104b23adc6918d591c523abc022834e820f19ac33380e300290286998866b0cce041c050928b0629061e0c38217060e0f1a10bc217030e1e52110c2711d7d085e0c38ea90d0e009441d41879a860032024c65300910236333866f0d0e0ba417583671076205c76a400d801a09f413d82710a3e38a4691803f0057117422b8eaf1d6e2dbc756400d8d121a1c01584e1005600343438653042d012640b8ec2801b1a1c2a0802b0d161a341108229011a1a24343868d0d161b4c09486cb0da204f47de8307061e00ac67a8eaf0bf217d40068ec30792098c0248a31030d08a6343802b19ea09843298bea84431a24343802b1601085e40b8f1080ef3afc10b82791c4e34ec914803f0e124812015c6890d1a01c43298f1104420ae41728e3d045208ac19183431d7e18ec31a8b5b042609841bb82791cc634ec1708e270eba4b6403b8d6d057600aa115cce90c8633c2114c68919ca18d467942218d1601c43298f11045201c473f862d0d1a2d6c8ab8a4c842f38f41368ebe841b15bc057847d084a12aa013d245004e3842104cb510f7e301a102c0dd0d66035c6f091570eb108062ba925683ef15cc27184a883eb037402941ed8d66160406b41e98e9a1ae44128ffd00a5069631091f680730e6401c83f7034a0f4a0efcc0b112e2c5c52c8b4283af02dc92f412182422d420c5c18b09dd04061d5840a818b15cc0808e50810b021406241d1810a1562093c085024d070e0429364838302143d941bf810a24720dec08517a506de0428d28835f021440641ad810a38ca0d5c085256d068604291fa833f17f46a9405f80be29820cec03b0db1066654b8195a14231f20c0c635199505ce35b8825239a060419b819902e5060635b8825239a1cb453c90a117c905ce03886b7104a47343968bfd0c6e2f6a02fc2db00be05cc54783b713b505ce50e8b93150a181463c415d827605720adc15b224612dc894417182e20ac41598e6a82e338841568e2482df1bec345848882cf1bec19c87aa82b712d42619124823f047c748819e810301c477540638102018a0aac9e300360822058c6e3187202c40aa830d02b62564163415b916603746ef86a7116e09742a585490ca600645ac8c8919522ef467b8cdb1b3e292a0aac8b30ce21b8c05886870a9621dc8b240b19bbe22dc3718397061a195419e824b051102360ab81eb0359022e3fa8157015e3282036c43d0a3a461c204832f00da02c2042c08b010a1aec0388084811724c406e88250f1e3ac40298084810f0dac1798368810b0214043408982761c02043c94713a224c41d3808901160e3c3c787a322990216042854b139902160438085139a03740ad808d02ce05bc2a4854502a905be3f786f51d62152448b41678a922352046c089011a022c56287e70fda104c363816716b618d447788df0c6618644d94167811a022456287ef0dea1fac3ed91ff1d6221820adc15b0a8a25ca0adc86f11b6056c2a4895e82b735c448f415581120234562912f12b9021e04289a5131615144bb84f30112023406e855716a21fbc37a8eb1180d02164e686e30d0e1b0c04289d1134624c40aa890d01ba021c4b4853f0005021e044808711ce3ac411087930dd2227a0aac08901160c741d883930dea20fc14785451305054e06e8b1e826704cc5a841518612050e95282cc802f0f0c00b402d805e00b40a1414ba12e42742f3907a828b09cc18f4143806e20640a9413f841204f66c58d8d0dad017e4fe805f14de04ec52f41338176301a094c123025603740198133027601c41488aa30a7a32cc0948cdf027a019466783b508ce0e549378b00827b10c41ca41398c5e05a40ce41298a8e0a42091c245149504863968c0681873a4c061410981ba0e1207ac6ed0be103b601d819481d703b468640e98d2a404a052c39f0149039e0e990e281b30dfc0a540d780a62d7a066c56b06810076023801c818f14e4331858a817f00fc11f8108816f006c35d40b5845a279c09e40b38d9e1b3421f4091822a31fa041c01b0066020c67a813b0489020e00d8c8e80fb2b2c38d8bf3141605a45ba40798c4e1022037c06f0a92294a037cde100de282429e8a2d0d2a01c409f89f9131a13dc013c2110256009a037cde11412278403c853d145a1a5421b80710d6a20943f48f5714660194095857100dd01e62a38a3a80df03744fc406d89f6158403291731f9d017e09a8133161d014e5ad80531676017c5a58b610d2229cc02783cd14cd017e4be806d00be04f2036cb6100da2d4402980710d7620940278a6710561bbc38f856d0d2245fc5dd857d168a303c0c28243035501b65ad8b2300e216a42b6897d0d861a2447d8b2d14a22d8202fc22d154d014e1f2897d009e01b402f8b5b0aee1a2c36185a911f6014a036c05f0a7649ac038806d0ea21ad2036cb4b01f604ac21e8a670aee113c7f58097035e062c591405f81f604ac21e807114ce15dc5a8844f0d762bc4412857d0e3e06ac0d88185012e17ec7f540598d2a01c48c6901309a6119c8c74053965a2d8429d8b4512522c8a027cb5b12fa086c2d4404b80ae04640db8152808715ec1cf80af02e201ba011c035004608ea019d32716bd00c60778299007e1da200fc79919c50066005892304a5) (q (ReplayFast.packedGroup 6 0x2405087271c6101562f9809b003e3adc02a88070d82486c3898eaf240a002439340558be60152052c00d26421a1c05280d38c2e1854064c68d03c9029638e877506060f2c08440a19c6e096c75b409b84aa1a1c346801f1a6a035c07985f3047a1a2404d9269014218545db8cf10e3a1ae43ba8823105a1e1408091ef05aa0c0a050c2a50f2a348a04dc00d0d121b4c343868d0c2e33bc403921b1a46096c68a804d24aa0b346968c351fc634c203bc5e71bdd013668a85e71a55007e00f86870d12020200fc01f001a01dc228845d009a3b8469d8ea11de2271c384921b0136147c74787dd0be612fc2608f0b0f963c4204dc45d1a76007c228804d001a3a844e38709243601dc343868b013616b42a6409b88ba3bc42288ee108023c2c25f8449088e17cc2938dc9013613243d7409b95a200aa03bc07708ba34ea04acd3b012709a4691407780ee17cc006866b0cce024c228845d0c163bc48a28ee11d420bd420080ef106e1c2490d84491fc612fc77e8f0b012a071c70a4093803e117471e407780ee194c00f845d001a34ec7508e3d1da23c2c78880ef007e0b540ee84c3038102366958d2d1a2a091c68c4077803e003436886d30d0e1a2c346866d098e01dc06980db256610ec0a081f704020e6c1654077898e15f400f800d00ee013422e8ee11a763a8471e8ed101de0b5404681050b6613a4245807b0e121c2c386921b0df24b643998d6d127a3bf477881370b823f8c69b81d903aa1a7c2aa408d88ba3852026c0151a56013468a407788a6007c0068d3b1d4238f4077803f1c2a071c2d9843500f6122c250870b1ada4b64399401f88a2007a015cbeb18b5007e0158611003e19ac3339213003e00ac04686870d161a3412d8093003633d405c86fb02ae045c03b4093803e1a1c015868904b6024c0468211001a1a2c3ca80a5079633d405c86fb02ce045c1548d0b1b66026c6de4093803e00ac0468611042219ac33386870d161a340af80931a5a341c12d81570c16028468c408d8c221a24343808d0251024e0af86110d1219ac3338687012603246c992130251032676c8611042219ac33386870d161a3412d81570c16394c050c077014a17e467a40938c22084434486870d16024c3ca808d04b604a40528cf50172059c15480a0817336542fc8d7e814b1a343448687006604a45e08ff881430f2c006868719ea026c74885f91c8d026e07789eb0e224964182409382be1a1c345868d0036294c0be809300ee055a049c6870d1635e42de854d1cd20ddc2ef40778036254c30886d10d1219ac333866f0d0e1a2c12d86fb02ce182c1b78119014a33d45f584c9024900ae00f800d0da21b4c365802b00ee3a847708ef10082100404d82230126372412d80a10e16271a050c00d1d4203bc778866b0cce182c73187711e22028473f879b0e4a0d0c085817481431324064409b801a3a8407786890d161a3412d816702ae398c37d82a9034e271c085870b0e4a4b6473f809b057a35b2049cef1011a024c12d8e62812705f40068ea101de4a2438480b91e1648fc08681e102d63c443e58ed0811b19ac333921280ef09d400f402b803e09d469d401f803e1144756401f803e00347428d231d8600ac75f89eb0e12486c72a8eae8057348c00f825f0016003474280ef1d861dc4757401f801a007c22e8288803f132417a801f00ee00ac32b4077927a16f46fe401f85ea07f412f800d003e01dc59a8e851a46356473782ad05a229f203bc00d0da632b4164401f803e095c015c5f3001a3a146918eaf1d6601045dc401f88261b4425586890d0e095475f8d591d66124c8bd4015808200fc717400d8da600344a98015003e08846b7401f802a003404988c31cdd005600680930da6254c04786890d0e098413c827b04da398c69d8e7f1ada38f46b781650562007c45e83430645003600686690d1a01dc00a80ff07d6000c050401580ee040c00a800d04fa023413d826504e2348c0058e2903de00fc22e84570b6200ac7578eb71d5a3aec29380f1080236dc0df810b02ed023600686870d1603e203bc01504f637f200ac6890d0e1a2c34680151c2a01dc0ab81551af101de00a807704f2023470a8261001a044c0838f270271041e03b827904c2044c00a808d1c2a003497581070273342c68c86890cd6199c34381391a59044e00a8077011a3854130800d0d1219ac33386871be6044c0838da91c1204e630585f9027233d2089c6d10da635e40e5817d1e4e36a2083c6d10da61a2c3468f270835023670a868714a61a2400d8795061a0b7203bcdfd002b19ac333810300ee3afc0388015011a17cc757860b228a096413184c9099a38a46918eb705263aca046c0770d0e3afc0388cf5011a002c1318d23001a1b4434486d30cd21b2c343868b0d1a00cc0948a8d027a0fa4493875702ae35646ed8db7034e074c0898ce30e1203040c989fb01cd02362fc8eae802b19ac33383d301ca4fcc00a808c80ef1a1c03b86891dd501de130868707d604241a182fb0d12006c05b8e63105a1bdc9428f0500ee0b7c17083d11992311a07fc10303cd03e60f1854c808b10a419180a8801b03fc022826104ca003418580f91a460964714803f0be6147c3358eaf20b60d3c97a8eb681ff003433581a481f30034335826304fa47da050c6d10d121b4c36586870d16) (ReplayFast.packedGroup 6 0x1b4c33486cb0d161a346f782751c2a006c51e8d791f7a059c154808b14fa01847024001801a007c00e93210022002434486870d1a00fc00a83cb06ee0f6c03980010552001c72782d506061dd43868ce300f600f401140078d121a3416983030eea1c34711883719c601ec003803d006235f46c78563068a05d46b94001801a4c8436886d30d960c143ba870d1c4620dc671807b000e00f40118001006235f413a80b9044500c6345868d02ae0b0c0dd8d4503463572011c68b0d1a353c0188d7e802b003400f801d264200440048023050a1844310803b002a01ec36c8c630e26397406782d705a2199426b8e671c863a2c2478e58802b115c00a403b801a4c8401d804905a61a1c34680d70d121a2c0eb863d104a20b46428c4519e2473437b81f9119602fc9048cc480770ad470e4023807e0024344868b04ea008c731803b05521e540b3801b147a35fa01dc03f04ea00240118e63003e003400e93210d161a343ca801b147a35fc0ab81a70376353c01d8c1719c5008e01f800d003e0074990801105a6008c18087750e1a388c02685828047004401f8687003a007c344802306fa0b4c344801b014a03242fb8c4519e241645db40238d121a34154856300461a1c06b82750da2199c36986690d961a2c336863d190a26ac0b78a430276088a024c6870d120df201fc00d003a0044004828100161a1c34680d70da21a2436986cb0d1600fc09e803d0db218f42808a42807f1a24345868d00ba05640ab856303760aa40ce8d58803b007c69a803f1a560124683868b0d1a055c0d38d2d003a340c0dd8d10809b0d0c3ca40498d0e1a3406b801100123464169806b003e34d4079868b147a013402484b500ce33240ee81ad0c7e0682033cd23007e0024344866b0cce1a1c320860f00cd012634586870d1a035c51e804d1a4600fc004868900921c1c033c1291a7609d4046404d94aa04ec6484049947a002400686890cd6199c34686210c0e34ec14486410e0e0794678403f807e4c4c3448687010234ea01fc009001a494a018c1bb02ad004600f800d1d32347c99080110e164b6438480091c8e00c4024812b009a069c0338e25050a00fc006868b0d1a115c7468e9107e610046aa81b7021648b2033c68714a61a344fc800d1d0a1a24335821104ea3a84091801b034a2e947fc404d80921a2c34681568093007c0068e991a3e0024723932100621a2436986870d161a346c38049009a05544a78ea10c7a3a1413a807e809b00346aa80110e164b6438686890d16069c39583bd01da03ac1548e8d09163a54203818f088a018474e8171096a06bc2c48e888093003400f8e991a3e00247239321001a361c01886890d161a34297800d00221c24060923f0e1a019c0248db30b763a24026816d1bae06d46fc404d801a069c345868714a63a1428f86950a9a37e47d281b507b616c45098dd71d3a161c0734049801a3a1402481a7001a3a146c380c11bae4bac08780f701863a2416f81d5024e1fc40e18e9d1cd613c4752403180221c2c96c870d0e12019c00686d10da63a140188d8702fa37e46d98049009a03dc0618e8905be049c74e87a1031a16c41bb91e2809b00346eb8d870da21a2436986870d161a346aa81cf035205541f98ea108ae3a32024c00d0cd619a473a811f1a4a3a2425981af1d3900c600686890d161a347de8157034e00c46aa803b07e60274746848b07dd00c6345868d02ae00340694011801a1a24345868d01a23a3441b8ce300f638946aa803d1b0e3a140b38fbd02ae02bc1f740098012007c34486870d1a00440188f05006601c40508049042633ba024c00d003e00243448687002200c4782804904b61b4c345868d01260b3416284550106366c0ab81bb1c1d012600f80111d6d00c61348eb68023012402680110552164c15482690d121a1c0188071160100c60068ea11c7a0aac73f4011809a09a4024800d0022002434486d30d0e1a2c346803108aa0d541ac809500e2024c04182cd013635f43ec81bb1bdd034e0dd8df881371a2434385e519dd0256006801f2642019c7508e3d1da2372401f82d503b206f47888e8b1dfa12c40e04031809a09a400680090da60124162809300620042049c68700e22c12018c00d1d4238f401886531e21013600680490022007c990828b0c2200347428e29009a0ad441b87130cca00fc0068e850d12318c06782d705aa135c8a18dac809b38a40068e85106e1c4c332803f0d121a1c34680d719de084c63180cf0c76135a024c00904b6097c75f80710d0e0122008c01104b6348a008c009012634ec03886870d12003468f801f1a6a33bc4e4868d006603cc369828b1a2a013492a8213059a0b1461a84551a620d541ac84b11a4e342c16a81d90341002600480950c42003400f8011013600242f986d31e0a3bc42328ebf04b6034a018c03f05ae0ad46314011801a007c06d9321049e026c00485f30d121a343108f051de211942598c03144238f401f89c70e121c2c90d862b1fc63bf461a85931cfe004401886350431036e004809481a70b3471e8c35007e271c77e87b508e9026e004800d0c423a8202ac1d90355002602a800d0012096c7424055801a002468f801f1d3218442f98e25243a1c44145864901a5002604d85f3003e015412d80d3001a4c842f988070d82486c389807b106e))) (q (ReplayFast.packedGroup 6 0x4c29e859b00060fec01382350dce1ac4186822511b9005e0a68147011e00dc0a781c900060cb421880130a7a005c00d83c3025e17548c983dd003a04b200bc001002614f405781c50376023c0018431003e1b1400b8685025e2bda00bc0af000614f400b4021821207fc880401f8fea028c2cd847900720424012802a8037053c0478147015e0724001832d002614f42cd83c30036171400f8429064601e4054401f87f63af4231826704f2325405e401b8002000c29e86c50d0a005e3a486b0802b0ea455584d3094a119c2a9912d0cc62d0c54892c31455004e00f853d0862151c06686c30006151c0098017072e1fd400a802107da006c113814305921174112401b8a8e10c4032853d01ba006a010c43100ca005412085470a7a21f4016805700360dd40a44017804a04240f58016802700042a386c30862004c00fc749002900761918294802b10c403285470a7a037400d8001002a01e429e80030d6201bc06e80d908620194095854702f613ec43e86c3003a0264105801f004211c429884a7030a06cc23d83d300720e84011807d19662f241c68acd16c5008e35c8323104a208c3c7878503bd0086000843100ca051c0cb854709f621f4361853d09be117c22e929307a62dac142847d040e00da00fc653004a042410f401d800200542a386c30862004e1c3801306bd0056000853d00061ac406e85470862019443e86c3089e008400e801f140a046c11380150896117477d810902c5007e57b853d0862151c00e80dd00ca15dc313929b252601b200ec0dd00ca006e0258470802702bc1cb857708624ad426f8065041a065c0a38151006d000e2a380030256004c29e8023016e20948e6871f0a92037400d8097003a001c09980d70176037c0d88a76803b0374001801b009614f4238401b800604ac01180b710561bbc41291cd044e134c06e85ab0265000e06e80130a7a15dc21892b50046006c00180b7104a1e3c2a3806508da01bc07d81eb000e19d433f8683003a118c22e84a508ce007c6e3826904ea0dbc1d08033026202b457b4033841e0a3410480e914c6058200ec577086211b427f80130a7a4ad4011801b0006151c0f5806f003a117c0bb8c58803b15dc218846d0cea14f495a8465003a10b4031401380f2151c29e8431004602dc412878f239a00cc2bb92b501ba2d440998121180e04ac108806508da10ac02186750cfe1a0c7f580ab002609341079201003e0dba001c0dd06ee04440014033804602dc41586ef08622bdc1c384d30b5500c63109110805b10c484b850b0916089c7ca845f008e3cb484c809f062100ae2148ebc804f20c4057801507f5008e2188023140a152477540238a92319a00ec37b04e6252c2188577003a3baa00fc75702ee13fc236401d8a7a0ddc00e801f0ca61ab401385470045009e236845f0cfe13d2011c65300a21d5c06e8267249e00b417f92ff274a137c26684a4803f007435983770036118c2a386e704ce1fd47798ee31c7e39941238f12803b01d405b882b0e7e4ad400a845f00de2abc133801d00c60194236842b1b064ebc15f80e3054500760958182802b117c113401181ba07b2006d1b914ad002e3548468801313b407a8d9c800f0604660800700122bbc10d870280130aa48e7400781ba2d2c5ff8007186e2a5c66883a701aa28ca003d1cf030200340058009199e3344003801b0021002e0048ccf001603141cd821119a21a44003801b02e500465fc8a95053e3e2a005ccbd0016168c17380070012333c00d8cd10d223f9a006c00903ea333a005c009199e0374029853d001206646674009885e001e0038009199e0e446604009800e333c0048bab152e01c40138194801303745a540078a92152c2a2859b01ba017c0ab838305ce4022000c00b000e00040048273001900260048001228a1b4434486d30d961a1c3458ebf025205e409e400d800211640048011001a3c42008c0090002451422c86890d0e1a2c094826702f200ac6be84851b2500360008ef11dc238f413382471cc5001e00380010016117c22c800d0b620042006c00b00124514000800d08be1164343868b0a9a147c00880fd03de00547888dc91d423c147788ee11d7e01a416b80f30966343c1ed92af00aa3b4200ac687000201d4344868d02522a340198123002a060a008ce15003a0044702401d80123862008c0011c1e38246fe84b3080217d413980771ef9001e00380110012003400084591db23a4477a8dbf1dda3ba40ad82d700d2076c07981ad092e02146b1401180021164005801d0012451473480010d0e099c0158cf519522e2c35c882b0e7e00446e485271e150076004800d1d8636dc75d8eb71d7e3ab474282d703b603cc0e8401582ba1cf2004c0010012099c13f866b0cce3032008c00108b2000403a86890cd6199c343845f09ea04a40c181228013000400686870d163a14004845f08b23adc7578ead01e6153428f8d0f255e1f4424a87628017118c0004009800200242318ebe8013003474280071d6e168c00086890d0e11647578ead052e002c12e8e290bce01c4677400788be00060008dfd00021a34006801f003a4c8400880090d121a2c6f982d3000e0f2c18187750e1a20dc03d803d008237bc6bc8e051f7a055c0b381cd00c1001e0088009003a00046f982d30f2a0d0c05f86d10d12) (q (ReplayFast.packedGroup 6 0x40198b96800b00cc0028053063244c4209806d140a01a2002c701006632448d387810dda3674012808919690006017803d0002009c00480250066007c00586cd0d9e118412a803100d64b72000c025001a0014008803b029600ec00380090002051412e80790f5e006402140018012019436786cd0d8a0164216800d000e00cc00885db01ba008c2888ca1047602bc08e800124590036002800c800f00140068f27004e002401980dd00ca1b34367841b000d003602f803f00761192003c6cd1d050016004803301ba115c00586cd0d9e001411b806b00390016004806f0012115c005803301ba003403b91c300260ca419581f3003a1b3c366922f0042003c00280068027002402c8086801b002422b800b0d9e1b3422c829b08a200cc00885db00b2037400b802724ae0054203802907b20bfc1b5800d0026418a014c00900161b3c366844300c2016c03a828a804f00cc011c0dd0039005600b800908ae002c36786cd08b20a6c02c80330022176c06e925700c6008c02e8dc7001e016c0138215002a01c414540278022176c25e402380660374004845700161b34367925708a200442ed859f01ca001c46b81890041005e00484590536016401980110bb6037400b8c54802300ac011802901ba00cc00e8011004e49dc5118a55149a080c0fd841309a6156c1c3896c804f00e401980dd00822d8467e8027042218dc2cc40418082012432180ca8083161406e8c530b4e1ffc1d28be91b3a2c8a015c023005228ec06e8b51006600e404882110e621d12011c029006628b40118c7b00aa002401c813b02ba1cf43d1817f079e1c8c0af83a125463012014c03301ba33540148a4280130024012817a80130024020822d0ab60024019802b008208b406e821103e2045457240418012396c01c917901c21472015c0410056009465a402b804a00f464f803318f603740428a2c804703745a24009804a00f4019804700560374025804d004601540298009150e367c039400996a2015c02885c70011008e02680dd007a00cc0118b5118fe0edc64f4023808e0134019802318f60374041404d807a2ecc02380331742037403f404b807a011c501803b01ba27e40268a2d1476161403d4047807a0374012804716a2000c4fc404794aa009465a8bcb0066012a020c02500a900ae023807d004a32d45e5803d006605a480f8041207e00ac025c3b7192100ae06e802a808f01f406e8033004a012c023808118f602165d080838112000a040c0dd004601fe2c285a70ffe0e940018d9d172d011e03e8033004a012c06e805300aa011c6cf800280fb0094025801f14aa013406e89f9145a1614501807b86320eac8d58db903360642025c03d0e09010e0088cda808347a4021402d808200ae58e804a8007000c0164027800600aa008c003004d002e005801080f3000c1a94077800632fa03ac003014d01ce001815280e3000c059406f80060f12036c003037101ae001850c80d3000c7644067800608ba032d0d90021018e00191e280bf000c942405d800635d202cc6a90021015e0018c3c80ab000c6194053800630aa028c0031875013e00181ea809b000c508404b80062cba024c0031899011e0018b80808b000c1e14043800607ba020c00316162c3201fc0031d3500f62a58010806f009463d40358a860042017c37b002100760018243005d000e00883830022151401e8035003a00cc0018a2318f62e5c3028a8a800700440018545007a00d400e80dd0066090c5168d691405000e0088545007a000c01f803717662f2c1938ba0806f004401f8629016200742a283190c0a197c57484130c7a00da01fc011006a007409d8545007a29c46b48a92806f00d401e801d006e2a745db819f194900f62178010807718a40084035802218a401a40398c4a004201ac011006a0e640588c130af6261a00ec0dd07ca004406e801d16b608747a840378022482c3129060803b004401b80dd006627e45a28b3b14ce00742178b1a806f004406e86a7241625f201ac0110ce223aa019c549002100be06e81eb02ae3f62016cb45165a2d840118b1a805700ac6158d7117ad00ae08a8c9118a62fa2014cc85194a2d5c82e8cf0804f33dc6258ca918a63042012c5450021007e30f80108007152c00f854b0005008e2c283ab018d00862a791dc8037013c1f240038006006c0628eea803f000c63340118006004463389e72571006e00192b880233bac001c01b0022000c05a89868037006c008c011016a0812003c55f000d007609a90db111d006e0018c708003000408d4017800200a200ac00106ad004e0008206801b000434240038a92000c29e8013000e00342a3801701ba00547c3807101b21ad441291cd01f604ac099805901ae381c7058b68802b000c29e8547002e0c8c3a6800d0026037400384310aee011435c8825239a1fa400a40178a7a151c0068013000e306c5518cdf031632ca006c54700f215dc218801708da13fc03780030a7a004c003859b008a006c1cc8523015e2c04191800d104620ac3f086ef0b4e32745d78bcd19ad005e00980030a7a166c03c80450036053c09580030a7a005c19181e8802f10c400b8b01006a00bc2bb80af06263bea00dc3c30041005e2188013002e15dc95a822708ba191c0a7814d028e0e7422f8037000614f457b80450002) (ReplayFast.packedGroup 3 0xec00180010ab5000e0008003149a279c4b640039bc2000606e800100660014001813b192200cc00180050276014c0038b9700120b0401b400980660014001813b1b22014a003c0330006001409d806680070094003803d16a20d0c001400780022c6a002c0050002037458d803301ba001459d8007006a0374000800516b600b45b0923b001205a48e487d7227a1e1436e83470c820f9c78e4009800e00d406e80051689001e002800701ba00040164007800e00040224007800a037400d803302ae013c7ed4005800e00940028001174235c45b94007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43407 : (runProg 6 (evenMask 217) (s43407,get4 s43407 0) p43407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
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
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h30 h46 h54 h56 h64 h76 h79 h84 h93 h99 h100 h108 h117 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s43407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R Z7129 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),(R (R Z4809 u76 76) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1663 1),(R Z5564 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R Z6314 u16 16),Z2652,Z2652⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z4054,(R Z7406 u16 16),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1017 84),(R Z4990 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1919,Z5774,Z1919,Z1919⟩,⟨(R u121 Z2962 121),Z6488,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4350,(R Z7738 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5308 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3333,Z6672,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z4610 u56 56) u120 120),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1435 84),(R (R Z5440 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,Z6120,Z2404,Z2404⟩,⟨Z3569,Z6912,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3854,(R (R Z7195 u16 16) u99 99),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R (R Z4864 u76 76) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1736 u36 36),Z5602,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6354,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨Z271,(R (R Z4112 u56 56) u120 120),(R Z7459 u16 16),Z271⟩,⟨(R Z1072 u117 117),(R (R (R Z5051 u56 56) u117 117) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1963,Z5800,Z1963,Z1963⟩,⟨(R u57 Z3033 57),Z6526,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4392 u93 93),Z7796,(R u65 Z427 65)⟩,⟨(R u57 Z1254 57),(R (R Z5336 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2200,Z5988,Z2200,Z2200⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4662 u56 56) u120 120),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1553,(R (R Z5478 u56 56) u120 120),Z1553,Z1553⟩,⟨(R (R Z2453 u79 79) u127 127),Z6162,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3614,Z6968,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u76 76),(R Z7249 u28 28),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R (R Z4890 u76 76) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,Z5638,Z1758,Z1758⟩,⟨Z2825,Z6400,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4242 u56 56) u120 120),(R Z7589 u28 28),(R u7 Z305 7)⟩,⟨Z1114,(R Z5222 u93 93),Z1114,Z1114⟩,⟨(R u7 Z1996 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3119,(R Z6564 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z461,(R Z4455 u117 117),Z461,Z461⟩,⟨Z1340,Z5383,Z1340,Z1340⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6030,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3439,Z6818,Z3439,Z3439⟩⟩,⟨⟨Z692,(R Z4716 u117 117),Z692,Z692⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5502 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2500,(R Z6208 u99 99),Z2500,Z2500⟩,⟨Z3661,Z7039,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3995 u76 76) u93 93),Z7308,(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),Z4944,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1863 100),(R (R Z5729 u56 56) u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2941 57),Z6440,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4294,(R Z7636 u99 99),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),Z5271,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2061 100),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3302 126),Z6622,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z496,Z4566,Z496,Z496⟩,⟨Z1385,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1385,Z1385⟩,⟨Z2344,Z6072,Z2344,Z2344⟩,⟨Z3503,Z6888,Z3503,Z3503⟩⟩,⟨⟨Z799,(R (R (R Z4748 u56 56) u76 76) u120 120),Z799,Z799⟩,⟨Z1641,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1641,Z1641⟩,⟨Z2570,Z6264,Z2570,Z2570⟩,⟨Z3716,(R Z7077 u16 16),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R Z7134 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R (R Z5573 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2662 u99 99),(R (R Z6322 u16 16) u99 99),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,(R Z7415 u16 16),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1021 84),(R Z5017 u117 117),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1923 u117 117),(R (R Z5780 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6498,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z386,(R Z4356 u117 117),(R Z7747 u28 28),Z386⟩,⟨Z1210,(R Z5312 u127 127),Z1210,Z1210⟩,⟨Z2131,Z5960,Z2131,Z2131⟩,⟨Z3351,Z6688,Z3351,Z3351⟩⟩,⟨⟨Z606,(R Z4618 u127 127),Z606,Z606⟩,⟨Z1461,Z5459,Z1461,Z1461⟩,⟨Z2415,Z6128,Z2415,Z2415⟩,⟨Z3575,Z6920,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7203,(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R Z4869 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1741 100),(R Z5613 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6362 u28 28),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨Z290,Z4190,(R Z7474 u16 16),Z290⟩,⟨Z1076,Z5198,Z1076,Z1076⟩,⟨(R Z1974 u118 118),(R (R Z5808 u56 56) u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3048 121),(R Z6534 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R (R Z4406 u93 93) u117 117),(R Z7831 u99 99),Z436⟩,⟨(R u121 Z1276 121),Z5346,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u44 44),Z5996,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3388,Z6762,Z3388,Z3388⟩⟩,⟨⟨Z657,(R (R Z4682 u56 56) u120 120),Z657,Z657⟩,⟨Z1559,(R Z5484 u117 117),Z1559,Z1559⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z6174 u16 16),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3619,(R Z6975 u99 99),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3919 u93 93),(R Z7255 u28 28),(R u1 Z43 1)⟩,⟨Z943,(R (R Z4894 u76 76) u117 117),Z943,Z943⟩,⟨(R Z1788 u36 36),(R Z5643 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2840,Z6408,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z311 7),Z4254,(R Z7594 u28 28),(R u7 Z311 7)⟩,⟨(R Z1126 u118 118),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2013 71),(R Z5831 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3199 126),(R Z6576 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z476,Z4462,Z476,Z476⟩,⟨(R Z1363 u28 28),Z5390,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6040,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3446,(R (R Z6841 u28 28) u99 99),Z3446,Z3446⟩⟩,⟨⟨Z700,(R (R Z4721 u56 56) u120 120),Z700,Z700⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5506 u56 56) u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6226,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3668,Z7044,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4012 u76 76),(R Z7322 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1005 84),Z4950,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1876,(R (R Z5740 u56 56) u120 120),Z1876,Z1876⟩,⟨(R u121 Z2950 121),Z6448,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4306,(R Z7649 u28 28),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R (R Z5282 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3317,(R Z6634 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z503,(R (R Z4579 u56 56) u120 120),Z503,Z503⟩,⟨Z1390,(R Z5422 u93 93),Z1390,Z1390⟩,⟨(R u126 Z2377 126),Z6084,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3519,Z6892,Z3519,Z3519⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4775 u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1646,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1646,Z1646⟩,⟨(R Z2607 u118 118),Z6284,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3735,(R Z7085 u28 28),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R Z7155 u99 99),(R u1 Z14 1)⟩,⟨Z864,(R (R (R Z4835 u56 56) u76 76) u120 120),Z864,Z864⟩,⟨(R Z1706 u99 99),(R (R (R Z5578 u56 56) u93 93) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2666,(R Z6332 u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4082,(R Z7421 u16 16),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,Z5023,Z1027,Z1027⟩,⟨Z1928,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1928,Z1928⟩,⟨(R u57 Z3019 57),(R Z6506 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4364,(R Z7756 u28 28),(R u1 Z395 1)⟩,⟨Z1222,Z5318,Z1222,Z1222⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5970 u16 16),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3357,Z6710,Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R Z4638 u56 56) u120 120),Z618,Z618⟩,⟨(R (R Z1472 u30 30) u61 61),Z5464,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2425,Z6136,Z2425,Z2425⟩,⟨Z3593,(R Z6933 u16 16),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7220 u99 99),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z4876 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1749 100),(R Z5621 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2735,(R Z6374 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z294,(R Z4197 u93 93),Z7520,Z294⟩,⟨Z1082,(R Z5208 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R (R Z5813 u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u127 127),(R (R Z6544 u28 28) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z444,(R (R (R Z4411 u56 56) u93 93) u120 120),Z444,Z444⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5369 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2219 108),Z6006,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3424,(R Z6785 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4698 u56 56) u120 120),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1566,(R Z5490 u117 117),Z1566,Z1566⟩,⟨(R u108 Z2487 108),Z6188,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3635,Z6983,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3976 u76 76),Z7284,(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5649 u117 117) u127 127),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R Z2850 u56 56),Z6416,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4272,(R Z7613 u99 99),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5243 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u99 99),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 Z3205 126),Z6594,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z486,(R (R Z4542 u56 56) u120 120),Z486,Z486⟩,⟨Z1369,(R (R Z5400 u56 56) u120 120),Z1369,Z1369⟩,⟨Z2310,Z6052,Z2310,Z2310⟩,⟨Z3454,(R Z6847 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z704,(R (R (R Z4727 u56 56) u120 120) u127 127),Z704,Z704⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5513 u93 93),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z6240,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3691,Z7057,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4020 u76 76),Z7334,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),(R (R Z4963 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1893,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R Z6456 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4314 u93 93),Z7687,(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5290,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3321,(R Z6646 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z519,Z4590,Z519,Z519⟩,⟨Z1421,(R (R Z5427 u93 93) u117 117),Z1421,Z1421⟩,⟨(R u126 Z2386 126),Z6100,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z6896,Z3545,Z3545⟩⟩,⟨⟨Z811,(R Z4784 u76 76),Z811,Z811⟩,⟨Z1652,(R (R (R Z5556 u56 56) u93 93) u120 120),Z1652,Z1652⟩,⟨(R Z2612 u118 118),(R Z6296 u16 16),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3752,(R Z7100 u99 99),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7189 u16 16),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4856 u56 56) u76 76) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1730,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1730,Z1730⟩,⟨Z2694,(R Z6346 u16 16),Z2694,Z2694⟩⟩,⟨⟨Z267,Z4102,(R (R (R Z7446 u16 16) u28 28) u99 99),Z267⟩,⟨Z1046,Z5036,Z1046,Z1046⟩,⟨(R u54 Z1940 54),Z5794,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u57 Z3029 57),Z6514,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4384 u93 93),(R Z7766 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5323 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2175 108),Z5978,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3375,(R Z6733 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z625,Z4644,Z625,Z625⟩,⟨(R u126 Z1542 126),(R Z5472 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u79 79),Z6148,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3609,Z6957,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7227,Z35⟩,⟨Z910,(R Z4883 u76 76),Z910,Z910⟩,⟨(R u100 Z1753 100),(R Z5631 u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6384,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z298,Z4218,Z7567,Z298⟩,⟨Z1103,Z5217,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5817,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6552 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z455,(R (R Z4418 u93 93) u127 127),Z455,Z455⟩,⟨Z1328,(R Z5378 u117 117),Z1328,Z1328⟩,⟨(R Z2241 u99 99),Z6020,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3430,(R Z6791 u16 16),Z3430,Z3430⟩⟩,⟨⟨Z686,(R Z4707 u127 127),Z686,Z686⟩,⟨Z1574,(R Z5498 u127 127),Z1574,Z1574⟩,⟨Z2495,(R Z6196 u28 28),Z2495,Z2495⟩,⟨Z3645,(R Z6998 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3988 u76 76),(R Z7293 u16 16),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z4927,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5714 u56 56) u120 120),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6426,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4278,Z7630,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z5262,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2054 u56 56),(R Z5843 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3231,(R Z6602 u99 99),Z3231,Z3231⟩⟩,⟨⟨(R Z490 u76 76),(R Z4550 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1375,(R (R Z5409 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2323,(R Z6062 u28 28),Z2323,Z2323⟩,⟨Z3491,Z6884,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z722 7),(R Z4736 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5519 u93 93),Z1637,Z1637⟩,⟨(R Z2556 u117 117),Z6252,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3708,(R (R Z7072 u16 16) u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7398 u16 16),(R Z163 u36 36)⟩,⟨(R u84 Z1013 84),(R Z4971 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1898,Z5753,Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6472,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R Z7695 u28 28),(R u71 Z363 71)⟩,⟨Z1177,Z5301,Z1177,Z1177⟩,⟨(R u121 Z2112 121),(R Z5868 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3326,Z6656,Z3326,Z3326⟩⟩,⟨⟨(R Z543 u76 76),Z4598,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1427,Z5433,Z1427,Z1427⟩,⟨(R u126 Z2393 126),(R Z6110 u16 16),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3551,Z6903,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1656,(R Z5560 u93 93),Z1656,Z1656⟩,⟨Z2623,(R Z6306 u16 16),Z2623,Z2623⟩,⟨Z3756,Z7109,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R (R Z7130 u28 28) u99 99),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4810 u56 56) u76 76) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1666 1),(R (R Z5565 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,(R Z6316 u16 16),Z2657,Z2657⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z4056,(R Z7409 u16 16),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1018 84),(R (R Z5009 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1920 u117 117),(R Z5775 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2963 121),Z6492,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4353 u117 117),(R Z7739 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5309 u117 117) u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),Z5954,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3337,Z6680,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z4611 u56 56) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u84 Z1438 84),Z5441,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2406,Z6122,Z2406,Z2406⟩,⟨Z3570,Z6915,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3858,(R Z7199 u16 16),(R u65 Z23 65)⟩,⟨Z895,(R (R (R Z4865 u56 56) u76 76) u120 120),Z895,Z895⟩,⟨(R Z1738 u36 36),(R (R Z5605 u56 56) u120 120),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u100 Z2706 100),Z6356,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨Z272,Z4114,(R Z7463 u16 16),Z272⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5054 u56 56) u120 120),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1968,Z5802,Z1968,Z1968⟩,⟨(R u57 Z3034 57),Z6528,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4394 u93 93),(R Z7824 u99 99),(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,(R Z5990 u28 28),Z2202,Z2202⟩,⟨Z3384,(R Z6754 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4663 u56 56) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1554,Z5479,Z1554,Z1554⟩,⟨Z2454,Z6164,Z2454,Z2454⟩,⟨Z3615,Z6971,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3899,(R (R Z7250 u28 28) u99 99),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1763,(R Z5639 u117 117),Z1763,Z1763⟩,⟨Z2836,Z6402,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4244 u56 56) u120 120),(R (R Z7590 u28 28) u99 99),(R u7 Z306 7)⟩,⟨Z1119,(R Z5224 u93 93),Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R Z5827 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z462,(R Z4456 u117 117),Z462,Z462⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨(R u108 Z2274 108),Z6032,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3441,(R Z6819 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z693,(R (R Z4718 u117 117) u127 127),Z693,Z693⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2504,Z6212,Z2504,Z2504⟩,⟨Z3663,Z7040,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3996 u76 76) u93 93),Z7309,Z87⟩,⟨(R u84 Z1002 84),Z4946,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5731 u127 127),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u57 Z2947 57),Z6442,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4300 u117 117),Z7637,(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z5273 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 Z2067 100),(R Z5852 u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3303 126),Z6624,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z497,Z4570,Z497,Z497⟩,⟨Z1387,(R Z5417 u127 127),Z1387,Z1387⟩,⟨Z2345,(R Z6074 u99 99),Z2345,Z2345⟩,⟨Z3505,Z6889,Z3505,Z3505⟩⟩,⟨⟨Z800,(R Z4749 u76 76),Z800,Z800⟩,⟨Z1642,(R (R Z5541 u93 93) u127 127),Z1642,Z1642⟩,⟨(R u54 Z2572 54),(R Z6268 u99 99),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3719,(R Z7079 u16 16),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R Z7135 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R (R Z4824 u76 76) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u99 99),(R (R Z6324 u16 16) u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R (R Z7416 u16 16) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1022 84),(R (R Z5018 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1924,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6500,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4358 u56 56) u120 120),(R (R Z7751 u28 28) u99 99),Z387⟩,⟨(R u84 Z1213 84),(R Z5313 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨Z3352,Z6702,Z3352,Z3352⟩⟩,⟨⟨Z609,Z4623,Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5460 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2417,(R Z6130 u28 28),Z2417,Z2417⟩,⟨Z3579,Z6921,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z7204,(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R Z4870 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,(R (R Z5614 u56 56) u120 120),Z1743,Z1743⟩,⟨(R u54 Z2722 54),(R Z6364 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z291,Z4192,(R Z7491 u28 28),Z291⟩,⟨Z1077,(R Z5204 u117 117),Z1077,Z1077⟩,⟨(R Z1975 u118 118),Z5809,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3058 121),(R Z6536 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R (R Z4407 u93 93) u117 117),Z7852,Z440⟩,⟨(R u121 Z1277 121),(R Z5348 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),Z5998,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3390,(R Z6780 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4684 u56 56) u120 120),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1560,(R (R Z5485 u56 56) u120 120),Z1560,Z1560⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6176 u16 16),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3620,Z6976,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3935,Z7267,(R u1 Z44 1)⟩,⟨(R u84 Z944 84),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1789 u36 36),(R (R Z5644 u56 56) u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2842,(R Z6410 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u7 Z314 7),Z4256,(R Z7595 u28 28),(R u7 Z314 7)⟩,⟨(R Z1127 u118 118),(R Z5233 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2018 71),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),Z6580,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z483,(R Z4466 u127 127),Z483,Z483⟩,⟨(R Z1364 u28 28),(R (R Z5394 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6044 u16 16),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3447,(R Z6843 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z701,(R (R Z4722 u56 56) u120 120),Z701,Z701⟩,⟨Z1606,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6228,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R Z7046 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4014 u76 76),(R Z7325 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1006 84),(R Z4952 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1879,Z5741,Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6450,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4308,(R Z7650 u28 28),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z5286,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2083,(R Z5858 u117 117),Z2083,Z2083⟩,⟨Z3318,(R Z6636 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z514,Z4582,Z514,Z514⟩,⟨Z1391,(R Z5423 u93 93),Z1391,Z1391⟩,⟨(R u126 Z2380 126),Z6092,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3521,Z6893,Z3521,Z3521⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4780 u76 76) u117 117),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1649,(R (R Z5550 u93 93) u127 127),Z1649,Z1649⟩,⟨(R Z2608 u118 118),Z6288,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3737,Z7095,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3821,Z7176,(R u1 Z15 1)⟩,⟨Z882,(R (R Z4837 u76 76) u127 127),Z882,Z882⟩,⟨Z1712,(R (R Z5580 u93 93) u127 127),Z1712,Z1712⟩,⟨Z2668,(R Z6340 u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4084,(R (R Z7424 u16 16) u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,(R (R Z5026 u56 56) u120 120),Z1032,Z1032⟩,⟨Z1931,Z5790,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z6508 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4366 u127 127),(R Z7758 u28 28),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z5319,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5972 u16 16),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3359,Z6712,Z3359,Z3359⟩⟩,⟨⟨Z620,(R (R Z4639 u56 56) u120 120),Z620,Z620⟩,⟨(R Z1473 u61 61),Z5465,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2427,Z6138,Z2427,Z2427⟩,⟨Z3595,(R Z6934 u16 16),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,Z7222,(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1750 100),(R (R Z5622 u56 56) u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2745 u61 61),(R Z6376 u99 99),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z295,Z4212,(R Z7522 u28 28),Z295⟩,⟨Z1088,Z5209,Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R (R Z5814 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,(R Z6546 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z452,(R (R (R Z4412 u56 56) u93 93) u120 120),Z452,Z452⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5370 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2221 108),Z6008,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3425,(R (R Z6786 u16 16) u99 99),Z3425,Z3425⟩⟩,⟨⟨Z679,(R (R Z4699 u56 56) u120 120),Z679,Z679⟩,⟨Z1568,(R (R Z5491 u56 56) u120 120),Z1568,Z1568⟩,⟨Z2489,Z6190,Z2489,Z2489⟩,⟨Z3641,Z6990,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3982 u76 76),Z7285,(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1856 100),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6418,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),Z4274,(R Z7615 u99 99),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),(R (R Z5244 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,(R Z5837 u127 127),Z2030,Z2030⟩,⟨(R u126 Z3206 126),Z6596,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4544 u56 56) u120 120),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1370,(R Z5402 u127 127),Z1370,Z1370⟩,⟨(R (R Z2316 u46 46) u61 61),Z6056,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,(R Z6864 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),(R Z4730 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5515 u93 93),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3694,(R Z7058 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u76 76),Z7341,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z4965 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1894,(R Z5748 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6460,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4316 u93 93),(R Z7688 u28 28),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5291 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3322,(R Z6648 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z535,Z4591,Z535,Z535⟩,⟨(R u84 Z1422 84),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2388 126),Z6102,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z6898,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R Z4791 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1653,(R Z5557 u93 93),Z1653,Z1653⟩,⟨Z2613,(R Z6298 u16 16),Z2613,Z2613⟩,⟨Z3753,Z7104,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R Z7190 u16 16),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),(R Z4857 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1732,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1732,Z1732⟩,⟨(R u100 Z2695 100),(R Z6348 u16 16),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z268,(R Z4108 u117 117),(R (R Z7450 u16 16) u28 28),Z268⟩,⟨Z1047,(R Z5043 u117 117),Z1047,Z1047⟩,⟨Z1951,(R Z5795 u127 127),Z1951,Z1951⟩,⟨(R u57 Z3030 57),Z6516,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4386 u93 93),(R Z7767 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R (R Z5324 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2177 108),Z5980,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3376,(R Z6738 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z632,(R Z4645 u127 127),Z632,Z632⟩,⟨(R u126 Z1544 126),Z5473,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6150,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3610,Z6959,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R Z7228 u28 28),(R u1 Z36 1)⟩,⟨Z915,(R (R (R Z4886 u56 56) u76 76) u120 120),Z915,Z915⟩,⟨(R u100 Z1754 100),Z5632,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6392,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4221,(R Z7568 u28 28),(R u7 Z302 7)⟩,⟨Z1105,(R Z5218 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z5819 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6558 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z456,(R (R Z4420 u93 93) u127 127),Z456,Z456⟩,⟨Z1336,(R (R Z5379 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u108 Z2269 108),Z6022,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3432,(R Z6808 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z689,(R (R (R Z4710 u56 56) u117 117) u120 120),Z689,Z689⟩,⟨Z1577,(R Z5499 u117 117),Z1577,Z1577⟩,⟨(R u108 Z2497 108),Z6200,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3647,(R Z6999 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3990 u76 76),(R Z7295 u16 16),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z4929,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1860 100),Z5717,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6428,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4283,Z7631,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5264 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2055 u36 36) u56 56),(R (R Z5844 u56 56) u120 120),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6604 u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z491,Z4554,Z491,Z491⟩,⟨Z1376,(R (R (R Z5412 u56 56) u117 117) u120 120),Z1376,Z1376⟩,⟨Z2334,(R Z6064 u28 28),Z2334,Z2334⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z723 7),(R Z4743 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R Z5534 u93 93),Z1638,Z1638⟩,⟨Z2560,(R Z6254 u28 28),Z2560,Z2560⟩,⟨Z3710,(R Z7073 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4042 u76 76),(R (R Z7401 u16 16) u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1014 84),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1899,(R (R Z5758 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u121 Z2959 121),Z6476,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4340,(R Z7733 u28 28),(R u71 Z364 71)⟩,⟨Z1182,(R Z5303 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3327,Z6664,Z3327,Z3327⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4602,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u84 Z1429 84),Z5435,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2394 126),(R Z6112 u16 16),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,Z6905,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z827 1),(R Z4797 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1657,(R Z5561 u93 93),Z1657,Z1657⟩,⟨Z2625,(R Z6308 u16 16),Z2625,Z2625⟩,⟨Z3757,(R Z7118 u28 28),Z3757,Z3757⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7131 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4818 u76 76) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1672 1),(R (R Z5568 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u99 99),(R Z6318 u16 16),(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z194,Z4058,(R Z7412 u16 16),Z194⟩,⟨(R u84 Z1019 84),Z5013,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1921 u117 117),(R (R Z5776 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6494 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4354 u117 117),(R Z7740 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5310 u56 56) u120 120),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),Z5956,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3339,Z6682,Z3339,Z3339⟩⟩,⟨⟨Z599,Z4614,Z599,Z599⟩,⟨(R Z1443 u76 76),Z5455,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2407,Z6124,Z2407,Z2407⟩,⟨Z3572,(R Z6917 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3859,(R Z7200 u16 16),(R u65 Z24 65)⟩,⟨Z897,(R Z4866 u76 76),Z897,Z897⟩,⟨(R u100 Z1739 100),Z5608,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u84 Z2707 84),Z6358,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z287,Z4116,(R (R Z7469 u16 16) u99 99),Z287⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5055 u56 56) u120 120) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1971 u118 118),(R (R Z5804 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),Z6530,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4402 u93 93),(R Z7826 u99 99),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R (R Z5339 u93 93) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2204,(R Z5992 u28 28),Z2204,Z2204⟩,⟨Z3385,(R Z6757 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4667,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1556,(R Z5480 u127 127),Z1556,Z1556⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6168,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3616,(R Z6972 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3911,(R Z7252 u28 28),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),(R Z4892 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1779,(R (R Z5640 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2837,Z6404,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z308 7),Z4246,(R Z7591 u28 28),(R u7 Z308 7)⟩,⟨(R Z1124 u118 118),(R Z5227 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5828 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3195 126),(R Z6568 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z472,(R (R Z4458 u56 56) u120 120),Z472,Z472⟩,⟨Z1358,(R (R Z5387 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6034,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3443,(R Z6839 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z695,(R (R Z4719 u117 117) u127 127),Z695,Z695⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5504 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2507,Z6216,Z2507,Z2507⟩,⟨Z3665,Z7041,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u76 76),(R Z7310 u28 28),Z88⟩,⟨(R u84 Z1003 84),(R Z4948 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 (R Z1867 u99 99) 100),(R (R Z5735 u56 56) u120 120),(R u100 (R Z1867 u99 99) 100),(R u100 (R Z1867 u99 99) 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6444,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4302 u56 56) u120 120),Z7641,(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1158 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2069 100),(R (R Z5854 u56 56) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3306 126),Z6628,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z499,(R Z4576 u117 117),Z499,Z499⟩,⟨Z1388,(R Z5420 u93 93),Z1388,Z1388⟩,⟨Z2346,(R Z6076 u99 99),Z2346,Z2346⟩,⟨Z3506,Z6890,Z3506,Z3506⟩⟩,⟨⟨Z804,(R Z4768 u76 76),Z804,Z804⟩,⟨Z1643,(R Z5543 u93 93),Z1643,Z1643⟩,⟨(R u54 Z2573 54),Z6272,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3722,(R Z7080 u16 16),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z7136 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4829 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u99 99),(R Z6328 u16 16),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4066 u93 93),(R Z7418 u16 16),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,Z5019,Z1023,Z1023⟩,⟨Z1925,(R (R Z5785 u117 117) u127 127),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6502,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4359 u56 56) u120 120),(R (R Z7752 u28 28) u99 99),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z5314,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5964,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3353,Z6704,Z3353,Z3353⟩⟩,⟨⟨Z612,(R Z4636 u117 117),Z612,Z612⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5461 u56 56) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2420,(R Z6132 u28 28),Z2420,Z2420⟩,⟨Z3589,(R Z6922 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,(R Z7205 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1744,(R Z5616 u127 127),Z1744,Z1744⟩,⟨(R u54 Z2723 54),Z6368,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z292,Z4194,(R Z7502 u28 28),Z292⟩,⟨Z1079,(R (R Z5205 u56 56) u120 120),Z1079,Z1079⟩,⟨(R Z1976 u118 118),(R Z5810 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3059 121),(R Z6538 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z441,(R (R Z4408 u93 93) u117 117),Z441,Z441⟩,⟨(R Z1282 u93 93),(R (R Z5349 u56 56) u120 120),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2213 u44 44),(R Z6002 u99 99),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3413,(R (R Z6783 u16 16) u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4686,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1564,(R Z5487 u127 127),Z1564,Z1564⟩,⟨(R u108 Z2485 108),Z6180,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3632,Z6980,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3939,(R Z7273 u99 99),(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1790 u36 36),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2848 u56 56),(R Z6412 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4258 u93 93),(R Z7596 u28 28),(R u7 Z315 7)⟩,⟨(R Z1128 u118 118),(R (R Z5234 u93 93) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2019 71),(R (R Z5834 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z6584,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z484,Z4518,Z484,Z484⟩,⟨(R Z1365 u28 28),(R Z5396 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6048,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3449,(R Z6845 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z702,(R (R Z4723 u56 56) u120 120),Z702,Z702⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5508 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6232,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3689,Z7054,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),Z7329,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z4953,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1885,(R (R Z5744 u56 56) u120 120),Z1885,Z1885⟩,⟨(R u121 Z2952 121),Z6452,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4310 u127 127),(R Z7651 u28 28),(R u7 Z338 7)⟩,⟨(R u71 Z1167 71),(R Z5288 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2086 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z6642 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z515,Z4584,Z515,Z515⟩,⟨Z1392,(R Z5425 u93 93),Z1392,Z1392⟩,⟨(R u126 Z2382 126),Z6094,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3522,(R Z6894 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R Z808 u79 79),(R (R (R Z4781 u56 56) u76 76) u120 120),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1650,(R Z5551 u93 93),Z1650,Z1650⟩,⟨Z2610,Z6292,Z2610,Z2610⟩,⟨Z3738,(R Z7097 u28 28),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7183,(R u1 Z16 1)⟩,⟨Z884,(R Z4850 u76 76),Z884,Z884⟩,⟨Z1720,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1720,Z1720⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6342 u16 16),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4086,(R (R Z7444 u16 16) u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,Z5030,Z1038,Z1038⟩,⟨(R u54 Z1936 54),(R Z5792 u117 117),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u57 Z3021 57),Z6510,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4382 u93 93),(R Z7760 u28 28),(R u1 Z402 1)⟩,⟨(R Z1232 u120 120),Z5320,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u108 Z2164 108),Z5974,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3372,Z6713,Z3372,Z3372⟩⟩,⟨⟨Z621,(R (R Z4640 u56 56) u120 120),Z621,Z621⟩,⟨(R u126 Z1539 126),(R Z5469 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2429,(R Z6142 u99 99),Z2429,Z2429⟩,⟨Z3596,(R (R Z6936 u16 16) u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,Z7224,(R u65 Z33 65)⟩,⟨Z907,(R Z4881 u76 76),Z907,Z907⟩,⟨(R u100 Z1751 100),(R Z5624 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6380,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z296,Z4214,(R Z7528 u28 28),Z296⟩,⟨(R u54 Z1089 54),Z5214,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1986 7),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6548 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z453,(R Z4414 u93 93),Z453,Z453⟩,⟨(R (R Z1312 u28 28) u58 58),Z5374,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2222 108),Z6010,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3427,(R Z6788 u16 16),Z3427,Z3427⟩⟩,⟨⟨Z680,Z4702,Z680,Z680⟩,⟨Z1569,(R Z5495 u117 117),Z1569,Z1569⟩,⟨(R u108 Z2491 108),Z6192,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3642,(R Z6992 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3984 u76 76),Z7290,(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u100 Z1857 100),(R Z5652 u127 127),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6422 u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4275,Z7620,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),(R Z5246 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2052 u36 36),(R (R Z5840 u56 56) u120 120),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z3209 126),Z6598,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4546,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1372,Z5403,Z1372,Z1372⟩,⟨(R (R Z2318 u46 46) u61 61),Z6058,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,(R Z6866 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z719 7),(R Z4732 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1634,(R (R Z5517 u93 93) u117 117),Z1634,Z1634⟩,⟨(R u121 Z2547 121),Z6248,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3696,(R Z7069 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z141,(R Z4030 u76 76),(R Z7359 u28 28),Z141⟩,⟨(R u84 Z1011 84),(R Z4966 u93 93),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1895,(R (R Z5750 u56 56) u120 120),Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6464,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4326,(R Z7692 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5299 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3324,(R Z6650 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4594,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1424,(R Z5429 u93 93),Z1424,Z1424⟩,⟨(R u126 Z2390 126),Z6104,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z6899,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),(R Z4793 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1654,(R (R Z5558 u93 93) u127 127),Z1654,Z1654⟩,⟨Z2619,(R Z6300 u16 16),Z2619,Z2619⟩,⟨Z3754,Z7107,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R Z7191 u16 16),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z4860 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1734 u36 36),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u84 Z2696 84),Z6350,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z269,(R (R Z4110 u56 56) u120 120),(R (R Z7451 u16 16) u28 28),Z269⟩,⟨Z1049,(R (R Z5044 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1954,Z5796,Z1954,Z1954⟩,⟨(R u57 Z3031 57),Z6522,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4390 u93 93),(R Z7768 u28 28),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),(R Z5326 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5984,Z2187,Z2187⟩,⟨Z3378,Z6745,Z3378,Z3378⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4646 u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),Z5475,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6152,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3611,(R Z6961 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7243,(R u1 Z37 1)⟩,⟨Z917,(R (R Z4888 u76 76) u127 127),Z917,Z917⟩,⟨Z1755,Z5633,Z1755,Z1755⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6394,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4232,(R Z7578 u28 28),(R u7 Z303 7)⟩,⟨Z1108,(R (R Z5219 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1993 7),(R (R Z5820 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u108 Z3107 108),(R Z6560 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,Z4434,Z459,Z459⟩,⟨Z1337,Z5380,Z1337,Z1337⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6024,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3433,(R Z6811 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z690,(R (R (R Z4712 u56 56) u117 117) u120 120),Z690,Z690⟩,⟨Z1579,(R (R Z5500 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u108 Z2498 108),Z6202,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3649,Z7037,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3992 u76 76),(R Z7296 u16 16),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R (R Z4934 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5719,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6430,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4284,(R Z7633 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5265 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R (R Z5847 u56 56) u117 117) u120 120),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6612,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),Z4555,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1378,(R (R Z5414 u117 117) u127 127),Z1378,Z1378⟩,⟨Z2336,Z6066,Z2336,Z2336⟩,⟨Z3500,(R Z6886 u16 16),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z725 7),(R Z4745 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,(R Z5537 u93 93),Z1639,Z1639⟩,⟨(R u54 Z2561 54),(R Z6256 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3713,(R Z7074 u16 16),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4044 u76 76),(R Z7403 u16 16),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1015 84),(R (R Z4978 u93 93) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1902,(R (R Z5765 u56 56) u120 120),Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z6484,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4342,(R (R Z7734 u28 28) u99 99),(R u71 Z365 71)⟩,⟨(R Z1203 u20 20),(R (R Z5304 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z6666,Z3328,Z3328⟩⟩,⟨⟨Z548,Z4603,Z548,Z548⟩,⟨(R u84 Z1431 84),Z5437,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨Z3564,Z6906,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z840 65),(R Z4803 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1658,(R (R Z5562 u93 93) u117 117),Z1658,Z1658⟩,⟨Z2629,(R (R Z6310 u16 16) u28 28),Z2629,Z2629⟩,⟨Z3758,Z7119,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R Z7132 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z6320 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4060,(R (R Z7413 u16 16) u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1020 84),Z5015,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1922 u117 117),(R Z5778 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4355 u117 117),(R Z7746 u28 28),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3341,Z6684,Z3341,Z3341⟩⟩,⟨⟨Z602,Z4616,Z602,Z602⟩,⟨Z1458,Z5456,Z1458,Z1458⟩,⟨Z2413,Z6126,Z2413,Z2413⟩,⟨Z3574,Z6918,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3860,(R Z7201 u16 16),(R u65 Z25 65)⟩,⟨Z899,(R Z4868 u76 76),Z899,Z899⟩,⟨(R u100 Z1740 100),Z5611,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6360,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z288,(R Z4118 u127 127),(R (R Z7471 u16 16) u99 99),Z288⟩,⟨(R (R Z1075 u93 93) u117 117),Z5197,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1973 u118 118),(R Z5806 u127 127),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z3047 121),Z6532,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4405 u93 93) u117 117),(R Z7830 u99 99),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),Z5343,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨Z3386,Z6761,Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z4670 u127 127),Z652,Z652⟩,⟨Z1557,Z5483,Z1557,Z1557⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6172,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3618,Z6973,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R Z7254 u28 28),(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R (R Z4893 u76 76) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1787 u36 36),(R Z5642 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2839,Z6406,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z309 7),Z4248,(R Z7592 u28 28),(R u7 Z309 7)⟩,⟨(R Z1125 u118 118),(R (R Z5231 u93 93) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2012 71),(R (R Z5829 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3198 126),Z6572,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z473,(R (R Z4459 u56 56) u120 120),Z473,Z473⟩,⟨(R Z1362 u28 28),(R Z5389 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6036,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3445,(R Z6840 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z699,(R (R Z4720 u117 117) u127 127),Z699,Z699⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5505 u117 117) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2509 57),Z6224,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3666,(R Z7043 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4010 u76 76),Z7320,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R (R Z4949 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,(R Z5739 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6446,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R (R Z4303 u56 56) u120 120),(R Z7643 u28 28),Z334⟩,⟨(R u71 Z1161 71),(R Z5281 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2074 100),Z5855,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6632 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z500,(R (R Z4578 u56 56) u120 120),Z500,Z500⟩,⟨Z1389,(R Z5421 u93 93),Z1389,Z1389⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3517,(R Z6891 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R Z4774 u76 76),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1644,(R (R Z5547 u93 93) u117 117),Z1644,Z1644⟩,⟨Z2576,Z6276,Z2576,Z2576⟩,⟨Z3733,Z7083,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R Z7138 u99 99),(R u1 Z13 1)⟩,⟨Z859,(R (R Z4834 u76 76) u117 117),Z859,Z859⟩,⟨(R u65 Z1704 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2665 u99 99),(R Z6330 u16 16),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4068 u93 93),(R Z7420 u16 16),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1025,Z5021,Z1025,Z1025⟩,⟨(R u54 Z1927 54),(R (R Z5786 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z3018,Z6504,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4362,(R (R Z7753 u28 28) u99 99),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),Z5317,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5968,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3355,Z6708,Z3355,Z3355⟩⟩,⟨⟨Z615,(R (R Z4637 u56 56) u120 120),Z615,Z615⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5463 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2423,Z6134,Z2423,Z2423⟩,⟨Z3591,Z6926,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R Z7217 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),(R (R Z4875 u76 76) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1746,Z5619,Z1746,Z1746⟩,⟨(R u54 Z2729 54),Z6370,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z293,Z4196,Z7510,Z293⟩,⟨(R u54 Z1080 54),(R Z5207 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1977,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1977,Z1977⟩,⟨(R u121 Z3060 121),(R (R Z6542 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z443,(R (R (R Z4410 u56 56) u93 93) u120 120),Z443,Z443⟩,⟨Z1288,(R Z5351 u127 127),Z1288,Z1288⟩,⟨(R Z2214 u44 44),(R Z6004 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3422,(R Z6784 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4690 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1565,Z5488,Z1565,Z1565⟩,⟨(R u108 Z2486 108),Z6184,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3633,(R Z6982 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3974 u76 76),(R Z7275 u99 99),(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R (R Z4899 u76 76) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R Z5648 u117 117),Z1791,Z1791⟩,⟨(R Z2849 u56 56),Z6414,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4260 u93 93),(R Z7612 u99 99),(R u7 Z316 7)⟩,⟨Z1129,Z5241,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R Z5835 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3203 126),Z6592,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z485,(R Z4540 u117 117),Z485,Z485⟩,⟨(R Z1366 u28 28),Z5397,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨Z3452,(R Z6846 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z703,(R (R (R Z4726 u56 56) u120 120) u127 127),Z703,Z703⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6236 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3690,Z7056,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4019 u76 76),Z7332,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z4956,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1888,(R Z5746 u127 127),Z1888,Z1888⟩,⟨(R u121 Z2953 121),(R Z6454 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4311 u127 127),Z7658,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z5289 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R (R Z5860 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3320,(R Z6644 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z517,(R Z4586 u127 127),Z517,Z517⟩,⟨Z1393,(R Z5426 u93 93),Z1393,Z1393⟩,⟨(R u126 Z2384 126),Z6096,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3524,Z6895,Z3524,Z3524⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4783 u76 76) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1651,(R Z5552 u93 93),Z1651,Z1651⟩,⟨(R Z2611 u118 118),(R Z6294 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3741,Z7098,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R Z7188 u16 16),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R Z4853 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1729,(R (R Z5582 u93 93) u117 117),Z1729,Z1729⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z6344 u16 16),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z247,Z4088,(R (R Z7445 u16 16) u28 28),Z247⟩,⟨Z1044,(R (R Z5033 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1937,(R (R Z5793 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u57 Z3022 57),Z6512,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4383 u93 93),(R Z7761 u28 28),(R u65 Z415 65)⟩,⟨Z1235,Z5321,Z1235,Z1235⟩,⟨(R u108 Z2166 108),Z5976,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3373,Z6719,Z3373,Z3373⟩⟩,⟨⟨Z623,Z4642,Z623,Z623⟩,⟨(R u126 Z1541 126),(R (R Z5470 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2432,(R Z6144 u99 99),Z2432,Z2432⟩,⟨Z3608,(R Z6941 u16 16),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7225,(R u65 Z34 65)⟩,⟨Z908,(R (R Z4882 u76 76) u127 127),Z908,Z908⟩,⟨(R u100 Z1752 100),(R (R Z5629 u56 56) u120 120),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6382,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z297,Z4216,(R Z7530 u28 28),Z297⟩,⟨(R u54 Z1095 54),Z5216,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u7 Z1987 7),(R Z5816 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6550 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z454,(R Z4416 u93 93),Z454,Z454⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5376,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2225 108),Z6012,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3428,(R Z6790 u16 16),Z3428,Z3428⟩⟩,⟨⟨Z683,(R Z4706 u127 127),Z683,Z683⟩,⟨Z1571,(R (R Z5496 u56 56) u120 120),Z1571,Z1571⟩,⟨(R u108 Z2493 108),(R Z6194 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3644,(R Z6996 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3986 u76 76),Z7292,(R u65 Z66 65)⟩,⟨Z969,Z4921,Z969,Z969⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5711,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z6424 u99 99),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4276,Z7624,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z5260,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5842 u127 127),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6600,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4548,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1373,(R (R Z5405 u56 56) u120 120),Z1373,Z1373⟩,⟨(R (R Z2320 u46 46) u61 61),Z6060,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z6882,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z720 7),(R Z4734 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1635,Z1635⟩,⟨(R u121 Z2548 121),Z6250,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3707,(R Z7070 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4036 u76 76) u117 117),(R Z7360 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1012 84),(R Z4970 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1897,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z6468 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4330,(R Z7694 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R (R Z5300 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3325,(R Z6652 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),Z4595,(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u84 Z1425 84),Z5432,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2391 126),Z6108,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3550,Z6900,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4795 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1655,(R Z5559 u93 93),Z1655,Z1655⟩,⟨Z2620,(R Z6304 u16 16),Z2620,Z2620⟩,⟨Z3755,(R Z7108 u28 28),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R (R Z7192 u16 16) u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z4862 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1735 u36 36),(R (R Z5586 u93 93) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u84 Z2701 84),Z6352,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z270,(R (R Z4111 u56 56) u120 120),(R (R Z7452 u16 16) u28 28),Z270⟩,⟨Z1050,(R (R Z5048 u56 56) u120 120),Z1050,Z1050⟩,⟨Z1957,(R (R Z5799 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u57 Z3032 57),Z6524,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4391 u93 93),Z7785,(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z5327 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2189,Z5986,Z2189,Z2189⟩,⟨Z3380,(R Z6749 u16 16),Z3380,Z3380⟩⟩,⟨⟨(R Z647 u79 79),(R Z4648 u127 127),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u126 Z1546 126),Z5476,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6160,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3613,(R Z6964 u99 99),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7248 u28 28),(R u1 Z38 1)⟩,⟨Z935,(R Z4889 u76 76),Z935,Z935⟩,⟨Z1756,(R (R Z5635 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6396,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4240 u117 117),(R Z7588 u28 28),(R u7 Z304 7)⟩,⟨Z1110,(R Z5221 u127 127),Z1110,Z1110⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u108 Z3117 108),(R Z6562 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z460,Z4450,Z460,Z460⟩,⟨Z1339,Z5382,Z1339,Z1339⟩,⟨(R u108 Z2271 108),Z6028,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3437,Z6815,Z3437,Z3437⟩⟩,⟨⟨Z691,(R Z4714 u117 117),Z691,Z691⟩,⟨Z1584,Z5501,Z1584,Z1584⟩,⟨(R u108 Z2499 108),(R Z6206 u99 99),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3651,(R Z7038 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3994 u76 76) u93 93),(R Z7302 u16 16),(R u65 Z70 65)⟩,⟨(R u84 Z1000 84),Z4937,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5722 u56 56) u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u57 Z2940 57),Z6432,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4291,Z7634,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),Z5266,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2057 100),(R (R Z5850 u56 56) u120 120),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6620,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4559,Z493,Z493⟩,⟨Z1384,(R (R Z5415 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2342,Z6068,Z2342,Z2342⟩,⟨Z3501,Z6887,Z3501,Z3501⟩⟩,⟨⟨Z798,(R (R Z4747 u76 76) u117 117),Z798,Z798⟩,⟨Z1640,(R (R Z5538 u93 93) u117 117),Z1640,Z1640⟩,⟨(R u54 Z2566 54),Z6260,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3715,(R (R Z7075 u16 16) u99 99),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4046 u76 76) u127 127),(R (R Z7404 u16 16) u99 99),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),(R (R Z4988 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1908,(R (R Z5771 u56 56) u120 120),Z1908,Z1908⟩,⟨(R u121 Z2961 121),Z6486,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4346,(R Z7736 u28 28),(R u71 Z366 71)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3331,Z6668,Z3331,Z3331⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4608 u117 117),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1433,(R Z5439 u117 117),Z1433,Z1433⟩,⟨Z2402,Z6118,Z2402,Z2402⟩,⟨Z3566,(R Z6907 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z843 65),(R Z4804 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1659,Z1659⟩,⟨Z2632,(R (R Z6312 u16 16) u28 28),Z2632,Z2632⟩,⟨Z3759,(R Z7128 u28 28),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43407 ok43407)
