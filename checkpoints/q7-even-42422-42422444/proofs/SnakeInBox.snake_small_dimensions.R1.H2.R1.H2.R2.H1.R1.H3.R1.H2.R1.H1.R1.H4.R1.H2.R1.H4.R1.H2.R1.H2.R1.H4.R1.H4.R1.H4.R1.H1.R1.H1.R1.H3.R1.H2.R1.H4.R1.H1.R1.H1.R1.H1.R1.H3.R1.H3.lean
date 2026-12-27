import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s23801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965106786356) (lf 90117) (lf 90117)) (node (lf 15369281669) (lf 918828889097732140) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 999900281473581064) (lf 1663051) (lf 1663051)) (lf 2023639)) (node (node (lf 106507) (lf 126452897759334) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8486529194683838267446) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 101164465848332) (lf 1744981) (lf 1744981)) (lf 3375389)) (node (node (lf 10134659219) (lf 12885491776) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 981896876067078220) (lf 1499191) (lf 1499191)) (node (lf 53332690034775) (lf 999900282413105174) (lf 53332690034775) (lf 53332690034775)) (lf 3539285)) (node (node (lf 103914386137229) (lf 954848888547131420) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421857) (lf 7231790284410349322248) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071983720075411622) (lf 891813892429758502) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 12886040640))) (node (node (node (lf 1138823) (lf 100064887128118) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832738507) (lf 5534689831825006821388) (lf 14832738507) (lf 14832738507)) (lf 16577847519)) (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 1008926169741606970) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672326) (lf 6051225691885624573972) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326247)) (node (node (lf 10182981046450943836164) (lf 117661435084876) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 1008926170412744794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 6272631660065350516762) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 6375596055) (lf 918820093004709916) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 7453160220494521352200) (lf 13356277955) (lf 13356277955)) (node (lf 13355938164155175485482) (lf 101166479114282) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 15033524320))) (node (node (node (lf 1409392645) (lf 981890277923356683) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 8486367063997741006900) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 6272568601973985820684) (lf 1958095) (lf 1958095)) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 136350985551916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450157) (lf 8043735284817523802176) (lf 1450157) (lf 1450157)) (node (lf 15034138836) (lf 7305649324896429572116) (lf 15034138836) (lf 15034138836)) (lf 3522871)) (node (node (lf 10256777031044682629126) (lf 125358956118106) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 1103489670912180246) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 738678306798600224) (lf 15504023779) (lf 15504023779)) (lf 3506547)) (node (node (lf 105563922071696) (lf 7896017206044386557996) (lf 105563922071696) (lf 105563922071696)) (node (lf 125907840311491) (lf 720650714149552136) (lf 125907840311491) (lf 125907840311491)) (node (lf 1949872) (lf 999907981276201030) (lf 1949872) (lf 1949872)) (lf 85770967253020))) (node (node (node (lf 1105927) (lf 1035945571099918422) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 9150611980239078457396) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 720652913172807692) (lf 5839167571) (lf 5839167571)) (lf 3260687)) (node (node (lf 3288473609) (lf 116560447045686) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1117004865827602504) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867162) (lf 909808495569223700) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162439)) (node (node (lf 981870491076804746) (lf 8412490002516081475612) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356244511) (lf 6124949611188743929864) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029942616135) (lf 7453376406470775062560) (lf 61029942616135) (lf 61029942616135)) (lf 136348770959367)) (node (node (lf 15235080355) (lf 8043645201829859950636) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 8781397851398063046664) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108019663920054450) (lf 999910174930747466) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94561892663307)))) (node (node (node (node (lf 155659) (lf 981883683873701940) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 8412679162496524402732) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 7453340364479616499720) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16577650871)) (node (node (lf 1155211) (lf 136347495776267) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 981890277923356730) (lf 7449485359) (lf 7449485359)) (node (lf 186922681532436) (lf 7453376395475658784780) (lf 186922681532436) (lf 186922681532436)) (lf 3522845)) (node (node (lf 10403111059) (lf 125357211287616) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 8486529206778466173004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12913153249393756454942) (lf 882787997316579350) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359067)) (node (node (lf 8117414157133615939732) (lf 7527136358968959959068) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171361) (lf 666607518621007880) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 7305793449980110340134) (lf 66527500755045) (lf 66527500755045)) (lf 13691347020))) (node (node (node (lf 1204363) (lf 9328721978) (lf 1204363) (lf 1204363)) (node (lf 12416589991) (lf 8264961099116549947444) (lf 12416589991) (lf 12416589991)) (node (lf 14832738445) (lf 6124985642184786214924) (lf 14832738445) (lf 14832738445)) (lf 16510730430)) (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 1035953265466703930) (lf 16040583343) (lf 16040583343)) (node (lf 16577716439) (lf 7231817312605183361044) (lf 16577716439) (lf 16577716439)) (lf 3309867)) (node (node (lf 117110136283283) (lf 136353133035596) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 1035947768177016922) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 193520556818464) (lf 6494019610548032061466) (lf 193520556818464) (lf 193520556818464)) (lf 3391845)) (node (node (lf 53328528777233) (lf 954848890023739420) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 5903651732698609958920) (lf 13624729795) (lf 13624729795)) (node (lf 827469) (lf 8781541985277836836906) (lf 827469) (lf 827469)) (lf 15435874315))) (node (node (node (lf 4630683653) (lf 126452897726536) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 1035926877187407924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 6272586616372495335436) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 1695889) (lf 12080185396) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 9150539929242110165056) (lf 12953460881) (lf 12953460881)) (node (lf 16644833492) (lf 6494019607249497178132) (lf 16644833492) (lf 16644833492)) (lf 3506491)) (node (node (lf 117657878806662) (lf 125359358771296) (lf 117657878806662) (lf 117657878806662)) (node (lf 1414164371814563866) (lf 1103490771497566246) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1035953273856082082) (lf 792721502327144480) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3408249)) (node (node (lf 123158188531856) (lf 819749695013699628) (lf 123158188531856) (lf 123158188531856)) (node (lf 125907840311429) (lf 828752500516749320) (lf 125907840311429) (lf 125907840311429)) (node (lf 679987) (lf 122058139566174) (lf 679987) (lf 679987)) (lf 963856087935844363))) (node (node (node (lf 581639) (lf 1035947770123173978) (lf 581639) (lf 581639)) (node (lf 97318390292645) (lf 1026920777309962294) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 7305658327697637818380) (lf 6107586627) (lf 6107586627)) (lf 3227925)) (node (node (lf 11879456909) (lf 12214681654) (lf 11879456909) (lf 11879456909)) (node (lf 169328347856932) (lf 1026938369496236104) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101305051) (lf 6272586621870053474326) (lf 15101305051) (lf 15101305051)) (lf 3293511)) (node (node (lf 18143888236557) (lf 810733699665920028) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 7010393326728413020168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 108203214782563847118798918) (lf 999887085186564128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 10470121500)) (node (node (lf 55528894275619) (lf 954857684640268332) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 7231889363602151653384) (lf 127008023044291) (lf 127008023044291)) (lf 2007221) (lf 954857688062918700)))) (node (node (node (node (lf 548883) (lf 1026919677798285323) (lf 548883) (lf 548883)) (node (lf 10847144907794593103878) (lf 9150566939844758159404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 8781532959386884407304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 25233924214)) (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 7114129466) (lf 4228243495) (lf 4228243495)) (node (lf 14832804037) (lf 999876090070286348) (lf 14832804037) (lf 14832804037)) (lf 3277089)) (node (node (lf 14161240211) (lf 13690830920) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091751) (lf 1117004865827848268) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 8781541974282720559126) (lf 123710025195727) (lf 123710025195727)) (lf 3539291)) (node (node (lf 2214846491) (lf 8412580074508629049372) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305052832) (lf 6051207670890045292552) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1621361843598311524) (lf 8781541983078813581350) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 14362402902))) (node (node (node (lf 1597587) (lf 123154631229498) (lf 1597587) (lf 1597587)) (node (lf 12416491657) (lf 963869282075623476) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 7010429357724455305228) (lf 6375989323) (lf 6375989323)) (lf 3187075)) (node (node (lf 7527046286980976582794) (lf 105564659515436) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 954868679756546112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976631495) (lf 693635713455046676) (lf 122609976631495) (lf 122609976631495)) (lf 3260721)) (node (node (lf 117110136283269) (lf 126458065109076) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526455) (lf 1117018059967381604) (lf 12953526455) (lf 12953526455)) (node (lf 15101321377) (lf 891813891624452122) (lf 15101321377) (lf 15101321377)) (lf 3391851)) (node (node (lf 10625756950164884652048) (lf 9150566931048665137180) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 7305604282303086018568) (lf 15235375299) (lf 15235375299)) (node (lf 13503516619794991923246) (lf 882802290967740464) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 16643981319))) (node (node (node (lf 11074084997) (lf 1117004865827602443) (lf 11074084997) (lf 11074084997)) (node (lf 783720904639398026) (lf 918833287144243252) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695949) (lf 7305604284502109274124) (lf 1695949) (lf 1695949)) (lf 3326217)) (node (node (lf 1695879) (lf 123157382692916) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 9150566950839874437184) (lf 1466419) (lf 1466419)) (node (lf 1558297154224275530) (lf 7010555462912068419604) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 1103503967650562116) (lf 12953559197) (lf 12953559197)) (node (lf 6778560549) (lf 909828290536620064) (lf 6778560549) (lf 6778560549)) (lf 3506553)) (node (node (lf 2886000675) (lf 8486322023603420708908) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 6494001586253917896712) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007251) (lf 8191246189211708604484) (lf 2007251) (lf 2007251)) (lf 1008892084880637963))) (node (node (node (lf 1630343) (lf 123154631311456) (lf 1630343) (lf 1630343)) (node (lf 103915460059277) (lf 8412634131997808754742) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916739) (lf 7010528436916257636364) (lf 14295916739) (lf 14295916739)) (lf 3227927)) (node (node (lf 1187977) (lf 13690830906) (lf 1187977) (lf 1187977)) (node (lf 103916265447589) (lf 123152416637000) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305045) (lf 7305631311597431685142) (lf 15101305045) (lf 15101305045)) (lf 3195211)) (node (node (lf 1279039888305635340) (lf 8412526031313100505116) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819292335) (lf 630578721601978376) (lf 12819292335) (lf 12819292335)) (node (lf 131407143526567) (lf 792723701350400036) (lf 131407143526567) (lf 131407143526567)) (lf 12080734260)) (node (node (lf 15369281699) (lf 1035922479140896812) (lf 15369281699) (lf 15369281699)) (node (lf 1035945575865442438) (lf 828759097586614280) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8121147447) (lf 1035922481624170540)))) (node (node (node (node (lf 1138821) (lf 100059450884107) (lf 1138821) (lf 1138821)) (node (lf 12282290339) (lf 8486529189186280128556) (lf 12282290339) (lf 12282290339)) (node (lf 981897982089117834) (lf 8781541966586139164680) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007261)) (node (node (lf 81000833945388945089052676) (lf 112160655638556) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 1035940071326974010) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 7010438369321756573716) (lf 1761367) (lf 1761367)) (lf 3211559)) (node (node (lf 46732801122323) (lf 15301640264) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642841255) (lf 8486484176279750525014) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070935) (lf 828750302701420570) (lf 14967070935) (lf 14967070935)) (lf 3277151)) (node (node (lf 2080595991) (lf 1008892084880998428) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 828744803935240200) (lf 4765294659) (lf 4765294659)) (node (lf 7181459531) (lf 7453277332776530870314) (lf 7181459531) (lf 7181459531)) (lf 14630871130))) (node (node (node (lf 872488965) (lf 9329000506) (lf 872488965) (lf 872488965)) (node (lf 96768164659336) (lf 1116991671687921716) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 8191020978444014092300) (lf 7449862223) (lf 7449862223)) (lf 3260675)) (node (node (lf 647185) (lf 123156845821996) (lf 647185) (lf 647185)) (node (lf 1450159) (lf 8043699256020504772672) (lf 1450159) (lf 1450159)) (node (lf 16711868629) (lf 7305631310497920057364) (lf 16711868629) (lf 16711868629)) (lf 3424565)) (node (node (lf 954862087049461892) (lf 123159664394326) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136902151184565) (lf 1103490769484300296) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843361) (lf 882790196339834906) (lf 1843361) (lf 1843361)) (lf 3342703)) (node (node (lf 106113677893777) (lf 1116978477548781596) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412161093) (lf 828750301493461000) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958095) (lf 104465953521726) (lf 1958095) (lf 1958095)) (lf 810733698323546123))) (node (node (node (lf 13221601413) (lf 116557561544788) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 9150566944242804670516) (lf 1417261) (lf 1417261)) (node (lf 1679505) (lf 7231844329804901122060) (lf 1679505) (lf 1679505)) (lf 3260685)) (node (node (lf 1140957193) (lf 136351522422836) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 9150611986836148224064) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350219) (lf 882786897804951572) (lf 122610379350219) (lf 122610379350219)) (lf 3506497)) (node (node (lf 85232590957989897410068490) (lf 136354877866086) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864795044384964764) (lf 5534653800828964536328) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 134155788370084) (lf 855771897110446112) (lf 134155788370084) (lf 134155788370084)) (lf 3416479)) (node (node (lf 12013838499) (lf 1035922479140782124) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 7305658325498614562824) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023603) (lf 1071964470836527172) (lf 2023603) (lf 2023603)) (lf 1116978477548142603))) (node (node (node (lf 9740205138888510980100) (lf 1035953267949748324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 954863183674900534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 8781415867995595816972) (lf 14430134419) (lf 14430134419)) (lf 3195163)) (node (node (lf 1204243) (lf 15301640250) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424759956) (lf 8412670172889455689804) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803997) (lf 6494019608349008805910) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 103914386186381) (lf 8486322014807327686684) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028272) (lf 6124985639985762959368) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143297191) (lf 6494019617145101828134) (lf 131407143297191) (lf 131407143297191)) (lf 475147)) (node (node (lf 11611185285) (lf 8043699245025388494892) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 792708308187611144) (lf 57729259986953) (lf 57729259986953)) (lf 16712130791) (lf 819754091852234763))))) (node (node (node (node (node (lf 155653) (lf 918833285130780683) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 9150503889449974857772) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 101164197412872) (lf 58829979623499) (lf 58829979623499)) (lf 2023607)) (node (node (lf 221195) (lf 126453166194790) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 1026920777712959542) (lf 3288719403) (lf 3288719403)) (node (lf 186922681647172) (lf 855760901994168332) (lf 186922681647172) (lf 186922681647172)) (lf 3391773)) (node (node (lf 10403094675) (lf 116561118134336) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 9150566957436944203852) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034767) (lf 101165136936982) (lf 53332690034767) (lf 53332690034767)) (lf 3359063)) (node (node (lf 121506572181645) (lf 981870486714007580) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 7305577260705321746440) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 999900283486847014) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1105992))) (node (node (node (lf 1204359) (lf 1116992772475125814) (lf 1204359) (lf 1204359)) (node (lf 11879637157) (lf 7084369478396991160372) (lf 11879637157) (lf 11879637157)) (node (lf 13758980237) (lf 5682263784414951669772) (lf 13758980237) (lf 13758980237)) (lf 16577847487)) (node (node (lf 112711552868493) (lf 125354795368476) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452267) (lf 1026940568519524410) (lf 16040452267) (lf 16040452267)) (node (lf 14967038163) (lf 6272586620770541846548) (lf 14967038163) (lf 14967038163)) (lf 3162411)) (node (node (lf 10182981059645553156114) (lf 125358016593996) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 9076653869361651925158) (lf 9150593986731289870426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 23623114846) (lf 7305649328194964455450) (lf 23623114846) (lf 23623114846)) (lf 3490145)) (node (node (lf 6375858207) (lf 9150503880653881835548) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 8191029983444245594120) (lf 13624713411) (lf 13624713411)) (node (lf 876645) (lf 7305793452179133595690) (lf 876645) (lf 876645)) (lf 15301927012))) (node (node (node (lf 2483134469) (lf 1035933476740448320) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 9150449850652492824628) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 828744804203675660) (lf 13893198023) (lf 13893198023)) (lf 3547567)) (node (node (lf 1187979) (lf 100067638165556) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 8265096213702441074752) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354475983060) (lf 6272640663966070390804) (lf 136354475983060) (lf 136354475983060)) (lf 3359035)) (node (node (lf 84023517546408279781031942) (lf 126458467762266) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 32439015923739) (lf 1103490770423824406) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 7305658338692754096160) (lf 15369789635) (lf 15369789635)) (lf 3539315)) (node (node (lf 123156108116112) (lf 8412526040109193527340) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377182403) (lf 6125057697579801018376) (lf 125908377182403) (lf 125908377182403)) (node (lf 974931) (lf 108864000032838) (lf 974931) (lf 974931)) (lf 918820095219302428))) (node (node (node (lf 73735) (lf 1008926169741606923) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 1035926877456089140) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 7305649320498383061004) (lf 6107603027) (lf 6107603027)) (lf 3293455)) (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 1026937269984591944) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253801626) (lf 999880488116797460) (lf 999920078253801626) (lf 999920078253801626)) (lf 3211591)) (node (node (lf 119857170497674) (lf 774704904928591900) (lf 119857170497674) (lf 119857170497674)) (node (lf 35738356211743) (lf 6272523563778688778248) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029942616103) (lf 8191246169420499304480) (lf 61029942616103) (lf 61029942616103)) (lf 10469212167)) (node (node (lf 12013887651) (lf 8412580083304722071596) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821732469624815622) (lf 6494019600652427411464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2040053) (lf 94567328596012)))) (node (node (node (node (lf 286731) (lf 981883680853491723) (lf 286731) (lf 286731)) (node (lf 30239724199971) (lf 8412697176895033917484) (lf 30239724199971) (lf 30239724199971)) (node (lf 99740291233317385788735498) (lf 7305793433487435923464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2039929)) (node (node (lf 1269899) (lf 136348770959466) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1116998268757737530) (lf 3154468903) (lf 3154468903)) (node (lf 14295916741) (lf 8191246158425383026700) (lf 14295916741) (lf 14295916741)) (lf 3178785)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 1026932872340865100) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913153249393488019486) (lf 7453376400973216923670) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3391835)) (node (node (lf 8117414157133615939724) (lf 7822284264148849655836) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115288670369) (lf 8781316786604770230280) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 882796793409601574) (lf 57731273498697) (lf 57731273498697)) (lf 14228185172))) (node (node (node (lf 1335435) (lf 112155286781963) (lf 1335435) (lf 1335435)) (node (lf 12416508041) (lf 8412535051706494795828) (lf 12416508041) (lf 12416508041)) (node (lf 990904631520952460) (lf 6272559594774731063308) (lf 990904631520952460) (lf 990904631520952460)) (lf 16510599358)) (node (node (lf 6346382602072256233604) (lf 98967589650476) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 125351439925306) (lf 1450033) (lf 1450033)) (node (lf 14967038103) (lf 7305604288900155785236) (lf 14967038103) (lf 14967038103)) (lf 3178801)) (node (node (lf 99516339626117) (lf 119860995244116) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1117012562409242714) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 23623114784) (lf 7010528444612839030810) (lf 23623114784) (lf 23623114784)) (lf 3457383)) (node (node (lf 53330676293661) (lf 9150539909450900865052) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 6125012661583527231496) (lf 14161600707) (lf 14161600707)) (node (lf 827437) (lf 909820590197129258) (lf 827437) (lf 827437)) (lf 15436177510))) (node (node (node (lf 4630814725) (lf 954875276826345483) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 98963160629300) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 6493947545257412608012) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 1433739) (lf 112162266251316) (lf 1433739) (lf 1433739)) (node (lf 1581233) (lf 8486466149786613104704) (lf 1581233) (lf 1581233)) (node (lf 1794139) (lf 7010528441314304147476) (lf 1794139) (lf 1794139)) (lf 3522875)) (node (node (lf 963870385950048390) (lf 126458870415456) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414162721943142426) (lf 134703463465030) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1876069) (lf 855785095008075808) (lf 1876069) (lf 1876069)) (lf 3424633)) (node (node (lf 1335331) (lf 7527091331768779194412) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 7305649318299359805448) (lf 125908377182341) (lf 125908377182341)) (node (lf 1666396739890462770) (lf 130854232637544) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981870489734168604))) (node (node (node (lf 1122439) (lf 1035947770391609434) (lf 1122439) (lf 1122439)) (node (lf 103915728511147) (lf 954863182198407222) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107586579) (lf 747674510937079820) (lf 6107586579) (lf 6107586579)) (lf 3277077)) (node (node (lf 1187981) (lf 136351656640566) (lf 1187981) (lf 1187981)) (node (lf 169328347856916) (lf 117654858416200) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832853205) (lf 828747003898052630) (lf 14832853205) (lf 14832853205)) (lf 3342663)) (node (node (lf 15944730714125) (lf 7527082315773431414812) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 7231754255613330292744) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798886) (lf 7305658340891777351716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 11543085067)) (node (node (lf 55528894341157) (lf 963864884029227052) (lf 55528894341157) (lf 55528894341157)) (node (lf 963883583311200390) (lf 7305676339897124077576) (lf 963883583311200390) (lf 963883583311200390)) (lf 2023543) (lf 963864887317676076)))) (node (node (node (node (lf 548899) (lf 1026919680415924276) (lf 548899) (lf 548899)) (node (lf 10847144912192639614982) (lf 8412724198492798189612) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 927853687049044106) (lf 7453376393276635529224) (lf 927853687049044106) (lf 927853687049044106)) (lf 25233924200)) (node (node (lf 42333143932933) (lf 10469457948) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 954875276826345530) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 5682272796012252938260) (lf 14832803989) (lf 14832803989)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 14227767368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 8265123246295321624660) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321435) (lf 909809595080851478) (lf 15101321435) (lf 15101321435)) (lf 3162463)) (node (node (lf 2214846487) (lf 9150449837458353291292) (lf 2214846487) (lf 2214846487)) (node (lf 869299194036617376) (lf 6124994647185017716744) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1621353597059760200) (lf 828759099868315690) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 14362001419))) (node (node (node (lf 1597603) (lf 125351036928011) (lf 1597603) (lf 1597603)) (node (lf 12416589961) (lf 1026919677798334516) (lf 12416589961) (lf 12416589961)) (node (lf 7449731147) (lf 7231790286609372577804) (lf 7449731147) (lf 7449731147)) (lf 3195139)) (node (node (lf 7527046286980775231620) (lf 11543314476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1369129474381430800) (lf 981890277923422272) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 122609976533143) (lf 6272613642368306118676) (lf 122609976533143) (lf 122609976533143)) (lf 3309873)) (node (node (lf 810733704834072708) (lf 14227947604) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136902151184567) (lf 1103463281693196296) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321377) (lf 909828290133966874) (lf 15101321377) (lf 15101321377)) (lf 3244399)) (node (node (lf 87046201075363972919820304) (lf 8486529180390187106332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1613893) (lf 7453178234893030866952) (lf 1613893) (lf 1613893)) (node (lf 1648378493358686254) (lf 8191246178216592326704) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 16644104312))) (node (node (node (lf 13221568645) (lf 963886874261880843) (lf 13221568645) (lf 13221568645)) (node (lf 95669055742090) (lf 8412670159695316156468) (lf 95669055742090) (lf 95669055742090)) (node (lf 1843407) (lf 7453178237092054122508) (lf 1843407) (lf 1843407)) (lf 3178765)) (node (node (lf 1695919) (lf 125356405981236) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 1008911876761583680) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275482) (lf 792714905257377812) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3375425)) (node (node (lf 50031738740763) (lf 15301689444) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 1103503967784779846) (lf 12685058221) (lf 12685058221)) (node (lf 13134550210374361710628) (lf 999900283084193824) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539321)) (node (node (lf 6644097059) (lf 819749697295401004) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276495052932) (lf 828753600028393480) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007219) (lf 891820485338775620) (lf 2007219) (lf 2007219)) (lf 1026906486007955484))) (node (node (node (lf 1122313) (lf 1117015861950873696) (lf 1122313) (lf 1122313)) (node (lf 103915728511117) (lf 8486421108292781178934) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916691) (lf 7305676342096147333132) (lf 14295916691) (lf 14295916691)) (lf 3277079)) (node (node (lf 11879587985) (lf 14227767354) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 125351439925320) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101305037) (lf 720658410730946582) (lf 15101305037) (lf 15101305037)) (lf 3244363)) (node (node (lf 1279038238836817932) (lf 8486313007608072929308) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105565935550638) (lf 5534689829625983565832) (lf 105565935550638) (lf 105565935550638)) (node (lf 127008828350631) (lf 8191246171619522560036) (lf 127008828350631) (lf 127008828350631)) (lf 12214919222)) (node (node (lf 125905692565667) (lf 94565114118188) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 7010555456314998652936) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7986798679) (lf 94567328989228)))) (node (node (node (node (lf 1204357) (lf 1026920777309929483) (lf 1204357) (lf 1204357)) (node (lf 15503515811) (lf 1026915280154820652) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 8191264170624869285896) (lf 1679437) (lf 1679437)) (lf 2007229)) (node (node (lf 81000834017446539126980612) (lf 116558702215196) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 112157300195386) (lf 12819243183) (lf 12819243183)) (node (lf 52232641470535) (lf 7305586274501646270484) (lf 52232641470535) (lf 52232641470535)) (lf 3227943)) (node (node (lf 29139004465157) (lf 15435874376) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642841239) (lf 1035945569153761366) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070927) (lf 7231844337501482516506) (lf 14967070927) (lf 14967070927)) (lf 3318163)) (node (node (lf 4228112411) (lf 1026906483658915868) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7010438362724686807048) (lf 5033730115) (lf 5033730115)) (node (lf 7181459499) (lf 792726999885283370) (lf 7181459499) (lf 7181459499)) (lf 15033171975))) (node (node (node (lf 1409359877) (lf 136347495383051) (lf 1409359877) (lf 1409359877)) (node (lf 101166211170440) (lf 7896071253637961613364) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695947) (lf 666609717644263436) (lf 1695947) (lf 1695947)) (lf 3293443)) (node (node (lf 253963) (lf 125355869110316) (lf 253963) (lf 253963)) (node (lf 12953460911) (lf 8486421113790339317824) (lf 12953460911) (lf 12953460911)) (node (lf 16711950551) (lf 7453205263087864905748) (lf 16711950551) (lf 16711950551)) (lf 3506485)) (node (node (lf 7822230220957683957892) (lf 126458199326806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 1103463281961631756) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 7453376403172240179226) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 123705863938193) (lf 7084360466799689891884) (lf 123705863938193) (lf 123705863938193)) (node (lf 55531042054213) (lf 7231844327605877866504) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958063) (lf 891820490707484740) (lf 1958063) (lf 1958063)) (lf 810733704162213916))) (node (node (node (lf 11074183301) (lf 1117009263874179083) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 9150593965840568942644) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843345) (lf 7305631306099873546252) (lf 1843345) (lf 1843345)) (lf 3162383)) (node (node (lf 2214731789) (lf 12214288438) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 1035933474525855808) (lf 12282405043) (lf 12282405043)) (node (lf 121510733373595) (lf 7453376399873705295892) (lf 121510733373595) (lf 121510733373595)) (lf 3522881)) (node (node (lf 120407060603027) (lf 16643981418) (lf 120407060603027) (lf 120407060603027)) (node (lf 1564735) (lf 5682227753418909384712) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 7305793446681575456800) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3383707)) (node (node (lf 15235063971) (lf 94565114003500) (lf 15235063971) (lf 15235063971)) (node (lf 56630151028807) (lf 7453232278088559411208) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859795) (lf 909835983359918150) (lf 1859795) (lf 1859795)) (lf 1116978478823964700))) (node (node (node (lf 1188989885118226438) (lf 125353654567012) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 846773498580123788) (lf 8486466144289054965814) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14698569923) (lf 7010555458514021908492) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 1543675923) (lf 15435874362) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 954875278302806092) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832738461) (lf 7305676347593705472022) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 121506572230797) (lf 819740901202378780) (lf 121506572230797) (lf 121506572230797)) (node (lf 175926223028256) (lf 6272559592575707807752) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805189808295) (lf 828755801064947750) (lf 135805189808295) (lf 135805189808295)) (lf 1138746)) (node (node (lf 15369347237) (lf 8265060173910305767468) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 882806691161735176) (lf 57729259970569) (lf 57729259970569)) (lf 16712130775) (lf 98959939239947))))) (node (node (node (node (node (lf 286725) (lf 918833289358835764) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 8412670155297269645356) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 1071957875511640072) (lf 58829979639883) (lf 58829979639883)) (lf 16577781975)) (node (node (lf 352267) (lf 1117019160485757030) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 1035927976967716918) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647124) (lf 7305793435686459179020) (lf 186922681647124) (lf 186922681647124)) (lf 3440925)) (node (node (lf 12013707411) (lf 117660629778496) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8412724216084984234060) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 7305766419586253045782) (lf 52232909938767) (lf 52232909938767)) (lf 3424599)) (node (node (lf 6936696433977169445004) (lf 85769020981276) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 7453151213295266594824) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 101166210678822) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1138760))) (node (node (node (lf 1335431) (lf 105557411708939) (lf 1335431) (lf 1335431)) (node (lf 12416508069) (lf 7896026217641687826484) (lf 12416508069) (lf 12416508069)) (node (lf 14832738501) (lf 5903624713299868942348) (lf 14832738501) (lf 14832738501)) (lf 16040845503)) (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 119853881704506) (lf 12819226791) (lf 12819226791)) (node (lf 14430134423) (lf 6493947549655459119124) (lf 14430134423) (lf 14430134423)) (lf 3195179)) (node (node (lf 99516339626131) (lf 126457528238156) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 1026940568922259546) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818464) (lf 6272640667264605274138) (lf 193520556818464) (lf 193520556818464)) (lf 3514795)) (node (node (lf 1318945) (lf 8265096193911231774748) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 675614717875765256) (lf 14161584323) (lf 14161584323)) (node (lf 876621) (lf 8191246174918057443370) (lf 876621) (lf 876621)) (lf 15301959780))) (node (node (node (lf 4630618117) (lf 1116998268757737483) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 918833285130944564) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 7305586270103599759372) (lf 14966972619) (lf 14966972619)) (lf 3383707)) (node (node (lf 1187975) (lf 12080070708) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 8412670166292385923136) (lf 12953460909) (lf 12953460909)) (node (lf 16644751572) (lf 7305658332095684329492) (lf 16644751572) (lf 16644751572)) (lf 3391803)) (node (node (lf 118209782145171) (lf 14630600794) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629418) (lf 1103490770692259866) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 747685506053357600) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 123158188531868) (lf 8486313016404165951532) (lf 123158188531868) (lf 123158188531868)) (node (lf 125908377247941) (lf 6272631650169745866760) (lf 125908377247941) (lf 125908377247941)) (node (lf 974899) (lf 1071965575314260038) (lf 974899) (lf 974899)) (lf 954848888546885643))) (node (node (node (lf 188423) (lf 1008926172627337306) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 100060390441014) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 738667311682322444) (lf 6107619411) (lf 6107619411)) (lf 3326223)) (node (node (lf 9731940489) (lf 125356540198966) (lf 9731940489) (lf 9731940489)) (node (lf 819754100241744018) (lf 1035944469373550664) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 990912328639266970) (lf 1071938082557460500) (lf 990912328639266970) (lf 990912328639266970)) (lf 3227975)) (node (node (lf 1286173) (lf 6715425576528734748700) (lf 1286173) (lf 1286173)) (node (lf 34638576148527) (lf 6493884492663606050824) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 891800694129475616) (lf 57731273252903) (lf 57731273252903)) (lf 10470088732)) (node (node (lf 15235113123) (lf 8486367059599694495788) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 828755799051681800) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 2007269) (lf 864785695783780396)))) (node (node (node (node (lf 548875) (lf 981883684142137396) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 8486484153190006341676) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416455883) (lf 8191237149027105013768) (lf 120410416455883) (lf 120410416455883)) (lf 206716307161192)) (node (node (lf 1400971) (lf 94568469331996) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 112155286896698) (lf 4228243499) (lf 4228243499)) (node (lf 14295916693) (lf 891789699013197836) (lf 14295916693) (lf 14295916693)) (lf 3211553)) (node (node (lf 14161207443) (lf 12885770304) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 9150611993433217990732) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913148743045081579550) (lf 8191246163922941165590) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3440987)) (node (node (lf 8117414155484147122316) (lf 8043645193033766928412) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 5682272789415183171592) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755017) (lf 7453376409769309945894) (lf 66527500755017) (lf 66527500755017)) (lf 14227767307))) (node (node (node (lf 1597579) (lf 116557292929082) (lf 1597579) (lf 1597579)) (node (lf 12416589989) (lf 8486322028001467220020) (lf 12416589989) (lf 12416589989)) (node (lf 1695823) (lf 6493920523659648335884) (lf 1695823) (lf 1695823)) (lf 15973728446)) (node (node (lf 7526974222789667537028) (lf 100067101294636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 126450951569466) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577650887) (lf 7453178241490100633620) (lf 16577650887) (lf 16577650887)) (lf 3211569)) (node (node (lf 117108525670533) (lf 123159530176596) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 1026943867457142880) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321437) (lf 7305676349792728727578) (lf 15101321437) (lf 15101321437)) (lf 3309929)) (node (node (lf 53330676293649) (lf 963856089278496796) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235342531) (lf 828747002958528520) (lf 15235342531) (lf 15235342531)) (node (lf 630829) (lf 101166881767472) (lf 630829) (lf 630829)) (lf 868363))) (node (node (node (lf 9463472261) (lf 981896874993221643) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 7896125296833490157620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040845519) (lf 828747003226963980) (lf 16040845519) (lf 16040845519)) (lf 3260681)) (node (node (lf 1695883) (lf 116560312827956) (lf 1695883) (lf 1695883)) (node (lf 1450129) (lf 8412697187890150195264) (lf 1450129) (lf 1450129)) (node (lf 52232909905947) (lf 7305676346494193844244) (lf 52232909905947) (lf 52232909905947)) (lf 3244351)) (node (node (lf 117659959222406) (lf 15033253984) (lf 117659959222406) (lf 117659959222406)) (node (lf 12953559221) (lf 16443179112) (lf 12953559221) (lf 12953559221)) (node (lf 6778806309) (lf 882806692772347936) (lf 6778806309) (lf 6778806309)) (lf 3449251)) (node (node (lf 2617548835) (lf 7896026213243641315372) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276964839618) (lf 738665112659066888) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023669) (lf 7305793463174249873470) (lf 2023669) (lf 2023669)) (lf 981870486713761803))) (node (node (node (lf 1237127) (lf 1026943869671735392) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 981884780365283382) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430150867) (lf 6494019602851450667020) (lf 14430150867) (lf 14430150867)) (lf 3162391)) (node (node (lf 10805715081) (lf 12885426234) (lf 10805715081) (lf 10805715081)) (node (lf 169328347742228) (lf 1008926169741606984) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832853197) (lf 7305604289999667413014) (lf 14832853197) (lf 14832853197)) (lf 3457353)) (node (node (lf 18143888187405) (lf 7822230220953321111580) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575607) (lf 7305541231908302716936) (lf 12953575607) (lf 12953575607)) (node (lf 108203214755541699262988326) (lf 828755800930730020) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 11543863340)) (node (node (lf 10773348923200854310916) (lf 981879282807144492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035941177349128326) (lf 7453250292487068925960) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495) (lf 1008900883859898412)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98965375500340) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 8486511174787770613804) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300426) (lf 8191246156226359771144) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712130745)) (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 981896874993221690) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 5903633724897170210836) (lf 14295802005) (lf 14295802005)) (lf 3227941)) (node (node (lf 1220629) (lf 14630469704) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8486529211176512684116) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321431) (lf 999881587628425238) (lf 15101321431) (lf 15101321431)) (lf 3211615)) (node (node (lf 4228128799) (lf 963856087936204828) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 6272568599774962565128) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1621361843598295112) (lf 7010555475006696325162) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 14630838362))) (node (node (node (lf 7158066364012550996100) (lf 126453166161978) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099600830600) (lf 1035926877187293236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989319) (lf 7305577262904345001996) (lf 6375989319) (lf 6375989319)) (lf 3227907)) (node (node (lf 253969) (lf 112161729380396) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 105560230395968) (lf 11879702701) (lf 11879702701)) (node (lf 9076798001593970114710) (lf 828750302298767380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375413)) (node (node (lf 954848892909928580) (lf 136353669906516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 1103464381204840456) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 101165405372442) (lf 1843421) (lf 1843421)) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 1026906484061798428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336097181763) (lf 693629116385280008) (lf 42336097181763) (lf 42336097181763)) (node (lf 1958119) (lf 891809490222497840) (lf 1958119) (lf 1958119)) (lf 16643981323))) (node (node (node (lf 10000375941) (lf 981901276059746388) (lf 10000375941) (lf 10000375941)) (node (lf 94569476931722) (lf 9150539922645040398388) (lf 94569476931722) (lf 94569476931722)) (node (lf 1843405) (lf 6272613637970259607564) (lf 1843405) (lf 1843405)) (lf 3195149)) (node (node (lf 927837190414745734) (lf 126455917625396) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959857203) (lf 8486529200181396406336) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224209946) (lf 891813891221798932) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3408193)) (node (node (lf 85231410240267290920763402) (lf 136354743648356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058205) (lf 134703462809670) (lf 12685058205) (lf 12685058205)) (node (lf 125909316706469) (lf 101165808025632) (lf 125909316706469) (lf 125909316706469)) (lf 3187075)) (node (node (lf 11208532131) (lf 94562832302124) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839556) (lf 7010510420318724866056) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023651) (lf 8781541999571487998020) (lf 2023651) (lf 2023651)) (lf 1026906486276390940))) (node (node (node (lf 1188959098322862084) (lf 1117015860944044043) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915460010125) (lf 918834386655871030) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 7453250294686092181516) (lf 14698602707) (lf 14698602707)) (lf 3293463)) (node (node (lf 1319057) (lf 14630469690) (lf 1319057) (lf 1319057)) (node (lf 101716973625493) (lf 126450951569480) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101304989) (lf 738672809240461334) (lf 15101304989) (lf 15101304989)) (lf 3260747)) (node (node (lf 103914654638235) (lf 9150395794262824747036) (lf 103914654638235) (lf 103914654638235)) (node (lf 1581121) (lf 5682263782215928414216) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 891802893152731172) (lf 135805726941383) (lf 135805726941383)) (lf 12214951990)) (node (node (lf 125906229436579) (lf 1116987273641525292) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259987013) (lf 7231916385199915925512) (lf 57729259987013) (lf 57729259987013)) (lf 7986798647) (lf 1116987273641295883)))) (node (node (node (node (lf 1335429) (lf 1035927978913873974) (lf 1335429) (lf 1335429)) (node (lf 15503581351) (lf 9150611975841031946284) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 999873891047030792) (lf 42336231399437) (lf 42336231399437)) (lf 1810621)) (node (node (lf 81000834017453136398098442) (lf 117658213859356) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 981901273039798330) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 8191029990041315360788) (lf 65427317907527) (lf 65427317907527)) (lf 3260711)) (node (node (lf 46732801187861) (lf 868424) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 8412724223781565628506) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038159) (lf 7305631313796454940698) (lf 14967038159) (lf 14967038159)) (lf 3342687)) (node (node (lf 6375596059) (lf 1035913683047874588) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 7231799291609604079624) (lf 5033746499) (lf 5033746499)) (node (lf 7181262891) (lf 8781442906086034505770) (lf 7181262891) (lf 7181262891)) (lf 15033491552))) (node (node (node (lf 2483101701) (lf 136348770959418) (lf 2483101701) (lf 2483101701)) (node (lf 101166882275464) (lf 8043645206227906461748) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695943) (lf 8781316788803793485836) (lf 1695943) (lf 1695943)) (lf 3318163)) (node (node (lf 647199) (lf 126455380754476) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 918839884214009920) (lf 12953460909) (lf 12953460909)) (node (lf 16711950549) (lf 720657311219318804) (lf 16711950549) (lf 16711950549)) (lf 3522869)) (node (node (lf 954862087519248516) (lf 14362165334) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16711688377) (lf 1103490769752735756) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 891797395594592282) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 123708011454621) (lf 810742495758942252) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926681115943859833552900) (lf 7305631303900850290696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911055) (lf 107764488405060) (lf 16040911055) (lf 16040911055)) (lf 85765799510027))) (node (node (node (lf 13221666949) (lf 1026938371845161046) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131661) (lf 8486529193584326639668) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159128408208) (lf 7453205258689818394636) (lf 123159128408208) (lf 123159128408208)) (lf 3211535)) (node (node (lf 3288473613) (lf 105565330604086) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 1116998268758081600) (lf 12148170915) (lf 12148170915)) (node (lf 122610245001371) (lf 8191246162823429537812) (lf 122610245001371) (lf 122610245001371)) (lf 3547567)) (node (node (lf 85772310036618) (lf 774704902646890524) (lf 85772310036618) (lf 85772310036618)) (node (lf 35738356244535) (lf 5903588682303826657288) (lf 35738356244535) (lf 35738356244535)) (node (lf 134155788124324) (lf 8191237162221244547104) (lf 134155788124324) (lf 134155788124324)) (lf 1105931)) (node (node (lf 11476983971) (lf 7527136367765052981292) (lf 11476983971) (lf 11476983971)) (node (lf 56630687899719) (lf 8191102041038283653128) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 999907975907491910) (lf 1859763) (lf 1859763)) (lf 810742500255236140))) (node (node (node (lf 79174032212100) (lf 1117018059967332363) (lf 79174032212100) (lf 79174032212100)) (node (lf 846771849111306380) (lf 8265123229802647207990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569875) (lf 792710507210866700) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 1812111379) (lf 868410) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 8486466156383682871372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8265136760400524181660) (lf 792716004769005590) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424597)) (node (node (lf 103914654638229) (lf 9150404801462079504412) (lf 103914654638229) (lf 103914654638229)) (node (lf 175926222913568) (lf 828743704423596040) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846534) (lf 7305676356389798494246) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 12886007872)) (node (node (lf 12148056197) (lf 8412634126500250615852) (lf 12148056197) (lf 12148056197)) (node (lf 12101532526851584983048) (lf 891813890416492552) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 16712130743) (lf 864790088797028363))))) (node (node (node (node (node (lf 548869) (lf 963869285364187188) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 954857686116761644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 7305766411889671651336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16577781943)) (node (node (lf 614411) (lf 1117019160754192486) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 918839882200645690) (lf 4228259887) (lf 4228259887)) (node (lf 1531270608053633044) (lf 882782499758440460) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490077)) (node (node (lf 14161191059) (lf 119859653066816) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1008918473831350348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 7305793441184017317910) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490135)) (node (node (lf 8117288054694580748428) (lf 1116978477548388380) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 8191020976244990836744) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 1071957877524906022) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 13691314252))) (node (node (node (lf 1597575) (lf 105562444922938) (lf 1597575) (lf 1597575)) (node (lf 11208532105) (lf 8043600170231632674868) (lf 11208532105) (lf 11208532105)) (node (lf 13758931085) (lf 6051198665889813790732) (lf 13758931085) (lf 13758931085)) (lf 16510730462)) (node (node (lf 112711552835717) (lf 10469851164) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 123152416636986) (lf 16040452263) (lf 16040452263)) (node (lf 14967038151) (lf 828747003763834900) (lf 14967038151) (lf 14967038151)) (lf 3244331)) (node (node (lf 117108525670547) (lf 13691076684) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 9150612001129799385178) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556818464) (lf 7305658335394219212826) (lf 193520556818464) (lf 193520556818464)) (lf 3539297)) (node (node (lf 35736342749213) (lf 8486457122796149047324) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235326147) (lf 8781325793804024987656) (lf 15235326147) (lf 15235326147)) (node (lf 876589) (lf 891806191687614506) (lf 876589) (lf 876589)) (lf 15436144742))) (node (node (node (lf 2483200005) (lf 1116998270033264704) (lf 2483200005) (lf 2483200005)) (node (lf 58827831861283) (lf 1026919677798449204) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040714443) (lf 675616916899020812) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 1433745) (lf 105565196386356) (lf 1433745) (lf 1433745)) (node (lf 11879686289) (lf 954868681233039424) (lf 11879686289) (lf 11879686289)) (node (lf 16644833494) (lf 747678908983590932) (lf 16644833494) (lf 16644833494)) (lf 3440955)) (node (node (lf 100065692762246) (lf 136354072559706) (lf 100065692762246) (lf 100065692762246)) (node (lf 1414164371814629402) (lf 1103490771094913056) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 7305703374689027883040) (lf 15504007363) (lf 15504007363)) (lf 3375481)) (node (node (lf 1008911880453062800) (lf 810742498040643628) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 117111747289221) (lf 6493992579054663139336) (lf 117111747289221) (lf 117111747289221)) (node (lf 811091) (lf 111063023288394) (lf 811091) (lf 811091)) (lf 954848892238331932))) (node (node (node (lf 319495) (lf 1026940568519524363) (lf 319495) (lf 319495)) (node (lf 3020201997) (lf 963870381587251254) (lf 3020201997) (lf 3020201997)) (node (lf 5839151171) (lf 6272640659568023879692) (lf 5839151171) (lf 5839151171)) (lf 3195157)) (node (node (lf 10805715085) (lf 126456051843126) (lf 10805715085) (lf 10805715085)) (node (lf 1482805) (lf 116555346772040) (lf 1482805) (lf 1482805)) (node (lf 999919527894007962) (lf 5903651740395191353366) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260743)) (node (node (lf 18143888236565) (lf 7084360458003596869660) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 828739306377019400) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 909815092638990368) (lf 61029808136231) (lf 61029808136231)) (lf 10469212171)) (node (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 7010528434717234380808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2007253) (lf 918828891312324652)))) (node (node (node (node (lf 286739) (lf 1008905281906409524) (lf 286739) (lf 286739)) (node (lf 10846928735012479320070) (lf 981879283881033772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 882780300735184904) (lf 120410416439491) (lf 120410416439491)) (lf 206716307161192)) (node (node (lf 1663115) (lf 98966515908636) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 116553870278714) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 909804097522712588) (lf 117112149942421) (lf 117112149942421)) (lf 3244321)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 1035940071595622476) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195735) (lf 891795196571336726) (lf 123710025195735) (lf 123710025195735)) (lf 3490139)) (node (node (lf 8117414157133615890572) (lf 8265006121918684200988) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305118368) (lf 5903633718300100444168) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500738633) (lf 891803992664358950) (lf 66527500738633) (lf 66527500738633)) (lf 14228217940))) (node (node (node (lf 1335443) (lf 119852807700491) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 98960878813236) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 828743704692031500) (lf 5302214727) (lf 5302214727)) (lf 135255903944894)) (node (node (lf 7527046280383705464964) (lf 11543199788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 918839882200711232) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430036119) (lf 8191048004439824875540) (lf 14430036119) (lf 14430036119)) (lf 3244337)) (node (node (lf 117110136348821) (lf 125358553464916) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639157) (lf 1035953265735155812) (lf 12416639157) (lf 12416639157)) (node (lf 1843423) (lf 7453250302382673575962) (lf 1843423) (lf 1843423)) (lf 3342697)) (node (node (lf 10625612834976808796176) (lf 8265123215508996046876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 7010456377123196321800) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 7305793455477668479024) (lf 1957999) (lf 1957999)) (lf 1138794))) (node (node (node (lf 10000343173) (lf 112159515033676) (lf 10000343173) (lf 10000343173)) (node (lf 783720904639398026) (lf 8412634130898297126964) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101190349) (lf 7231817308207136849932) (lf 15101190349) (lf 15101190349)) (lf 3293449)) (node (node (lf 1433735) (lf 119858847760436) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 981890278997311552) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 765693307493105684) (lf 52232909840411) (lf 52232909840411)) (lf 3309887)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 1103490773510832196) (lf 12953559213) (lf 12953559213)) (node (lf 57731139018789) (lf 891813892027105312) (lf 57731139018789) (lf 57731139018789)) (lf 3473785)) (node (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 954875284410613892) (lf 6272640657369000624136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007267) (lf 7453376426261984362564) (lf 2007267) (lf 2007267)) (lf 981870490002604060))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 100062672257078) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 828755799320117260) (lf 14698586323) (lf 14698586323)) (lf 3211543)) (node (node (lf 11879456905) (lf 589882) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 1117012562409111624) (lf 99517816152213) (lf 99517816152213)) (node (lf 14832853149) (lf 828750302432985110) (lf 14832853149) (lf 14832853149)) (lf 3162443)) (node (node (lf 1279039888305635348) (lf 8043591149838238384156) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12953575599) (lf 7453115184498247565320) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 765702103586127908) (lf 131407143526599) (lf 131407143526599)) (lf 12080701492)) (node (node (lf 12148056227) (lf 1026915279751938092) (lf 12148056227) (lf 12148056227)) (node (lf 1035945575395639430) (lf 765686710423339016) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8121147479) (lf 1026915282100977708)))) (node (node (node (node (lf 1106053) (lf 1116991671687872523) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 1008900881645305900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981896882577490058) (lf 891787499989942280) (lf 981896882577490058) (lf 981896882577490058)) (lf 136905708437688)) (node (node (lf 80999653353768227677749252) (lf 10469572636) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1026932871938015290) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 6272568606372032331796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162407)) (node (node (lf 29139004465171) (lf 15033172040) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 1026937270387376212) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321423) (lf 6272613645666841002010) (lf 15101321423) (lf 15101321423)) (lf 3244383)) (node (node (lf 6375612447) (lf 981870486714122268) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 6493929528659879837704) (lf 1597507) (lf 1597507)) (node (lf 7449960491) (lf 7305703380186586021930) (lf 7449960491) (lf 7449960491)) (lf 14630469643))) (node (node (node (lf 1089541) (lf 7114014731) (lf 1089541) (lf 1089541)) (node (lf 101166882275492) (lf 98963160514612) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 7453151215494289850380) (lf 7449731143) (lf 7449731143)) (lf 3252619)) (node (node (lf 385041) (lf 116559775957036) (lf 385041) (lf 385041)) (node (lf 11879702701) (lf 7896125303430559924288) (lf 11879702701) (lf 11879702701)) (node (lf 15101255893) (lf 7231844334202947633172) (lf 15101255893) (lf 15101255893)) (lf 3391797)) (node (node (lf 954862087519248530) (lf 119861129461846) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953526453) (lf 134702523547656) (lf 12953526453) (lf 12953526453)) (node (lf 15101304993) (lf 7305793443383040573466) (lf 15101304993) (lf 15101304993)) (lf 3309935)) (node (node (lf 10625756967207516209168) (lf 9150611967044938924060) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734143692867) (lf 6272613635771236352008) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911023) (lf 891817192172601406) (lf 16040911023) (lf 16040911023)) (lf 16644137080))) (node (node (node (lf 11074117765) (lf 1026937269984591883) (lf 11074117765) (lf 11074117765)) (node (lf 95668988559498) (lf 8412697181293080428596) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101173905) (lf 828750301761896460) (lf 15101173905) (lf 15101173905)) (lf 3244301)) (node (node (lf 1187857) (lf 12080463924) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1026926275271098432) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 101165002719252) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3440961)) (node (node (lf 85232590831888008332066826) (lf 15435907174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684992669) (lf 5460866824533992112136) (lf 12684992669) (lf 12684992669)) (node (lf 134155788370116) (lf 1071957877122252832) (lf 134155788370116) (lf 134155788370116)) (lf 3219847)) (node (node (lf 11476967587) (lf 981879282807029804) (lf 11476967587) (lf 11476967587)) (node (lf 47833655337027) (lf 7231871349203642138632) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023635) (lf 999906876395864132) (lf 2023635) (lf 2023635)) (lf 85771235967004))) (node (node (node (lf 9740205138888510980100) (lf 1035953267681312868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 8486457137089800208438) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 765688909446594572) (lf 14430134467) (lf 14430134467)) (lf 3162395)) (node (node (lf 1450129) (lf 15033172026) (lf 1450129) (lf 1450129)) (node (lf 9002857885867424759972) (lf 136347495776328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804045) (lf 7305658333195195957270) (lf 14832804045) (lf 14832804045)) (lf 3342667)) (node (node (lf 103914386186389) (lf 819740898920677404) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356162593) (lf 5903624711100845686792) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 999889284209819684) (lf 135805726941351) (lf 135805726941351)) (lf 1105978)) (node (node (lf 12148121765) (lf 7822338316140471222316) (lf 12148121765) (lf 12148121765)) (node (lf 40136939708425) (lf 7305703361494888349704) (lf 40136939708425) (lf 40136939708425)) (lf 2040055) (lf 1116987274916986924)))) (node (node (node (node (lf 1597573) (lf 1035927979182309430) (lf 1597573) (lf 1597573)) (node (lf 15503646887) (lf 1035922479409578028) (lf 15503646887) (lf 15503646887)) (node (lf 13758980293) (lf 1071931485487693832) (lf 13758980293) (lf 13758980293)) (lf 16376365244)) (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452199) (lf 1026938369496236090) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 675621314945531924) (lf 52232641372183) (lf 52232641372183)) (lf 3309863)) (node (node (lf 46732801122309) (lf 16643981384) (lf 46732801122309) (lf 46732801122309)) (node (lf 135802505322647) (lf 8486511200076538052698) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008928926708973774) (lf 7453205266386399789082) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408225)) (node (node (lf 4228112407) (lf 85769021095964) (lf 4228112407) (lf 4228112407)) (node (lf 6644392003) (lf 7305586267904576503816) (lf 6644392003) (lf 6644392003)) (node (lf 61030076604459) (lf 891813892698193962) (lf 61030076604459) (lf 61030076604459)) (lf 15033171979))) (node (node (node (lf 4630585349) (lf 105562176553024) (lf 4630585349) (lf 4630585349)) (node (lf 101166882259080) (lf 8412580087702768582708) (lf 101166882259080) (lf 101166882259080)) (node (lf 1827023) (lf 5903633720499123699724) (lf 1827023) (lf 1827023)) (lf 3449251)) (node (node (lf 647215) (lf 11543593004) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 9150503900445091135552) (lf 11879686289) (lf 11879686289)) (node (lf 136354475983060) (lf 6272631656766815633428) (lf 136354475983060) (lf 136354475983060)) (lf 3359031)) (node (node (lf 10256632915856606773254) (lf 123159932829786) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1116998273120780468) (lf 1103489670777962516) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7181492323) (lf 7305649331493499338784) (lf 7181492323) (lf 7181492323)) (lf 3391859)) (node (node (lf 123708011454609) (lf 7527082324569524437036) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 7453205256490795139080) (lf 117111747289283) (lf 117111747289283)) (node (lf 1958065) (lf 909835988728627270) (lf 1958065) (lf 1958065)) (lf 85771235573788))) (node (node (node (lf 13221798021) (lf 1026938372113596502) (lf 13221798021) (lf 13221798021)) (node (lf 3288703019) (lf 1026919678201331764) (lf 3288703019) (lf 3288703019)) (node (lf 1728595) (lf 8191075021639542636556) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 2214731785) (lf 112162400469046) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 963882476215304264) (lf 12148170899) (lf 12148170899)) (node (lf 999920078253867210) (lf 891794097059708948) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195205)) (node (node (lf 119857237680266) (lf 7527046286976412385308) (lf 119857237680266) (lf 119857237680266)) (node (lf 35738356244527) (lf 6051162634893771505672) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 882793494874718240) (lf 1892455) (lf 1892455)) (lf 123154362793995)) (node (node (lf 12013854883) (lf 7896071249239915102252) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 747672311913824264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1728691) (lf 1071965570348154950) (lf 1728691) (lf 1728691)) (lf 819749699509993516))) (node (node (node (lf 1138699) (lf 1117018061242564708) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 9150566945342316298294) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8043744303020015894674) (lf 891813890684928012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293467)) (node (node (lf 1812127763) (lf 16643981370) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424645268) (lf 8265123241897275113548) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1826911) (lf 891813891356016662) (lf 1826911) (lf 1826911)) (lf 3490133)) (node (node (lf 121506840682645) (lf 918820090991296540) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691421881) (lf 7010429355525432049672) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720846502) (lf 855785095410728998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 12885426187)) (node (node (lf 15369412773) (lf 8486421102795223040044) (lf 15369412773) (lf 15369412773)) (node (lf 1477237857281671176) (lf 909828288926007304) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 2023655) (lf 864790093830291508))))))
set_option maxRecDepth 524288 in
private def p23801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51a158c0e305611a9635686a49c1f14cc70742b186ee0ac277fc06300e939d629881c28d9f14c40e243f380e20fca34fc71b0d9d1a6e148806703363bfc34d8e748cff19fc34f436b8522066c1a08e7506d61a6e34d87450d991bde36886f68cef1d5433b4e259cea090c712463b802a18ec34f4f3181f604fa797c08b1e4d3b3e767824c9bef02346fb4f2d80a6381a108c0670421198629c81c2818319840604f2b809a381a794c0f7087a0352793c0f71cf919ae39a866a9d4b01c47524f25810a3b12791c2cd1e253ac6370864682c7022c75881629e430ae406a4f1f81ee035278ec39d1e0d3a7e74f80c09e370a2c73a4f198dc61bc63ab86f09e2f023414b80d4882b023c20a4f1581e60352752c4af02911b9614b808d04a6197e16380d48cb70304752814080f3030432d865f0eaa1d1432386e500f20f7a20cc08f08313c4e037829901a901e600380789e230c147434f0f860a3b1239bc0390135198e06086630e361cdc2d94f0d81c210bc7824f0b81c210d42b28f048ccb19940604f0980c60502783c59f08153c161fc8eb980c63ae2781c65b01813c0612c82ae9cf339e4108473f8eb21cfc2e54e1580b6385277dc0631df53bfe1a083669dfb3b1c357407b80c601ea77dc03d00e93be606f82851d0d3bde0318e9a9d530ddc1594e8780c63aa438d869f041e003c0028e869d53018c32786751d513a7e74f82149deb19c433d4e8d802a030474686328d531c6c3544e93811a3a4a778c1d71de11bae36886ea8cff1c6c33f465d8cba0302747c34101823a3c0aa4ef3811603e40b04ee7811a3b9a778c08d04d20952777cec9035d09261a082489ddb119428084d29dd7021412446c58eb21b12774c06301be064c0d7813f0ce21a3a36bc74b0dad3b9e0ee829f04ad3b9646b8ee392660474453463b8e3618ea738c0c11ce201da320c4630c81394e71985248e171d6438546c39ca61b0a3a5c74d0e953b8633180c08df71d6437d4edf85aa0baa711c44101d60352351c6a31c460ab276ece6905d13b6e16a82e89db31af436e87531bd93b5e35e86dd0ea6184276ac3470d861d6c3a3860e9da7110406a4ed1886a3aaa767c0c11d1a1a92766c1d10ace085a765c7450d353b263478ec78e8a192a75ac0671d693b1603280c11d4a050a761c75b0d8518de34d86370e6616c2760ce690c1d3afe35286ad055d3af60278e0c9d6b00ec03a46558eae1952751c7570d493a7e751869a8d2f019c75a463d832205a406080990cb61d5432946318d2e1a7c318863d0c8e1ba474f4ebb8cbe030275cc0c10cb6197c31886370c8e1b9474fce9f00f13ade3a286e49d6b07441084eb3873a127c1f34eb1805e095a757c0f51d5b14e40e44eab8182196c31886ab055d3aa603a8003027d1ab63ab86ac9d4f023c21d80d49d433a8406046718e8a19c2752c6711d471d1432f4ea18cc2386c09f46b38c7a1aca74fc00707c119b63aa866c9d3b019401e80df1d3701d40608e719ce2191a33ec7350cf9389671282ac9d073a0c34b4e99833204fa74bc7550d2d19e63ab86789d2b09ec13f808d05423a4e0eb82568dc31d543704e9181823a3e33c8e8d8eae1972745c67d0e6a1bd2744c68b0361057e045815e8ce719cc39a869c9d0f04fc03a8e858cda3a0e3aa86469d031a34333c7570ccd39fe16583949cef023473b4e7d887e035273dc63d0d3d1cc63ac87309cf31a7c060863d0cc539de15082529ceb07441074e73855a03043558e718eaa196a714c1ff1c51394604581628d8316d431446438c861b020f0ce510d85077e0ef81e10bc138ee1a884fb1c751c266888cf70ac6343a369c5f70c2f178c19e86168c83121437f86110c821d42322c6d30c8a1b0c38483470b92134a737c5ed0b1a1832736c15102dd39ae37f82d50c821aec1754e459c8a1b0a734c7490d6f1d6435b4e678e921842731c5e91cc539962f983dd0941398e16d82f89cc304541754e5f8bc6185a72ec5c905d5396e0ec80349cb306ac2924e578dfa121272ac46309a5394e32286d38da60dea35fc75b0d7d1ae60d5837a8c7f1ae41bd863f0dad39463ad86b49c9f0b4c1754e4d89da187a37ec74d0df9392e2fb86289c931be4723c75b0e1139163ad87468e071d6c3814e439c7a1782720c6851c7f1d3435c42bb859e0aec06a4e3d805e00c42a44e3b837202840c54dfb8b9e37ea71cc3510c3d093e150824e9c6f0a7c1284e358a4638ce3a5874d0e41155e2f285569c6311842414e2f803600c41e74e2d83ae09bc12744b1896612c408942ef85de04140994e2b811e110c1d484189c5317a419b834d05ed389e1578e258d2e388e3aa86aa9c431124259851e9c3f0d3c30f4e1d8192070a373c6e71c371cd43394e19819a034401a41d983b2076c2f04e1780e2110c1f54e1585ea04ca709c44d01a93846083847e9c1f10fc28f4e0d81da01f6035807c8e271d5438945378a6e187a296c52d0c3d382e2f481ff0ab9381604783a31c09382621e807107420fb2703c06b01e201f2702c41f08761042701c43d07d5380627d8dff86ae187a6fec5d11bf70d446fcc4fb0c3d37de15182529beb077412747298eb21ca26f9c5d11be313cc30f4def8af237926f6c5f10c2137ae2388473006937a630885c505d1379e16b835d068937960ee829f0441378e280846509a1) (q (ReplayFast.packedGroup 6 0x402e161834f014609ea352c283055a1a947755009886e15841f0500788920fc27f9c4431fe50be616d835505f140161508372a00712dc1e7500189f602a40c74fff857a0e5217bc1f705ed3ff6278861e9ff717f472f4ff988ea138209ec10302b904de09e801b026d3fde1d984829feb178c30f4ff387520fb21eac0a904fd0f361e6801f07a93fc607580ae9fdf1bec2414fed88de125a7f5c3c5092d3fa630484b49fcf0b2c2e04fe5869a07fc17f4fe38bb615642ab805f074a0f3a7f0c34d0c3d0bee16d82fa9fbf0f142ad4fdd8d8e38fc76f4fdb8dfa1b1a7ecc1bd071d3f5e2a185569fab151401a4e578106021c7db84631cae1c327e9c12d092d3f462a2854300693f3e2e286109f9b11bc26f4fcb8bae137a7e4c5e50c3d197e15b865e9f7316ec2dc8fb89f8f16ec06a46d78dae0dea0ddc1bb01a93f1609782fc82e704740b94fc385aa0d2a7e0c1d704a13efe15e838c9f7b020c04081ab02e13eee21f8fb988b603527dbc46309ad18be300862e9f6b019c3748eb71cf63ece75d800b04213ec604384330ddd3ebe04480e701a938ee27d8e3b06a20354044818a9f5b13b42724fab87420faa7d4c05901593e9e1ce83f91f393e9607a8e7c8dcf019424f873b0dce050a7d1c03f01c20fec03b4367850e0ddc770869f06cd3e8627a818e9f3f00fc1fb8f9d87c23ac6758807698bb3e745df80d918b93e7606f80db16dd3e6e02680ac9f3304240a34f97821205727afc0971ebe06c27cac10f02b93e4e1bb819500e93e460cf8305027d3e3e2598f549f1b05740af811109bd15d62b785750bc13ab62a485e081e70e2c0798eac9f1713e430f43ab875a0eac2f04e8f810a0a347474ecf810a0a341a08ece9f133a0c1084f87860a03ec7778673027d3e161d383ce9f0710f41f64f81827213e40c54f7f8a2e3df62dc86269ef7025c2d680989ef3175472f4f7785b60bda7bac6010a2a18aa1c1c38306e53a263368e888c6f18dc34b4f738cea39ec7774f619d963d827b8c06d01a93dbe069845c9edb13dc30f4f6b8682066c0aa4f6986ae09f27b3c29b1e4d1a560e7824b0d2a07b200ac1b10d2200527b2c06d19753d8e0a4803107d53d861808eee9ebf19543464f5d874e0f4a18fc31f063617822d8c2850ac616c2709c2a91c253d6e22484b307e13d6633486569eaf3b240d84f5588920faa7a9c2d506893d4621e845c9e9f09d430f4f4d894e0faa7a5c3a1079d3d2601983d09e8f0a142b18e2704213d1624f81429e8700bc1034ef582823bd40ab4f3b9e760dca7a0c4ab029919ae090866b00293cfe18083729e7b07641034f3b8552189a79cc6010c4d3cde154873d88960352383c7070e793cc63368e989e5303fc0c886570cb219c4348813f035e0c0478ec37506e53c3632b8f0b9d8e3bfa784c19102ce00ec03a4f0781d6109c0574f0381d602aa351c08504b6073c3514ef981ea070a766ce851dfd0e9e1d383a50bc13afe30085150c4d3ace141825b039e3afc12546958d2a1a9a74fc0f508b90ca629c845c86430c842ec83289c4b019c71246a385061a8a73cc0671cf13a760338e9e8c7b036c31e404f809e01f23adc0871e191d661428f0a8c6301a4318475783263a721b5c06706d5092604282488eab0a1c754474d810e3c1a3a2c0871e391d0e21c850c8e8301a4766473b88623aca39cc1931e611cde0388f288e6b064c784472f83263be2392c0810e6d01de031807682ab020c0aa420f80ce083a04dc0810135092e042824a82af020c0ab4159810605621f1c06907c50f8603483e0812f020404b4409810e10221efc06907bd0f9e03483e687cb01a41f2421380ce084a10bc067042d08560338214828701940a1414180ca050209fc065027d101e04384068133020404c409d81020272126c0850499102e043840a8e0b1d3438246838eb21a0a31ac7450c691a563a286948cd31d1433446ef8eaa3c0a36ec7550ddd1b6e36e86da8d971b7436546bd8dba1af2344c6dd0d111c8e39287228e1f1c9438747078e4a1c1a37fc7250dfd1a1e39286868e571cec39546ed8e761bb231cc75b0c711b4636887388e5b1b44397471d8da21c7238dc71b0e591c6639a87188d231cd434846338eae18ca36fc7570dbd1a4e3ab86928b971d0c2e5473d8e82172a31cc73d0b95005631c80148c6b18d400a46338c66005203ac0df00c601d279ac34103360a341b34f3380c60644070803b02ce01d278dc2a104ad3bbe0338f1a9d3303fc0328e989c6f023471b424f811a093a177c05b05dd38b60468e2c9c0701c47014411811e1042059c089016502be04480ae8ab317942ac42fb8bd20bea17ec5e905f937be0378dee8827023c2094417811e105a110c06f0441095e046825684a302341284253811a094a6fac08d1be90956046825487db01c41f6414d80da0532056c089015902ae04480aa81630224058414b80da052a0a4c06d029115762f2855c8ab717942ad44978bce125a17cc5e905f10bfe2f482fe85ef17a417b415d811605720b0c08b02c10fbe03883ee87e301c41f843eb80e20faa70bc3a91c2d3ad60298e0c9bcb01bc6f24cbb85523b4a351c6a3049501d677780748c97192c3a286af056528de0708eb4830f3b8c51b4185830e18740c246ad8d5a05a40b38c368d5b31740b58cba85630a1c158414780da) (ReplayFast.packedGroup 6 0x187a669c5bf19a6187c142908b20d232f2845c06103263a6a2c2c6b705d916062c285d50b012cfe01380170bce17941e98b3ea11330940c98c20a10f3354842c3f919ad420e71a8612a10342041fd83f71b8542066dd83f91b7941fe00683e6a0fb06040554f5982da3d62628c15d0edf1dbc68e816b18b51dbe0b6816718a11c0e3bb84c6894317bc309861f0e921d1c17986b70e061dbc17585c9094141ee23684f71fd50e161c281c8a0f3073482650658bfe4192817c199205d41de0118e50a0eb05e40ae4ba985e60d4419f47e78fce184a5bbcb5d16ee2d5c0b48b7496bb41d45ae816b175141d60b6816716b53d6604c8f5902413e7600980051f3941ce2fe83331cbd41c677d8647041a1bba7cfc3991f3d41be0118017026a0d5409c469b80da01ac5b9806f16f2033c011802506ea0d3c1a8837f04a205745bf8b7b16ea0c1434d506d842e19cc0a1506b81a20314726845ca0d303140e4835103851dde2fb884f0676185c19a879d0efa1ddc3b9500186ae40023bbc76f05a601bc03585230e3e1c9c35b86db05d2079c11c82ab06f20d743bb4d59860a3562833c30506e63732832c07100de16d42c25063a0aa0f4a830d0550f45417e1aa8df8a0bb1dbc76d8776a0b713bc30f50598f4e1e0c1ee8790a0ab01c403787078a82160a2f9c5f30e0e3992826c2851cf118c63188210a093073481ec2930421386670c83eca06b112c1f64f898c0618a2353c6350d4e092a77ac4cf02b13b660cc80ff028538ee23b8d9d876217826ccc28b042d365e0cf81429b2b066407f81671de91b5e36b86129af305dc09e4d2b86ae062c7d08d2982063942692c4470762104a497c8d3114604744974d218eca1e2c08e876e99f322b404a889099d316d4668c5ff0c4d332e2f6860c999311b430485e09987170c2e29052996b180c1b6862a994f11d426f8ff3096932962a0855685bf0b7c09482fc99470d5c054827a9943328409d420381120234101827c9943022404682bd03ee09e264ccf8900ed21c66d08c8104ba36b209dc13b10e231ee63d87f699270d6c360c5ff0d8131ee2d3888a98df09946374c718bf6397a633c5f91cbd21c6021884f8bee397a09dc76d0b4e04ec438876d08aa213a436c5ab10d904ee3b6813b209231c40d28c6718f31c8c2954c71819a032c010808b1c7621ee2d68c98827704ec3b685ab011e02242d685a7193221ec42c84f7078a10aa09dc76d008604ec2d385ab10f504ee63386ff090205940448029003231c4173811d027612142e18611185e40d43a44c718bca16b43ee8c99069a382c636c4250c3d319e3a88ded2079312e65a8ca702d230ba620c4e919451f9e3a486b71dbd198e33187e68087010c821876c9043179c30f47f39dae0baa331c5a50fe50e2e0fd82788087010c3bd436586a20224045904c80870cf43db903b01120234045833719260d447c0838b070a208481e8ce9066e0d447c0838b070a2084065808f011201fc046802b18960d94021866304ca31041828c668cc733e41828d7880870884115804286cb02240468d9504ca31c2021c55f03360d940218c75188231b463b8b6300ca1d6c0708c730af2198c63c40438abe09940218cf917c6366c6cc806501b23e9c6cb85791b3a198e219866298970cdc2d38ca0904302241218c4b068231ec4104c4b8486312c410c8211943205476c8eda99270cdc81d80c300520064099905507160e141c481c32092324c6528ca10ee232fe2f38ffc994b00a400c8133011205441a08ca5186209746684c93870a0e2c3ba8029003204cc044808d011633a40a88cc9194a30ac1328c92994b32943b84c939926332c65f8305044a330a674cc4919d234a4695830504ca34941128d20a0ab41543b450579db23b7a82ac337005200640998c5504861eba652cc950f313286044808b184609741308ca5045a3282427c5ad109d3326044808d18da05ac6644c7b84c2096c63d4cb38e921adc76d4c4b8112022c130825b1895328e047808b0a26138a62ac08d194631540b4816b196531566518089011a30ac0b38c54a09b13d40de818a9933169c4274c9788c6121264ac08f011613ac8264c93992e324c1c28c988ee31da43b8811d0f1d324e6498c2102d2325264bcc970682324a829c48505d6414635e87009f030224014801901163e040c2504f8112023413d504d88de1392825c089011a09f2820c3532081410e1a790429a2f0d3c13d4ca3811202340458c491a2e05b46514fa7885e3e9a824c5a70fad411e30e9043811202348215045811e022c23a851909cd1f763ee85a71029410e15e827aa08307dc13e503f8be20c2430886430ea53f862f48fe0a07b169c410503b8052051a7ffc34f1ffd40e630e8394a06f18043154e859d0a04fa81ac6b704ce0bb20f1c1e303ca1782819cff106ae02b278cc42f073a0f9c78c840aa06310cc1ce856707cd40be07f865aa05b104c20c84ed1ff140ae04384310ddd40a614881a31d75409e70284e1092214d4264502588960fc2811c29b070e0dca028c05100f93d7602f8f5ca0431b5c6f6501f9d620f7a80ec44b0c4d15be25383ad0c4e15bc1f6501b80b604e280cc579044105560cc80ff02a9405e04682a101a9405607d80ff1845404e0878e50a0231b541bd465b80ca196a807c05f006940362a386070bc1))) (q (ReplayFast.packedGroup 6 0x1c403586e30a6a06046058b8300e201ac3be8b6d0c3e1fa684c8d728efb01ac038806d173e033c03080250102036c022861f05e641bc84c8ccf097a05940bb8ba904a22ec41808beb01fe0a2c0e8820f0d32195431983b50131060629a81808ee701c403786050b0507ae14281ea83031a6c24686e309421d7c0c0861e8dc701ac01180170bd2179c09c8b3283d70a2c5f14181886a065c036806b030207ac5d2418180d615941fa8b8105e6333c8378b5303020d4425e808505162dac19f80db0dc507ae24f80cf00d600940f5877317122dc4837822d213212dc5fc82510fd609745f7477380d609d46b98b8883d7127c27f806b1712303c5e6855d05e641bc84c84b70ee6201c0f5885c8ee71fac42a84b70ab61fa41dd87ee8ebf123434d807100de01ac5ec8bd707ea2f7a246c773007e0fec3af84a100e2123429085350a721df406f8197198a33545a5861f16a2333c1a98d791ae6331c698816918fd333e011801702652d4606f8b50998b037c29a852100e2008c00b8b5519be187c179813316a30594663477d80e23592246c77307f61d7c038848d16aa337c4048d64891b1dcc1fd875f0d361284038908100e2337c06880c508ba13fc011801716a21e743be905f091a124c25c861f0f220bcc28081330f2a05dc270477d8f3a2d44038806d198a13242639095091a1df425a81ab0c121d94097833e999b0c14397417d82fa187a663cf571dfd33160118017092604d427a84c88ee701c434d875f1b7601c46e9806f1b1201b468380cf10c21ecc30a8617066a419c3b948618b1a163c3d38ca50f45202684e908a8ebf128434d83f707f21cec24f81a1086a1d74038806f00c2362c84d8db10b7e16046e88dd88e7701b468446e386023a7234dc4a101a203140368027002e20243af86e3079e125434d83f9193e127c22e90030f211a6e0358027002e0f3c24a849107a21c0c06880c500de01b45b98b791712127c2b2845d200612f4430861f20aa150434d86070ab207fc19f46e399ca1b8a392c06d00d6065c0d08b8e8dc71154035875f094201b4371849f16e60fe464f46e389421d7c39d83f90e76106c21a870300de01b46638c9f084a107c21381a119c230ec043803901b21b8c8188cd28dc70364043806f198e033c03080250dc63adc32a8ebb0e4a0a2c12c8251199d1cee035841b086a01bc036806116e62de420f8b85073a2e242b2873b0dc61bc420384cb099e41dc5ba4b7d8486379a42ac07100da176c2ea84b48ebf202425088550ebe125466e475f8a6a01c4381861f0a721484062806d004e008c00b8c9b1972068422a9033079e12f43af815d00d601c45c180df00de3314067802502ca0d5c1a883550362094419f868f1ec2333242ac4a109fe202406880c508ba339420f88550e06109424584df084e187c83b90690ebd215606880c508ba3394213806d084a1c0c013801707a6187c264861520aa13048348ca720ee1d7a404c703076612840388027002e427c84383cf07a6107c5be8cd5214201ac0388dbf09fe01bc69884e3099e215411d81e703fe122440487010d7a0bb25bed087213e01ac250908516fa01ac0138017079e107c5ff841b0e06300c1ce806b00da2e640378bd3086a01842b2873b0dc61bc420384cf175a42866bc861ea10b009c00b9087079e3394842508780d601c424a908716f9427e0138017092210941e7509d818a05fc0e1509b81c20a14377865b0c8e000c77f50998046005c1a983570265425e0e88e78a0fb0a2c34b417d8046005c179817d02653b5e27983ce9ba3159c3d34dc182ba2ec26b9c0c5002e41f260acecb04212fee1b98c0690e717c47608e4e8e07009c00b85e70bca0f4a250c8730e0601c40358027002e12842978c15183a0fd45fd8c0c99cb125482f4b518046005c2f48b5096a7033c0358023002e0094179906f026612541ab825117d12d462f38138894321cc3818b5107f60fdc5a985e7096e12f427880710a5e37043d984a10f212d4e1fb80710a5e14d45a98ce496a321cc84b87030a5e2d426aeced71dbd2d46013801716a235745fdc49517f5357629c8d5c96a301c40368023002e037c5a88dd11b82343424a8193027204d417a8165167e35ca5a8c3f90a6a2d4424a8dd696a333745a88ce5a0de187a66ec027002e2fee82f83ce967f3d5c77d487798060fd45fd4873a12e1e72437c7490d6e393a3afc071195632e40c2887718691c0e84b870300e2337466f852f0eee21cc2c6906510dd1c0e84b80d1018a01bc036870307ee0fe459f8cd9198e327c671852f0ebe117420f8427084a338461d842f20ca00e406c886f0ace334e6698ce490ef05a43b247038e0621dc25d877690ef01ac5c3852f10ed1c0e0358b870a5e1c0a442c60d0c721d1a43bc0d1018a117426484c720f601ac0378b7900e22e0c5c490650aca21dc44250978a4242327b9c06f00e201ac5ec806d173e033c0118017004a0bcc099833f06ae05dc180825117622fac7b98ed8a12b008c00b861f1fc20d440994c1f8b5e01c403785610b021e9a608cc1f07ea3042830c7b30c2239bc30985eb0f4e163c83050938a82156243bc58d0b1e21da848c06b0471417e0118017027204d42f4905ea11f1bc434c4f1185223c42846d065211a1ddc3d9858d0f4d42363bb87a70f6638d4665508ba0d2) (q (ReplayFast.packedGroup 6 0x556038870304e902660c0817d00e205546a7839b1a8e02641da8273073e01c45a380d1018a1fac22e439f80e20e7a1dac071018a005c057839f873e359204cc07100da33c407d806f1a8600ec0308027002e316c04080d90a5a119c32b8099083608b469f8efb039a19243198667076a04846ad8481079d119e0388c5b01b2119a296c07102ca1dbc011815c873705f403881550302008c1cd816518a205f40c0815500e20e6c0b2806f1a8628dc32786b3050a038406280171e0202aa1cfc3fb084e356a1cdc07100da33c407d806f1a8628dc32486670caa038401d812109020e6c6ad83fb1ac90e6e0388027002e0f3c20d84270132316a1a1c0df1dfd0c0e0c980df198d09ae011907482ab033c038806f00da008c0128155032606440ca819719da3414686826b20ee13740ae8d0b0c4a0d5c688825119f6167c8328709110109ae0aa819300da01c40cb8d0d168606040be852d00da01c406f803b01a2031422e841b1a1e0fec6838eff084e192462286550fd105560c0817d01be00ec06880c500e2008c1cd845d0836055413583030686187c27d84ed084a05843b7839f07f617cc32b87e9191917ce06f846780763c2a1cfc0cf00e201b46428d071a6e1fa407d8f290cae37343388f9086870454038806d0bca18643818b43169e2cf40c780fb02da3d641dd87d286070344062845d00e2109c214861f04eb2d3c1fd8b5484d70344062845d030201c40be806f04d631a42138d8907f6363a135c06d00e201bc67b80fb16920344062845d0836037c01d816d0fd23d6432b8659090219c434887350362126425f87770a02187c83584fb0f9505560aa80d1018a0e6c22e841b030205f406f803b00e209ac1fd826d191909ae0aa80d1018a0e6c22e841b030205f406f803b00e201bc1358c6904db3c343f4426b82aa0344062839b08ba106c0c0817d01be00ec0388eff0c9219543f4826b190a107c136426b819e01bc035802504a238b4135823884db037c01d807100da018477f86470c9219b474b86550fd231146448c7301f61cd439c828b100e1a5c181902b08ce0e7c2f9415581a203141cd845d030205f406f803b00e2033c037806d00c2005c0128427084609b477f86470c9219b433b8e970cce1d5c13a80ab06aa05e412882072102155c116853b1012341c6c48d371b5e373c6d180fb0e6a0a140aa834320561a5c09084610be5202601d807100de01b403083fb1b1e343c6ed8da701f620223abc0df00e2033c030802510ba0b042df82510eae2ccc59c8fb11b9e0fec6ed4b399baa0fec6ef4b3385260a2c6d4485d80de42423abc07100de01b467b8d8d1afa35ac6c88087051e10cc3ab439b830205f406f803b09420e6a3f5c5350c3d1286785868e873714840c0817d01be01c401181b102ca31440b38165018a008c00b80ad09e6109c211826d073605840628017015a108c27984a10ba21e5629784de8943031400b8df101590e6e0388b450c3d09b60628165002e02ac0b380df007601c4037806d00c2008c138827502ba34ec6918d2d1a6e349c676839b1df603ec4038648830301c4035817d018a005c59c8bfd0f2a2ef40c0853504da036c5b6861f08aa40ca136c5350a4201ac0388b390942187a0c0c06b00e201b45cf817d03021e545de819301f6050433a86b30cde01ac0388bbd01a2031422e87eb04da01040248b6d084e302a136c41b0caa01ac038806d173e03ec0378bd900c21fa45b684271816108c1368c1317d620261cd880684db031400b80ab04b201bc038806b17b209b45fb828501c60aba3f4c16d0fd11fae20d865500d601c40368b9f177a03ec0378bd9022a033c030802502ca40043f58b6d084e108c6058c1300920e6c403825117d5201e04281d10c651fae02087e981b602623cac07100d62ce4330c0d1018a198429c90691bf21172330c0c50cc11b8e020816b02411a6e011817502b91416013801709e23b5a250c06b00e201b45cf819301f601bc5ec80cf00c214140d8868f0ce21ce47c8830109411416038806b004605940b38dc08303060428287b3097a11543c5807100d6009c00b8787079e0ee4605450580e201ac60b858d20ca1e9a0c0c18102f91286603837f06e512362ab82f38bb6125a0c0c499098e1ddc27f84c1022a0344062845d09ee1e74280879508de137c20f849682fb034406780c500e201bc036806b00c2008c00b802509421a6c246817d08ba106c0c086e30fd6302c5cf8bd9170606844048bbd100e126426084930c3e0bcc3f4909902662db40b281770102036c022809904a22ec43298beb01fe19dc14581570a0a18f2403d05f0926187c84a8f7309721e423f5c6e300de01b403584350fd62e045eb8b9d181e20240d0849f17761fbc5fa85bf183e30423f7c565050a038c7da83e7001a004c82647eb886a1b8c06880c508ba106c037806b00c2008c00b83f5171220245e08bdf0fd616fc5fc905f050a124c30f82f30fd204cc5b881770102011431e8bb48fd701c4037806b0b023744608477d8992131c3afc4f708da125a0c0c48d0d3601c4035875e82fb123434d807100d606043be86e30a6a1fac5de817d17051fae29a86e300d61fac5c0817d17751fae03583f50a722f023bec181091a01ac29c8bb88303123434d807100d606043afc87717f906063af848d0d36) (ReplayFast.packedGroup 6 0x113424ec2a301a9126e22484a71f550ffe2fc8616876b0db47c4407980f20004006901e8737180431442f181c209d216cc1a50a510ac612d82b084eb3e74318427183a23662136c5191ff109ae5238ae3023a266a134c60909660c9a105c1cd0522083a0e9c0e51f350606274817d88de1382068c3a11c05033e0ee8e36813313d46ff406183aa0882013c53d0b122212012c5672079005e0128017004e026403083f707f2074c32c861f00da10946844061802e0344062845d004e01b403580250132033c2128060819f01ac0368b350c3d01860308b9c804b009c04c806d00d600941fb806187ea2e92012c01720d201b40358027013205f406880cf018a01bc030802503022e4c5c7820b173a1174134841b083e2d645d08041085e0e743f486530dba101c2659077171a18f41458257172906061fc861b00da198439d8cf300da09a406880c508ba106c1fc803b01be09b46234017804e02640be8181002d074e0368703168106061fc852f0a7201b40c081d3032e34520e9c06d19e506061fc853900da33cc1fc83f700da0604684806d04d2311a0c0c0df007614840b68cc6802f14bc29c806d00d6009c04c817d166a2e3c5d187250fd6005c1da818116b1005e21a806d00d6031400b8269206609ac5ce841b08462e341cc8ba101fa059c26784071d16055a0c0c06d00d6009c29c852f17461c945c7852102fa036c0b68ba500d6009c036806f172602642b2843503022e440e690791cf22e5c14985bf174d0606035802700da01bc5c980990aca10d40c08061045a2e5c3f78285209a127424d80c11d3a0b640e985cb0d22190c0d983770611082e067806d00d600940428081172a09c45ac4027804e198429c85e70bc61322013c17d05e21d7404c83f907ee009c07d811501a20314037806104ea0e6c22e84990ebe13243bb8d5f1b16068421a80df0416196c6d882930b7e3762194c4f7092d09d60be82f101320fe41fb803b004e03ec290852f1abe037c194827485e3009c04c817d05e20e6c2c384c90eee0ffc27f88548b0f0454062806b0046005c236849709f213dc27581c30eca05840568b5c87ff01ac25c87730f161e9c2ab87a30776162c607439b8736131a178c027013201ac17887b309761e44297849f181a0fd460e42f1804e02640be811500e201bc30582f120b2131427884970bae176c2da858685e3009c43086130e9e1bb43a486b707fe12dc3c583b90f0e0eec3d185e509e6009c28a861f10aa0bc42ad452d88c6120a013c0990a5a009c25e84b907370e6c3bb4027830214b430a861907660264038806d004e005c1e9878b20aa416425d879d0eee13fc25a845f090617ce37d871f0a5514b61d98027002e1ecc29683d3098a13243c586330be514b630c852d0f3a418432bcc790ea118661d9817d01f604540c986190a42195c26384c90f66418424c874f02821bb470d864d0cee41ec3d1858f07fe0d0e01d83428cef1864290865981a2031422e46578c32148438183b303020264038806d004e005c30a877709fe127c3c884b910aa12d41e983cf0f16156422f84830e021af463682f183ce0604178905c8c33060404c8027002e1e7430c8615097612f483190588c331e7401380170f6614b41e986330c3118d62318fee8c6717ac2f690550f4d18663d9852d098a1e2c1d985f38c221d2437d807100da180428a84b508be120a296c099096e419482c450582ca0572233c52f0996147a138c27104a10f5e0c980e30cb50ed60418081010a033c0358023004a0ed45ad8b6304a20d5c0ae43b58106021c062806b002e09ac819842317650e7e180900484eb064c07d82750ce21a3c0d8816d190d0ca606f82691d9a09d613a8dd684d31c0c194420b8326037c07d8a37050a191c763866d1d2e1cd41ee83d91f65060604c806b0416060443b420b82fa01ac0368181173203ec0378bd3166e0264030832916ce01041da841b083e10945ff842f073a082c5dc82690cde0e7c0cc8bad0d36187a134c08100de01ac5e980cf00c2009432a8633100e07345f28bc904a20964134809b01ba2fc21cfc18100d601840be806f17a601b45cc8b3706522d9c1da841b0132107c5ff842f073a082c5dc839f01f6050424c849f18021ddc70784bf08de3eb434d906a8417010404080fb03261fa406d86570ca619c431a86ef041604fa1cfc3b5083605f40358181166e0ca45b3804100da2e6407d853917720e7c0c987e90932195c3388140876b03440628027002e11741e784b7073f01ac0368181173202643c8849f0a5e3002194c0d1018a005c213845d2066141430f418181320344062807107f2060406c80df210232046aa8427065106060be803b1dfe02641fc817d0076034406780c500e201bc0368061004a192432a90811b0a340c0c0853901f6117420d841f084e371c640839d0136201c12c82511b410e6e24f8790830305f403687030c92195401d80d1018a0e6c22e879d0836109c1cf818109fe42321cfccef0fd2310a1cdc64d0d2205f403685210a6a14bc30f818119de34040cb81b102da059c621826b19d506060be875d0c8e19b404c80fb0302354c13ac1a1093e05020c0c17d01f6191c33686490076026403780610e6a1ce40c983d7093e0f643198d8304161bba0aac1a1027d026604c818102aa1982139c22d0ab1)))) (q (q (ReplayFast.packedGroup 6 0x22c04480c31a6d39862eb85d9022539761e2855687930f2466e40e581ca02ba72bc5430786155a71bc55d0ab2150c1e74d93879633724f3cd9313cd38d6114832a9c6717742ea83248aef15dc2f04e2d86a206f47d046358e9218d44fb4d7d879635f2715c54503e615626ffc5b704ad37e60c7818b0206406a6f8c05d0271377e12b8dd9818e3dba6b6c27d04fe0adc12b412586aa063c0c581251ad93756740812093cf279c2d289dc9ba7096c1bc4dd1878611c424b4a9b8b5a169c54d4d938b5a169c55e4d6d811600d2637cd9318de35b2636c0c318d936ee0478dba9b9b10ec5a84d3182b634c26e0c05f0aad36fe0eb82549b770e8c01a4db581f6050231fc63f05d136a652884e49b2336442e044a9894612a40ec4d9d8ab217742a1854505fa049401a4d7d86aa0f0c6be4d8d85c236326ccc0591e0d34ee23a8d3a9b23110422e4d8d85c600d26c4c43f08b92e965d2849f182d33f667e849f1b69360e033909a9afb04bc16f4d7982b6139216fc2df05fa0b7401a41e583ca095a6b9c60908f20b8c2f04d6b89ea187a03cc06900f1041e27a8ff4820b041408385e09aa703240e44d4789f610aa69dc4ef09bd34de0e481848adf06ec06a809f0add34c623e84e09a5b027c13d4d2b86ae027c161827a9a4f11ec2094d23847a014411b4d11866e39fa687c019027231ca684cfb90c4d115e22b844f01a92f3620a8bcc9a0f0aec1ca4b31877e125a0fec1ef03fa00d256bc5a715ad287650e85a7166134162da8ce91ece1702510c5ab0b4628825d1c5f1174533de3a18cf70a3d340e02d8f429a030eec2964cfb8546392a67bce4b089a1d0a39ec0710e7911fe019847e99df0cec4274ced8736147c3164415888a1052525c9bd0b4e292a095c12b040a0bf2675ce5f0bf61302672c35b0e85302e2778ff495f713ec7fa4a51888a104a335c4ff0c5511ae234846b0cd5285e50b85ad0b4a274a50bca751397169c4e54a079c6a18424fbc9f70b5a169450349f795f6169c4fb49bf937e29424fcc053047118d631a8c0b0b4a169c4fc49fb93f6285a66ec2010ab928465088b2a99a70b4c2f883068f07005c3c14ccf882a332622284471721331e06181c91f013316064851e98e7022c044818c98db07240c54bcd9c562f32634c93d08062482562cac508553146069851e98870e8c2094b11844a397a500ca011621307e0dc83909823181c10f85410afd302e50785ad1601300622f85c9180127ee2d385a513f53006730849697f3053c26b4bf58746105a5f8cb3305d92f360a384b49793254c5dac5ab117d285e58385ad142d2ece2d589e6975b15140f885588b0b18440f385848ad314fc2b44a718b4a29c25d4c4eb08de017c02d84968f0f1e1c1284b9d85562e723c3c5450f0d2e9e1dd8482968710ec5a14ba385a61cfc7334a118b4e28425a1c45508292c5e38d86e88ad30f742c686110e9e1cac2b449c78b46271a52fc2d30bea18e2502c55d0ab20f247ea499f933e28142d58b16940b169c4cfca050b46281a4aec95d0b4e267a193c607064d26d62a08607168525864b085a314bd25864b089b496832d046f64a5f8b56258a4e3c5a713c525862d389609387270c4e385ab14bd2e760d2837c97330b347904b97835623425cac5fd066a397a4e1c5a30b4e270a5c8c5f70c4d2c2e02b80b292bf16944af4a0385a60ba21d7c3af1b3928062d285a7140526fe2d385a5137d27f64fe8b0b0b5616a45004b0b943616b45854b8f8b5a26825c0c5d709c12c4651085ad162127f62d285a30b4e27f2528c9c70b5a29425b8c05701592d4e1698b5295f316942d18af896cf0aac13b4b5d8b12332a5adc11d10012d0e10f85829003330c4004b2d85822d0a582cb05165a16a45834b058b4a168c5824b4996922cc2586c5a50b462c325acc27704f607e407580ac96ab0ec42a44b5383ce0ba20e9c1d304fd2d464048412969f0b4c3f94b4b8876104a527ca4f0b4a297a5a4c5a916212d165a28a5f0b5229425a3c3a90886104a5a2c5a50b46293a5a1c1fb04ed2d061698edc967b047472b4b398c02178259bc1ab12912cd60938034966739a43094ac588a21062530c1ab114d28de27b83c71fa50c86198832093370d3c7fa488586ba408241fc017107d2206018801f027121de2d18a6090df0b0413f48618be2183a42ec53f0bda2212403c4470546201a42ac41910130ec41d1855683cb07940eb8558900f095c0198418900318443f7c7490d6e1bec3a047e99dba184a2c2c5850e911f4e2fb8f7c8f97118c7db8e4909051f0623c81451fd11ece08e88948f4f168c56247a38b9a187a3c8c2c304fd1e2e2958e330c2507867e181e11db51e1e0eb855a8eef21bc6f64773823a22823b2c1fb0ab51d7600b88008eaf07ec2ae4755802e1f023a6c1ab02dd1d160638257005e05723a1c5f70c550afe15f827e8e833974242473b8b4628fa2b7c4f51a5512b6256856e8e73036c7af472583363a3a384c19b1d9d1c0e223902c8dcf019c81446e383421b9a36ec19f1f0d013e078804e81fb03f4371469b833a3bd234bc5e71991092614682488d23038c3aa467788661d32330c42f0e8919660d18742851f0a3c3a0464380821fa231ec2a7203118ce07590328c630cdc7f2420386a6080a30cc5871065172e2b382748b0f020c0428fc28a53) (q (ReplayFast.packedGroup 6 0xf4a203c08b175606640478bdb073a10bc0168019093e133c28687170e2a3adc37883df080e0fd420d83d117ad2fee5e7859f17c12f9624c814897c702345f243238c0e0c8a199c3330d812f161a78fbe8647087c2c185dd0645010e198804296c73b0c7c343338666213c445808f011a2f945ff85b50b3e3012199cf4916c60ccc0214b6396c616d42c04b6381960c441b9476d96c62f141328be2866b3ce419a85b50ed92f661a08c068edb02345f5808f182630642cf888a866b17e472f808d17d602241ff833b066a2f64114822517ee09e45e5825b0ed92f662af808b176202345f580cb003200ac5ec81d120fa1a647518f6f1796081c12c8bfa9edf02345f581d101162ec40448b6d019609845fdc24917f53ce679c87a50b161e127a4c88b0b4621fa79cc887019600a40158b950442207c5ec8bfd067a051c5cf830517f53bf6019803105c937fe10f82c104723cac13c85c101e237fc00e807c9de713e4764c3511f910bce27b83c505e63f7a206c40d0a22137a074c27d01d202b2760c54503e63f7a747c35303ee09da733c5191e71375607680509b6f410c09d4d7f89ba147a68dc1cd0425338e2f88ec11405109e2138fa8996314747be4caf8b4a1f0a655c5bb0b81327e733851e8c87190c2e04c9d99922d425b3c35d1bce0de41208b6698b3027c13f4c578bce0d5c7c54c4f894e385a626c1150fcd310e1a7836d1f7d2e3600e8f488f431e843ce8f06951b11347474a63867e08da4fac9c5146a090c53142ad855a3bea44ec5e71edd190e5c88f671c95025e0b6804101b6025c2d6864281cb187413d404d809a03920d9c0571fe1060644e81810365275627c8496932f0cbc7bb4995811a0a8c76b489d82da06ca346cdb70aca35fa148c2910429172e21b85ca8cd3036403b45078546095a250c43d07e1102e745862a82d7102c0b5816718b1102e627816d1a3506de61a8cb902d232aa0d9cc5702ce31320c0c16b1a31024624a80908243041409940fd86a2062a048c0db1e5a141c0488e2d03020104240852106ea37540d984b7036e1a3c334812101fa03e40a4815d171906ce290837501b606040208507094206da0c0c4b70a5e06040c88197193a4154657418181b63cb428380911c5a102c0c0803906ea148476481b2830314bc25b8b87097a122c06889951706127c5b9905516ea06048138a8d132d102e06d8f2d012238b425b850706ea148420590550a5e1a3464e81b3113a1a2c5b98b870e2610d424f850a913b1a3444e83f920aa03444decc43193d1a3682a80d11706326c01c8302881712dc06880db1e5a141c1ba8521137a06440d9868d0caa102c4ea8b8288170dd406d85070a423cb425b89bd032206cc34686550de219e44fa852f03022e1c7028435170a0e74267840b02ae000c2d3809693eb0dd406d85070a423cb425b89f513792a362678b8493eb06440d9868d0caa275601c8f7a937b03444fa45078a0e26f424a84b701a205a40b684f1091614bc54689d4993b065c0c98c9c951b05945464c4399c6127c66f4a8d82be137c522c41f1885141e24a84b701a2036c796816502d205b41ba852117062dd482a8b73032614bc5c38435093e06d4347868b0ce21c4c0a08a450a0d0ab677e82ac948b132c77949f596ea275665583f9196126f627885e7096e12f470f8fe108aa05b483389f5137a2a347d88a44937b02544ea8fb11379419e56f809513d5310e21d8c4293eb27d404a8ae0a0c7057482ec01b20b9418616b8346989302140418c48a0bf15547bc46a5839e096c35246a3985a309c3518c2a9bab03ec6ea505d80620f4282cc033006241626eac19302da01046ea81b4a0b30b941d3505582120522826c0ed03910ea622183a907e540f62b190490d421cb42c9400d801a004c73c4905920a06ac44e503387462942817cf2b046940b6274851309c140a6275826ca03f0a9c0304f7980be081a731c33b03fe3de42ac43e98a8e0fa42c142f9825e0be21d8c5db09c213941d88a5080a7014c03e432d865a398a80cc34f058a0e42775c05f1b7534ee28c8d3a99cb13fc672837a9693159c2b18dc285e30a141784b0d961a2d2204ec39d085e01a404381990cca197437b8ea30caa101c7758151013939c60318e70a00703c40358e7c9fdf10bc1ce83de87030e0430f4f4583423d127f2c0f10a5e36227cecf9d0da905f6275817c9fab19ac2924fd386a2179c7c54385818a0e127e3c35b0cd53ee607080769f6713fc2924fb18bde35727d6c1ab0a553eae1ae8f869f3b1b147c34f9b8c16130a7c8c11d1c9d3e1e16a83469d933b2403b4e539ca639ba7b9c11d091118e616a86389edf13ac30f4f6185ae0d741834f5f848209da7acc2c50b8118ee0f182568417073431d820a9a8f02a46a34d11869a3442095c355025534c62778d309eaf019c8384ea180ca3a821b3c19506cd38961228e24967f037c59f4db5832636d2326c69d0c9a3bfc00282109e53020c8174f2180ba38bc09a4f158bee189c154874285ef0d4c17b4f0d8b7e18b2783cd050d813c0608e8ede9deb0d4c30f4edd80ba0f3a76bc0f51da539067208ede9d9f16e47e34ecd881a137a747c29d1e293a2e1b780d48f23027c3c84c6d811602246364e8186ae02a40fd886e9cd30224047842a9ccf022c04784e4864b0c94112832a9a6f) (ReplayFast.packedGroup 6 0x221e1d3900e910701bc59d8efb1dfe309c01b81d5007e00d41d38c3290ff30bc18a8c2090f703b475a85311cea41341a88fe515f61df243cc5651875217e0a58c20904710d44118c3890b330b41198c2e908f096c1574843862a30ba2c9c5611866101c1fa9009162e164a41ec39d0cc21bcc75b900907ea0fe46198f2d16ad20d61888c2e9053021484b4827948a30ca411c42f186e023c80141cb8396074478d8c2a90430a140338e791d56072c0e88259049e30aa221c44300e2158c80b8c2b03a241f47a38e9704b6191c6138b47083e30cc7d18b57103f08c461748158002002c64c480d80e230ec01085b71f4920161128c2e8fef051c084814d184606743f8c4ab18711f961598c2c8fbf009461a47dd8ace0e6421b83e68fab0d5c04f818e8f7f03543dbc43f1ef91ebe16680f1047d1e262d488b48f0b0b0474741818302312a3b7c061047d06be06f81ae8ec32b244c9811d14851c5e45b888d023a22aa331c0cd04f90e2e1fc822e871333cc6ac8d44839314bc07a83890391014e0778052866706ac73642478a8216d42ff83330af904d6097835509f231ca092c0190056081c066876080d30b041c54021848e1e140348019026a02240158021005a091c09284fb02fd091e09a80690cc6091c3ee40698e2e01a464a860b18824114261476d9bda39146f347178e2e1dbc3b6478581120234820476f81120234820817e8edb1c5c33181350052006409986ad901a1eec402881508061ab23b4c60b09911c5e3c280690c16163c3d28455065a1322331c2e7026a01a401480190cc632543b4816502661ab438b832d0f4a163c3c247178f321e2420187ae8d5b023c044808b0d5a1c5c68f816d18a51da633181350112022c3b4832d0eda061465787d68edb198c3b4832d05ce04d401480190266091c0bf47698cc60b9c09a808901161da40c284f9048e1254734817e8ed31f542d187d68cc701a417381350112022c00c8029027206143b8866301160b9c0448019005204e40c287710ed2200442c476985ce006401481390112022c0c287710e2e167462a4717811e022404586ad1959198e40087c6865b13dc1e28e68826b030c19681c903860d448218135005205fc27d88211a1d0cb609a80c308aa0cb433181c10e2e03340bf8089011a3da2066c0190056033238bc0c30cc607041968135003200ac38b82070ec30d5c827471788aa0224046827902fd0cb61968663a08604ec2998cb4865b115406181c109ea179430f835702ff21ec3314135818604d40e08355039213d42f4861e826b0d34650832d1fc2030c014801902fe070c2788134819b0b04103406980d200b4014801900563864066802d00d20fac2538ce88d1b0b042e04333819a00b42da8ebf07d501a60348cef0f6d02762ec85dd0af901a6034809d0f6d08be01c85950cd203fe396865081970d3c09d409d81fe032c04480290032022c04e822f030a04e45ca837301261d0a117c0ff1d5d027607f80c30382027207fd0731b6d027600c8029026602240458769036e0fe43c24093819a325425e84b90a3d01a60498b9500d20ccc1c580ff011a222c44387f7013a20f41218761045e08c419acf2d0ab90276034833307161fdc445883d04860cd404e822517c50cd6044808d04560cd2199c093172a0b0463d424786ae3e02117cd7b0aca367a07fc093136a01a2049c069012608bc849822301fd08be049806901960224046802b044208bc1998db70e2a1a341168717048e1d843b682610fbe1f8c3df87e48edb2f2c2b28bc28ec32fac2b28bce8e2f1c540468835103e210c44187f104860d745f3468d80d2024c11780cb00560884427888717a615945fe43338582024a117c22f04660b2c2ac85d51cbe032c1b9802b0442208c423883d110e0d7434641b78ede06da123cb6d0aca2d82049c09300d20e2c38a40ff8bfe1c1a04ec089011a1db404e8b5f04b62d9204ec25d04c22f1a049c08f011201fc046808b0e2e162c19987611046222c423903b107a217c1ae8baf17ce2da46048bf317360914121824701ba10bc1ce819901fe02740608e8d080619f404981568f7f217c1ae856517a90cce034858b0e2e032c01587bf0b060884421882710be15941998bd48f7f162c41487430e2e21e43df8089011a20e42d387e306ae09ea43cc52f02ca1b3c41c8879035620c243cc08f011a2efc2ce8bb6905301a42c5882890bf02340458beb17b22ec22c1c5410bf2160c588909290531d0c2fb80cd018600a40158e6305ca20a4297885f0aaa11740148019011a022c73484f709f604e43b88b7b16ea0d045bf485f8bca17842ab848b09461302414c0cb00561eae11c909304411c5e044808d1a2e04ea1c5c089011a0e2a034c58b00d11c56065813b06e5162e00c80c300f9153e12d8c2c880f309c2a78c32866b089c637406980d22e547a44333811a022c5e78341175501a61998335019600ac110808f011a01a42038bdb17f62f842b08882880f15943d5406980d2159443c85650b46220a034c7ab019600ac110806920762e4a034c0cb005608840478bdb085e02245b0808b175602345e78069019a01fc07f8199080e2f743128bd5051a0d042c584990a5e147c26581590cfa030406e85bf17a1162e0468bcf01162eac5ea8341005a0064414858b07ea21fc42f8bd70972))) (q (ReplayFast.packedGroup 6 0x7060cd8c29042e2d5c03181091846055c1528c31053e30ac3968191018e020c1ef80f9086e3b8439286b302ca089c1ba837703823092113c72d0dd1085e0848c2302ae066c61482a518620a7c6158341186207b461283770e5a1a941138c2683371cb40cd8c390872085a124c72d0ace41e445b42178322019c0848c2301060f7c75d8eb71dc239ec10b8c350ace009474e801306020f9c24c814c842f055c06984af1ec5066e0cd8437086630d461b84b31c2d066e39681910212308c04183df02ae034c018819b186a159c33e419b89660faa0c8c15701a6031c0848c2307be008c01480b5017a06740c8819b187230946188e1303da0a9461e8b571852072c61a8b110b95072e10b8c3a82af008c014824901aa1b943558c35088630f4018815708723e3c61c41578212308c0c881570052008c12480d501ae1fdc61483df005e072a0abc6ab186a055c61b855f095e0ea2355c157186e110c61e80290046092406a80d70fee30a40848c23021a0f7c0188567086e03d461281910d561bd20abc443187a00a4011824901aa035c3fb8c290212308c1ef802f0866055c61a856701ea30940c881cb90522da20abc443187a10cc124815718621fdc61483df00621c0c1f9855f0b661ccc76581cb04211c0e2218c3d086600a4011824901aa035c3fb8c2900ce0424611808302160f7c24c84b11872067426780c10e321432372c0f518491aae041867d9d3a0c047a044438052008c12480d501ae055c61887f71852019c0848c23010604341ef8031005e189461c819d0dea30dc218902b1dc21aac73d825718563bbc180837306ea0aec3f2424984921b94615842d0192055c61887f71852042461183df005210f47b2843f186a30f461c8567033a20a2124c7f7021204340d4843f0876139c611843b186e10fc61c84cf087a30f42c08c29087a30d42b3894282af042461180f9005e055c221867d04921134223870318710926221867d02ae06a40848c230fee30a4086810b005e2cec124855f0aea30d45b4870983360f7c07c8031068220a4358c159085e1aa62658419186d0926018815703520424611808307be066c3fb8c2900ce00a401180d50d623b84354802f04ae30ac0e882490b4e1c22381cc370d360d045b446f58832104c27684e08d631ac461c8435086230d461b84078e06101a358c509186a1ac42178c368d63116452845098966101a221c031021604340ab81091846066c04183df0fee30a403381a9018200a4011842d01aa142461c86b101ea3c9c2218c248a132cec21a8c350aea40d20d4c0230052035c76941578212308c0cd80f9004600a40178c3d16f6035c06a843d087e10ec61a8c39186e133c0ab86f50cc22da20abc43f187210ec61b84cf017219f438c81570a12059429081a91c3a30925bdcc3d0fee30a45bd856318752dee0848c2303361fdc61483df005e095c6158829021604240188439086e30e461a84b11c051fde42187f6907b158461d47f7821a042c0178b3b04421fdc61a85738ae615ec2f047f796760434085802f044215c461e810918461fdc017843b087e30dc61c8c3b099e20f45b4c25718551fde011802901aa2da4014802301aa035c086810b005e08840848c2307be2cec2b88c3d086e157c0418c3b07f21fdc75c457781e22d5c1fc807a87bf2dec1ef8c3d0512153a1efc4410502008c014802f01aa095c1ef8c2a8ae315c42bb4b7b98520a2c61582810dcb00bc12b46cd852630f422086e4893b068c3fb831318610da6149849f0ace2dea14acc2503260c0406b80c3185a30bc1888c31052a0ddc1b486cd1d8e089424e4075832603e400190150a0a01d25c9c29d1da521ee73d82708e5b038c0708c2503da2d5a374c28905651a4e27884968b6310dc21c8433186a30e46278c368b27127c1f2454f889630b2156cb5718620ddc14380df100a309c156825904b637d4615449d9df6309a225c229185d110e7548c2c842f01c401080d5202e0a04152829b185630a461681d1042e084407086a10da216c42cf8443186d101e22583f287bf0a0c1cec0f7185902de1fc80bf016e0a040378021073a101c2af8de504420184615802f184e0a0c01e8c2d00ee191c37083df0932052c610849f01ee384c61c4407816e3e9c01e89b4852b0a1c14a8c2d187a03dc2208f1287c330cc1cc859283db07b4119c22b185d07b661d80ed18521cb475a8233186a127470680511856007c01b8c27080e07440f64233985230ec2b28eb518660fd41cc887b187210d41f086e91cf641f46158b930e5907b681a855f20fa1a643498c2f03da08cc2a7472d9d6a30f46198c3b1852158c0768dd5184e101c5d7904907ea1a8461a872d087a14e42c8845d0c161df25d7cc27080e40f25d5c3fb17370fb41d08c32893b112c076806b011a12725c9c06b1329085e01085650ac630d479b8c3c801f067c032830517263aec7628ecb001e085a5c9c009001641b25bfc28105320a6c6148c3103a20c145bdc2170ce63b625bacc3d086e10e461a84a7187106560c9819518420c746184b6981e22d5a5b2c283108d06d629081b496c33a0c03b4b5f828e308258bc28304b63c74156485f8932127c42f4b1187f230ea57dc383185d26d66178225184d22de40f8c269117003c108428d810a0a3475d46e5850a0a2c61686e51855) (q (ReplayFast.packedGroup 6 0x30661e883d0181055e618800b186a03e40848c2102823d14338810b1852068424f806507be3b141468c2b053e06620a0c10b1852042461081a1001630d424f83df0602112c6168c2f0e5a08ac112814116ae309c01e80770ca2070473886eb0abe41fa0a0c22b18760fe45ab410b82ae30b40058c35021630f42b38191021230840a080c106020a520c8c00b186a042461080f9052e0a6c6158c31060a06447a2410b82ae30b414e810b033300bc0428b688217055c616829d0352042a0acc5670019055e3968141821230840d0800b186a127c1ef802f001a159c61e810b010a141c615410b821230841ef81a1001630d424f80f90cb500367da800d07cd027604e8141187a008c014829d1e3e05042208c3c813b050461e8441185a1cb40848c2103320f7c041806502b2199438e809d1852055c617830518620c040858141187a189461c800b186a0424610849f033200c459d850d0996133c61b841106e60dfc210861e82b30424610809d1852055c1828c31028230f400583671869055e616810b013a30a40058c3502123084011802902ae10b441180d501ea2d5c3978c2482af30b40ab8c310e5a050461e810918420664041800b186a0f7c07c8ec5093e0aca0abc10b0e5a0274614802f02b2055c5b44159821230840118029085a035407880f516ae3334612410b8e5a050461e809d185204246108199001630d41ef80f90062034c15482a3186230ac182834102161ac40ab4141813a30a40848c210332002c61a83df0ace10dc0a08159185a1cb410b8305049a30c20acc14101a6002c61a809d1852159c0848c21033203e414b829b185630c40e88b7f06820c141b48499051e30e434c867908ce05620a0c00b186a02746148567021230840a082490e5a03046168295860a2bec6184249801630d421b809d185204246108199010601941ef8ee11cf60a546168249004a2d5c1c1c0051d350a560848c21013a30a4617800b186a10dc0cc83df010601947708e7b0ace08b48248c26842f002c61a8437021230840cc83df0106027461485671d3905060058c35086e02746148567021230840cc808307be0c0474e80c1801630d40848c2101f2008c01480d701aa10fc21d8c390dc630da04ec00b186a042461080f9004600a4017809d0182035c3968c2d05323c4c5c98f27044210ec61e8c39060230dc61d85610dc5030604e8141021230840cc8083001630d41ef80c1187a30bc1158c3b16ae158478240c181060424610819907be019404e81410182386c07c802f054e0884180813e8283002c61a81091842008c014802f085a10dc21a8c3d18720a9c76b8f2704420354078829516ad02760a78109001602740a78141054a085c0848c210332020c0058c3500ca0f7c0118029088230ec06a85770c8e1bbc1b3c4350567189461c4217801604240d4809c8283050461d4157801630d40848c210106066407c83df1d8a127c61c80651dc21a7c32e86791ed60d0479a816506ce0dd43678c248283053c0058109004600a404e82a7028210b406a80f501ee03c461282ad18590506084800b029e027415381a90abe042461081990106002c61a83df185e08ac7828b56813b398404e857d0bb6044a005c109184201940a08b3b042e002c6148157184606641ef80830af230f410e857b0abe008c01486270b66112436880d501ae19920abc10f022215ca005c109184200c400581a1187211247a6400b821230840ab830518620f7c10b855f028209341808c2f00160e0c616400b87be1cb40a082170abe20a461581091842055c1828c310602002c1ba900480171cb441082b300163054357424d85360a846168c2b0e5a20a20a0c14116ae055c0848c21049a30c41828233846630a2126c14116ae10b40188023005203c406a82a916ea380a0a0c0b9017a10b410b855f021230841ef80f900620fac24c81411c36193461485790b6230f2113cc31202e30aa107c1091842008c014820e842f00c47c1420f9ece03dc6188f13060a30a20e0c3df1bca30ac0428e7082af10f400d81571c0e2d5a0abc157185a00c41f5847909320fb40848c2101f2129c61c81a10286386c396855f021230841ef8b3b0c9a30a42b98579021e30f461184391e51066e40a8e9c82af042461080f90062055c14c829b052e30a46188c2b07d60fb424c855f1b2e0646339827082af00a439b410d889630a2085c67b1d960744182820e82130f7c07c80310212308c04181570322066c61e829d05520a8c1538c2d186230ac614872d0682019c085810d186a142461c8407186e1a6c2188e90821b055c0cd8c3d054e30a408682a3185607441ef8879042104360ab819b187a0a9c61480670212308c1548c31054630ac1a0829d185a1cb40c880d301060f7c07c80310d323b2c33c86b11d75042e0ab819b187a0a9c61482a31856074414e8c2d0e5a0aa461880d30212308c086810b07be2cec2af8575186a1c2433f82108337055c0cd8c2d052e0a646158c2903821a6410b855f20f9085e0e0869902ae066c616829918520a5c61581d10fbe055c0cd8c2d02120a6c08585af01a600c41f984b10c5d07060848c2302ae066c616829b18620a5c6158341053230a40e8819101a60f7c07c80311d4619e412681590b3e1aa20cdc1c1186a066c614815701a600c410e84af07e5) (ReplayFast.packedGroup 6 0x405c3604079802601bc614828500d62d5c396806300f230f42b384370f520e0c73c40799842004c0378c29050a01ac5ab8c3b088215941fc87a905e21d6c3ac8c371872008c2998079185641f474b86471f4602d6619841f08b901e6424899480df01bc14f8c2b054e30f4009872d00d62d5c61d8805184e3acc5b2859f0d5e30dc7638a451f4630ca037c06f1d4e30dc03c80b5186901e6037843d00f102d603780b5187210fc03cc07901a902d60378c3b002601ac5ab802101aa110461e856105121d6c05a8c2e8173096406740b5893a06846104013985a004c61d407580e2035401683ec8027043400980210ac6159461e8c35053a1cf2009c06b16ae01d4036806f00e2308405c8c29186a0fe405a80c1103a0c146188c2f045a309c0e6803d00ee191c3708e970026084461e80bf0c4a164c61c40c180ea01ac5ab8071186a0fe40378c2901720c040608c27045a30ba060cd1b007a2d8205ac075016a01c403785810c4a33a205ac06b16ae01bc614806d01723084618819f1e2101d603a8c3d004201ac5ab814102ae30a42c0829302123c5c06a8c2b01820a6c042907d18621a74765871902b602d4610819f060a16c40cd415b80d62d5c1fd8c33093616c43738c3882af00840358b571e26056c61a8223184e02e40ab415b8532008439b4141828204320abc06b16ae0fe401e842d00163e9c03b8c370c8e11143708c3907ca164c43f885e828301d461e806b16ae0a4c0848f171856030483e8e970c8e050461a8437021505060358b57175601ac5ab8077007e2e6a084c29300d62d5c2168109021610f461a410b87f209d2084c06b018101d6010806480d7216440f8c3b021230f4010806b01e201d421e80d5184e08cc61d82810e5a07b46128563039a08447a38ecb04b61abc6158691054230c2084cc3b004201ac0788075087a035439682ab03da309400582a705460aa46148c2b18620ddc40f8c270d461a9471280f386020c145af407581e230ec01081ed184a01ac61a807501e630f422080d5054e0a8c1548c29185630c483e8ecb0d5e0ac445b40f3986a30ec40f8f2d07c101d60788c3b004201ac2b28561185230f41538ed2804b06541808c2d0e5a002c41a8c3106ee00946178315062e0c34610888300ea3a12012cc311856022c61183410ef5004e74b86e1004a004c80440c181722d5a05ac00b0292051c24c84b3060230e432c836b099602d205cc0df184a1cb461680f3185d02d67288c2280cb03dc5c9402396ae008c03280b9017a01bc04ecf111851008e03c8023053a3c9a03cc0211875008e6128b57185a01e4614862516ae008c1564079999a01963128c3080470a9c1548c29199a30c2005c031001630d404e8c23004610b421a842f035230e2011c09d1846042461083df01f2008c01480c11872019405a8079187a066422680d501ea3cbc61283d71859003643c800c80f3002c61a80791852159c0608c39016a042c032810918420f7c0118029001a064c7d28c24816b019403c8c29001630d40848c2107be050405a8157187a159c0078c31054230ac83e86a10dd640c43ee8c371c0a30ca05ac0d300ca01e461480c11872002c61a8109184203e405a872d185a083c14e8297028630f461586750ace21ea0abc06500f230a40848c2107be03e415482a3186230ac0cf83051e49050603280791852030461c809d1846042461083df01f2137461b80870282055c61e82a91862067c78741578282027461180c11872137461b84cb00ca01e4614800b186a042461083df0ace003c78c8c310b3e0a84615414181a601940608c390212308407c80b50e5a30b4107829d052e050c61e8c2b0cde1bc40ab406580f230a40608c39001630d424c80650e5a042c61680d30a5e083c14e82970a3e30f4615856704e2423c0ab40658212308424c80c1187202746118023005201940c9819f184a30c47d28531018e034c28f836f02b6071a032c19100f230a40a08301036a30c40058c3510f201e46148109184201941ef802f105239e461581cd049e40146138ef104b20dd47398c2c8283002c61a8079028230a20dac00b186a0424610807918520c140a0c141033221e41ef80791d3a30a20c8c0c1187202746118031010e30dc22281908283030461c809d184600c40698141010e06a661b819189ba10620a0c07918520424610806507be3aec7658141187a0a8c7778c2a8283002c61a83df0ace085203cc0c1187201e414f8c2b054e30f404283df053230b43968109184201941528c31033e199437b81570dde1a2c06980f9028230941bb865b033e12640da851e82af0274611800b186a132c26e8661186d050603c82a5054e034c06380c1187202746118e750a62056c1cd851e822311146bf4079818230e4085809d1846002c61a8109184201941ef802300523e9421f8c2501aa064c0788b5700f21264297851f09ba30dc04386ef0c8e15dc61d4079818230e404e8c23001630d40848c2107be03e432d8079010e0fdc61b8c3309ba3812085c0230052035c73e40c1813a308c27f814101820c04017810b18520a941108b3b0222043c2b88cd08183042c6148141054a042461081a1001630d424f83df01f2030476280851dce30aa060c00b186a06a40604141821630a40058c35004600a40a0815701ae1cb46168b930532))))) (q (q (q (ReplayFast.packedGroup 6 0x42602e888107a503ce17a901a819f2294062c931023a2352060cf3b0c5502f61fb80bc817f062c02a8188817b3ac47f740bb80c60a1474d40b9869e227205bc3ab07dd02d62d485a3160102c60fc886e813b0ae4655407b878e0ca2012c07b0bda2c7c360807b0bda2c7c01285f114fa304458e85f100f629f41b888650f3a17ac2d48aff08b21efa03dc0251d7e17bc49b40799b7236841a08d3480e30d4c0fb8996804b16d4012406f87461062036c36d1ee901ae1218da0804b17b458f85ed0bde2c6428a886910d617ac68440238062007c0994005800a31f4632825b18ed005e1a88fd880270a2c414400f823a39ac244400d8bd23bd2005c3551f8900260fd9092800f0d441c84005800a366c1308d70800b099412e8d6e8007108c058400180020024614800318620a1c2a74003801230a4225800506020024614806b16ae000405f800701ae30b41448283000630f46158c351876379405b855f186e3e7c4134005801230a40068c2100d62d5c0028001000e035c0058017185a0a0c1438003185630c461a8c3b03ba0fe403d800f0c8e3cc4611400f82ba093c72884ef0fa900260008007018a1b32001c001050e30c41418c2b051230f41428c29106a37ba000c00701ea00040358009186e30940078c35001a30845ab80131852000c323866d1d2e385c7f984990abe222c39a4009801a3084035843308620022001cc25002630a40068c2100d62d5c0038001001e30d406b8eff00da000c6198e0901a2157c24c864d1c361cd2009c9b500d62d5c00b8c2d0046001c06b80c71df6193c359801318560ac458b8c308027193c3598017185a001c06b80128047000405e800d1842001c06b806b16ae0c040118e871851008e003806b16ae03d407b8c251dce0092007c00d1842001c0358437086a03d4004cc3d004630e2000c09d0001001607a80068003003c0028c290002005c616800d1842001c06b806b16ae018c74d8037000600fc01e8ea11866309c180807080030034610800701ae031c0358b5700162cec0428087010602ec0008009185630dc6118eff03ba0574323824f1ca219b426d813f0faa0e0479f4005800e035c00b8c2d00de0dd4325800701ae01ac5ab8eff013a0004002406f801e0034610800700de01e4002409d800e0034610807983261b92002c017185a0034610800701ae03240358b5700c61bbc75d8e9b1b06191c7658005093201ec10883dd0abe0fc461a406f801a308400380d700d62d5c04280bb18560e7c743401781ee001a007c00d1842001c06b806b16ae30c40cf809d0a9e001c06b806b16ae00346108c31033e0274007800d184230c40cf806b16ae018c00380d7002e1bbc323806d186601bc01b803d184e01c60ea8007018e0314061806b16ae002c110855f006a36ec1d08c37186a1d6c61d406f801a3084618819f00d62d5c031800701ae005c74d406d80d62d5c01f800701ae01ac77f8b56802f001c61886e500d62d5c0418c230002002c2828f92801f30c4003839d001e020c611800906020034610800700d62d5c00580f5184a0ddc2828ee8802702e4157400f86020034610819f000e035c0358b5700c61bbc75d868b0ce20034610819f000e01ac5ab800b01ea03dc6128c2d1d320ddc6118505035d003600380f70026003c61680171852004c24c87f1050a001c21a800d032e1b92006c00701ae003200bc00b1086051a009c00b0291003e2578c34800f005c0038c3500e2004c0378c29050a01ac5ab872d00c610f40078c3b004203541518c2b010a01b475d88291d8e157c7d18e09186501b60078007186a01c421e8c3b00420354154806c801f001c61a806b16ae004c39680b50abe3824619803f001e3c2c379400f800e30d421e80b50abe0fb41cb84a1001e30dc61e807100f201b480b8c2b0b3e005c0058b3b0cee1024265841b1ea2030461c8197033a3094611853702ea0582060c4b30a66422205ac00f186e30f40038c35087a01c403c806d202e30ac2cf806f1852005c00982850c6d01e60078c37010e001c61a843d002e01c4009806f18520a1439680b5105201e411340b5802601bc61482850e5a003c61b808700d62d5c0318017000e30d42af8e09186600fc74d4079802e004c0378c29050a1cb400580f31d3901b6618819f0346308461c86c11eb5003e0038c351fe6157c0378007186a004c61e806d1862005c61482850e5a385c24c800f095e3082036c007186a10f400b806b03962d5a00bc007186a01c42d88c3d002e30e42188c371d4e16dc7f940178b6230f400b8c21000e30d403584a7004620348124017800e30d40058ea4800f002c00b80bd000d005e0378c2910f201ac5ab8013050a1cb40858c3a800f005c5f2801700da01e42178435186e001c61c4079802601bc61482850e5a0032003c43f00d62d5c753800707ee14bc05a4007802601bc614828500d62d5c39685cb187a30ec1518565185641f43508e970dd6191c1f180071f71005e009806f18520a140358b570e5a308461780790abe005c61e8c3b00420fe4085875b086a30dc61c80230a6603040678c31070a384a067c30505221a7474b8e1b0c8e365c0018fb8818314cc24c8e0f022213640e4818d1ce9005e03c855f00d62d5c009806f18523084142872d0b9610dc0ac80171052127c6158c39087e) (q (ReplayFast.packedGroup 6 0x24241a780270b4624320a3c6130ea21c8c36b8fc70a49048e16a86850d0238fc7238ec31db6134c26a834b08d216740e786a6818b06ac36c87230a4d011e7ce837a804f0d5c062810b05aa01bc08a826d06a6227c4488897004e228c023889b02460024067412388c6163442e88a6808f41ec44c85a5114d009e1ab88970ec61d9c2c786130fd21d240f380470aa207a437d852d1bfe22942358026818b048c0378115023a06ac0a3824b018a2394304828b0b1a394c7e386d685171e941078950818b0454091811d028e092c0d583530516002408a80c520f60c1e49285a512ad0a2e32b8e6e84972464489907b041724442d2891c828f152c15881ab0b1e1e2a091c10b05aa01bc00a826d06ae238c3cd879f127e245c450860902a2046c08b87a1129617b42c68e6f0fd21d243a786c50e161cac7c3835b0c563e2427f85af09a6171c234820b0ad5042e00a88f706ae0d3c476806f021623bc46d88930c1206ac0a384ff19d218ac47d835b0245051e2928e530e3e1c8447d86b70e9637a40f38dfe8247163436b410b86a62312037c35700de224c1a7806f11da0c0400a88f71bda1d4439186011cb213fc060406f84da0d3c1ab81230be20d4c037810b131a259c2318b41174618440f3854d0a761d244c886fb1fee156a085c11d147a054423182d70be218443a486c5028e0d2c2cd88d680df0054136834f06ae048c2f883530c3a18443a4870b0216051c0378ac11316054426b8599158d01be30e834f06a60d5c00a812304da11b4037890c8217117c037810b03962b4a085c5f10c221d4439183010c16071419f810b038f057c68c410b8216263c4c684cd0a49042e0a8890680df182c08a85f10c221d4439187490d8a168c2d2824b021601bc0a88ac1157241ec566406f86020b5c830834b06b6165c2ce806f15860c34292406f892e071419f8d571aa2111c037410b822a182c18085f10b46169412586110e921c2c36282d7038e059c1ad810a8497262c4c88feb1311042e1a5859d02162b04300862b09fe1352085c497067e1804315810b02be34ca0e3c5f1112a18440b381c682470b5c2f8849904b20d7418b8ded204240fc3a487470ea603ec6da86c50e161afc36d866f0cea379c830830706f23a8c33386b3010a059c6ca828b03a2038c1eb824b080a134423188471682048a18bc49906ba0b5c6f69021207e1d243a9819701f636d436286db0ce2379c83083790d1e021414181671b2a038c1eb850303610c160fd82c10aba1704157ce2b042e06420b7c08904f1054e52c8e6d12e905062ee85db028a044a06dc151023a05ba00ac4b7097609b41ab8353002a036c0a9811d1002180428a862b06b6251c47f8c9702a205020a9c15306b63dd20a9c92b126a23cc48981510a2a3e1c3638e3f0e960c8476f40db919a036c69087710c021454313862b119e231446482a906b605440a9846309061f2c37c8ec30692167477241538772115c46540db918a180428a862b06b623644678c9702a21be437f8ec30ea23f3c1a34015896e12ec136835706a61d5400a896f12ea25b44b486010a2a189c31582a901b619042f68ce912e5036e4b683210f761d2437d852d0772115c4b5401586a612ec1ab8755060a12dc1368015130226ac3e386010a2a189c31582d505520d6c06d81530c221d243a986b70d8a1b6c174834506f2079c12082ab1c4609e20a9c5ed062d036e6ae85ed19d2269a00ac89f002a0abc4c340158232005406d41199cd6325a00ac2d50a42200408f81190c02145431587670ec6225c1ad83210e921d4c35b86fb0db60ba4296837b06f20edc07186c5068e0d140a981cf00290c86737831799d2033a182c26d06ae0d4c1a78895096e231c1828b5b12050c562ce88d6861b13fc81b4305896e12ec5688ac901b62a2c64b86010a2a18ac0a886f906b62d8a06dc9351152047446c409b81b6026a178c35d20c10ace7ca8e4302b90ac648c82ad8b462472151c5a3126509b61ab826d0545003e1dd800e85271154264426d88ea187430d85191cce09b414984df088e0ab20b7ce4102dd0abe4008893023a23ca156cf97095a3fa2151c34f0a321804060429f9dce08e214cc1cb12990a5e69284de852b0ecc007429388ea09b47ca8b388523329c2558f971ff10a3e23a8519205218041198f97168e12d2146c5d90ba6177c31d42898a3a4072143c15d09c90a1658e85a3164103d607a8cba84eb0d4460f427186a21e42107c20f0d8102de2e780b684cb13dc598425b89d21032127c3311885076e0ed905e849b00e433442498c0a0fa2119c4eb1f9908ae3008cb0844f0204624421781d6109a10ac3551b3908460eb8dde804f17b4013420fa0ca34120f6c76f0479077602d8e5a83ab0a8c7e040b78baa177405b41cb94c224320e4c3c51cae155c2ed854513aa28dc59a410d866204320e3c7490d8a41820e0c5b5076906d60eb8506835f146c7be41a98bf2424c112870683470d5c7fa419f843e0c820cec3c5194905be08e816e8337168c5d941999f1a138a0cac2c1175a07ec2e08ecf01d6064628382788213125408441759dfa0eaa0adc05d092a38bc09c4159854a08820abc5a313e50436086862a828f0b5c39f41419fb63e1a09fc0230a9238f400e8132822317fc28b85bd0c4d04361c7838d151a18a2085c44500dd) (ReplayFast.packedGroup 6 0x3e64653420d8f0602a418a82b7058e13ec0c684510419002e097800b0bbe27521a0c12f13a90cce2758fec8653143c653432186ba374c6f34317831218cc0c2431586ae0f520d8c19703610bae57985a713dd0abe150828c852b0f1427b848c84db3b3c745839a849b3b9c13b420d811603520e5c00f04fd069e040808718a505c60428081010e31d20a9cdeb092d048e23e847b0069047e5d28c1c80ef01dc126803b0001046e223841282330234294411799661832085c5e71ed903760cb81a119e5036e6e58b491b09031606f80d918b5026e2ef847108e607f4005406f94422872013c6030a2618aa00ac3c50ead003e0078357004a0054145806e802b0054012800f004e253a023cb2b0b4a2c0a013c027004a003c1368b2b0b460a2c5934027855e06ac2f980270216047464b4027804e00940078934804f0abc012826d001e026c013804702a2251a023c1ab05d623aa013c09b08da0abc0d58015004a0d5c136800f0216009c24c834f0c3a096430481c502be251c3d889590f6a247c0a88321022a046c08b8497008e0d6c1b0835f0c560a2427f84ab1a3a048c0628ce707b605c41be80dd0cb5026e007802511fd003e157810b0972003c04d80db0232047c08e8463090a1c043448333172a236a08fcb9511c104660d582d30232054c479411988c6047482940db81360d5c01384b9055e042c12c80db1136224c452889708c617d408c811f034e1be438086bf1d86297c35e8f611bce14f429f8a03041a1a520d3c4630a5a2e9c1d987571145036e5ca8890813709b41ab889f097209b449584b90216003c15781ab04da072c3ab83b30be63dca007c26d002a0d5c25c82af0216096404d89af16262a84576800f052a2c7204dc4b911ee026c4d287730231026e49681510932118c08e80db1e02069c35a86bb1c8e1a1c37f8fb709a605cc2438431083a011404d850b0e26194a157c26d069e0d5c0858025055e2b444c68a8909722b0418a8acd001e2aca18ac2af04da0d3c1ab802515a212e45608a89131a042c14ac2950ead0abe157828b85820a2c2e042af804a0abc1a78ad90b462b72157c2af069e0d02157c34f06ae042c47687b30231071e8288c9682a70544175410b82160054136835706a60d3c46388d1111e233c4628b95062d042e00a826d06a60d5c012834f0c3a25d452d8a4314b228e40d581510216235c15786830d8a1c2c0a982f11caa045452a81c710ed0abe0128353069e0d5c00a810b148625d452d871f1cb1042e1a9834f002a13fc012826d14b2296c300862b06b60d5c4ba8a430356042c808428b86ae07ec125c2af0ead042e1a98a3906ae25d40a886c50e160d1c1a485c9062a135a013c02709fe33a2013c353004a042c1258a39004e09b452c8151069e290c00a8a5b0356324c322424b804a0d5c136810b004e18141a9834f05162a2c56882d502a20ca43b08ac9068a0d1c1ad866b04950d1636386fd192d0ca61a7802502160a2c56e85a30b4a2b640ce8abe86433904199428b804e09b4012810b128e23fc0a88015129e06ac64980468217042c190802705160d3c1948345023a0d021a2c119068312e448143298516009c08581510642005419487a11c821d32194c321004e04741ab8353097234843c78f0682170c84013828b002a0d5c1a9834f11da042c08e84b911e5042e085879d10623c1a085c1ab097204dc0e28cbd0042042c4168f06821706ac085432186a623141a9834f118e0d4c00a802705162e54468831782a206ac46182eb86ba1b0c178428b804e09b41a980090972233c0e5c8f5125625040078914804f09b41ab8027113d01be4db85a31371009e1ab802511520d5c00a88a1097200241ab834f112e228c44d84630776120c2d181cb0be5009601282eb00de0a2c01387e70b1a163c1868357069e0c1456a42898c020e8414483ec804b09b4013806f05160c5c1908edf0d6a3b0c72382d51aba170c2f5802502a20d1c7e384d286433b7c35d87231f590c5e037802705163b7c35e875305d60d5c3098e6f114a0c36010820e85d701bc145802704da0d5c175830d20ae225c76f86b70daa1aec391868703561ae4199835b14da18247ea430d869e2402175c06f05160b54013826d05d60c5c0a8830c862f00541ab899885d70bac037802705160b54136830d804a1fca175c06f004e0a2c76f86b51d860b541a3835b1f86391c00a86010c5613fc26a859d15e10a2e00a88f7069e23b41ab889300de009c0d586570c2217141758c790d75092e64b8e491ca901be037801504da0d4c1a78027118a233c46888c702a206ac3a686890d0e1c9c36c837b06b607a6300862b032b13fc72c410b8be6325a037c35306ae223a013c06f0c1200541a98357004e0d3c0858021101e1ffc3dd81478356051a085c10b06ae0d4c690835306ae005401388d100de18241a788c7111e06ac0a38353032a083c46a419586a616240ca88d280df009c03783531185042e30e834f06a60d5c13680150c160454037810b004e071c46b81cf8b46234a0e3c1c50eba11b424b8dd120f60f2c0e386ad0495071e0e28a29144e0cfc4b28a23035605440e3402780de04541368357069e187401381cf03d211b424b8dd107961e0441f88dd0497363434b8fd102be05020f4c34f004e240c1a78357004e1eca0e7c027069e))) (q (ReplayFast.packedGroup 6 0xc34106829706ae13d47e4821a841b01342c6858f061a0e041ab8461041a110c52e446186ae16342c78b1508870b040fd831504fe029471b420d86ae08341f4c5e51c020b040fd8c591b2108361ab858d0b1e0c340128a81165e17c430887490d6e200450185a5022a079c1068b08870301341868297860a0e020d6c4d10ead01360d6804d08aa142a067c5d5052d0136026858d061a103a026c1ad019e0fa40268443013a2d040f385590baa3dfc26c44438b1a163c1868a19165e2aa418e848487d31634186839d804a148a0d6c1ad149606b41f484671682079c01282b1061a15742ac8bad013a0ecc29d82211746110c1ce89e9151e2b9c18e8ab0873b17c430887490df62d040f382b10a5a1184285839d09ca27b44f585278a3234c2272c5a704c62a443b68ab488cf009453785a713910fa60d684670eee257408e83e888cf00945358b5b12ed06b62c6830d08ce13942078bad004a0c3404e82210b1a148c5a081e7088617c430887530db61d2436285270a52287c4ec81ad142914a62d383211559149e56d85a713c9110e2ac855d059637ec2218e368a472a1428ac5a713a113962c6858f0905119e2c6830d019e103e46b85a71389033e186858d004a103c0678776885b0274110440f94ee2d6c4bc43818b1a163c21642dd81ce09ea122c4e51b2107d60fa838082cf22140b38faa846f008470586311c520f0c16e840e835b37b43a986db0e8e1afc2f8835d0eda22147b08379048a41f40d68e268437163c22a84668323132c19f8191043608da272c0eb04f5134e795823889970cfc795823e895b03ac5b8447788da13ac2728f9508950e0e2a08e5d0705119e2438952809b0b2c22a85f10c221d1c35f842706b6334c1048b41169e079c08a8239009a38b21f4cae70b4e27a21c1cb41137d0a1e2748286863b090c3b6429f83ee0b043c2827f1e560a7a124c0c7043a348a012c0250c160924263431b8bca155426542978bb6144c14b834486270d5c7e4431187060e4a0e9c1d304710a261458b2c8493180c010851103e33dfc21c4113847e0c4411c402583e211b42568527079600841e183a30d2e0f8c0a28249092a044c0a784910c060c4c1e284b71f920a24012846709fe27ec2918a070e3e170c2f6870b09a62ca42d38a0c862714642758ca683e312b412486030bca008429387691eea145414487c1062607c428783e908ee0c6c7f443138f820e741898fe31fd10c4e189831d00a5149e25682490c060084115855d0aae33741f985dd0a860f8c2e08f83028a1f0431283248a230dc42dd8f88849312b42f285411ae6087c12485108a4b16142ae451f89ea38e228ec12309bd144601090930a1f2eb410080348a1b150c2a2840e86ff0dfc30f450b89b62472284c359197d141626d8503961e16b450f44dd95ea169c4f844479cae179401085570bb61754223430f861e3e1226dc5a50b4e22d226cc021087113460fd821704fd122637d848913ed133e4ce8ae516b62922266c5a511ad132e24585e089672dc413d43c18782155a1cec0210aba0f041ce40f59eb203d45e2445188b2114406a44b188aa27f2082ce3d020912b623584ad0b1a2462256c30d08d6254224ec5a71431126e2d28b08891b16bc7c444878b4a248a242cad50b1a0ac2241ca190b4e2cba23fce3d1ae511e672c8fc70d7111d62d2895288e722ec2d3895288d70c342c4858f123502be00d80ae88d316ac45e446788da12d2222c17d088a115a05fc0bf015e03f222fc33320c605f222bc46f09d61136143810309c9112e2f3846f0bc109f6007827c881f04c4207444988b6114c06a444783ba125a221c05f13f110f630584c48873116c06a44378b6a33a4219c57f0b02151c7aa442f8c16131a10cc5a31279066e0cd8218847711bc11d440f825200d2164c1bf06620b241c9425b8a22137c12d840f169508ee2f38ba91e79086656b89e283df08640f7823a885b2c5452e8b5b1365026e09a809a884f06f4003418d89f6063201ec03d060510762fb809d0839024e6748093041d108e28f80c0883b11641f24385870a09e2206cc5106e50a4628c829086330c6411a440b86da1c541ed44099ca203f2203c5a7116510168008b9d0629100611d8401046d014e11d8053046d1006077807c837706ec06a80eb1f410dde1bb889684db08ac136426b84d6291a0a9c78302a504663c1811882471e0c09141dd8f06077204dc783013503d63c180f483931e0c0e443f38f062e62136c78304d90fc63c18ea687d31e0c44343e78f063baa032c78300c90f963c187be87c71e0c7e843e18f06102a1efc7830c850f6e3c18e8a87af1e0c76b43d58f063b3a10ac78304290eee3c18dba87731e0c6be43b78f06115a16fc78305bd0e8e3c18d8c87431e0c2b7439f8f06341a0fec78303f90e763c18a0487371e0c80b43978f06197a1c2c7831f5d06ee3c181ba87071e0c7d242bb8f060aea06ac78301a900d63c1803487031e0c6f54377823a23221b5c513205a349c271436786a213bc1b3861e8523180414843699f960d121b3c7831882144c2e68d0885d70c4c0a6410d8c060432150c2570a0e0a84314418d86ae02a46a3818d08022fe20abc2eb0b56055a135c26b100104363c1836d02190d86253858086bf1e0c7dd4347805e11fa1a2c5130c4d0b1e26286011ff2) (q (ReplayFast.packedGroup 6 0x14c0318a6f0562002c19f8313139202745d6806b14c9018e026806302ce014c3058157067e01cc11a8251041a0c741ee8282863b273404e8bad00d6299a141ce5707de370a128c1ad0c16179c04c84c6846b014c474407380a6059c0318a8500e6083428a406b84a201aa106c4f90625055e0b3860b00160a0c0d640739502168c542405380e62404305806302ce12cc0398157067e13e4106804d0c1a246c11a853f05620c745d6809d145e2d0411083b903ce014a18ec31d116508d6106804d0c1a1d2435b89f311ae16ac5a08e4f15e6079c08a82f30a15055e005815680e712cc0b38063009a182c039890d046a0cfc485836307ba12846e143638b4e277a11ac00b0413168c48440738966018c106804d0c1a1d24362860b0906133c19f80731b26395c5d6809d07de08846e1840107ba079c5a0839e80e7182c267833f09a2120c29f84b302ce13e40b28063041a013430687530db61d3c39586ed0e921adc24e83dd0ada08242d188d314060ee40f383b307fa131c0398521046a0aac1bc837d06c62cfa24ec5a30939133e2678166893b169c504448389a212cc0b38063041a013430687490d6e182c24e833f0906364c5d6809d04aa08846d0840116a627d224ec00b0b461272268c4b302ce018c30584cf067e235c5a08bb503ce254c2ac8d930a8a10b62168400899f179c30583551ad6131a005c1ff001512ce62b816688e309dc13f8de5205d097e1e2855c82cf059c12f860b142e1154263428b8b4e26ea12fc60b098e059c12f8471080e0a2c0b3825f00c6013423885a50c160cfc72b845507de24946e183dd1241120e2d1895088e3235c45f8bc916821ddc0f3811505e6115e2d6892687731d2435b87471802297a12fc167077207fc1e0825f142d09ae2d289ca84bf097c1dc81ff0782059c22b826b0b4a2aba135c1ff0782018c0268559175a02dc2d2826b150e09544ee8ab704860f746d344578b4a07fc1e088f1063a22d212fc60b098e059c12f43c19fbe0cb41e0444587c6156212fc90d00c60834026860d0ea61b6c22a843306ba1db41bc825f117d10ce54d89da8783143417943b982ce06b4145c16700c60a2c4e3804d041a0afe30687490d8a0ad62d188bb16fa23e2145cbc902cf018c30582c102ce0a2c0fd827f052a132a0b3c60b098e059c20788e882cf182c15882b5067e018c106804d057e0ee40b381e70b46120c46941678c1a1d2436283c10eee168c47c816712110f0630685a505821d3c39588d50a7e0f0410482351e5609e4120873b0eda23121e0c56d07ba115452643b98b46228a15fc9530b52115449342b58c160a0e2638353197d07be19781ee80170ad409a800a848f091c10742658a860f020d3c083034d07d623882648177038405d40bd807e02f20e4c32d0391018e03185e70c16131c04c81f484df169c38b406380c610f20c8c2990b4602564518b371211018e30584c704d2018c278809506b23f2204ac09500c6038e2d185a71175025613480630c160cfc02688d70c262f243a4819d2126364c35b81e7016622fc5018c8112f6025453a40638c16131c12c85e704d2182c19f804d058217046d687eb0a7214bc22d819104de35546e480511a4636840718197180615e4042828300c63b446e142b5826a0ee210ec21d056a08d2051c0a3057d0a7e6eb8ddd07ee307209ec457082604f4222426984d20d4c14f426983ea0b6c1978607043e16d4674858104d210ca102c5a3176907d63608715041d040e0de84f51c5a040c07e418d87660632005c12f0016275410281f489370b5c1a544859e1a0e42241c4610d7a1d4c30884678be217b454044619db6280c53444479546140454f444394c6379413b440f8b462392052c357014a02c20e9c2c106a61e146f281f703a50936126823887d300841cb83d50b810e7e46b8a3b146227045be8a24873b0d44115826d03720e7a1c0c5570bb612d2106c5ed04190c36165823f047a018415385c0852f33e446f41ad835a273c2d189d2835b169c2d58a82809b01340d6830d052e101c48e41ad861a013414b81ac842b08542ac85dd02550a5e012829586a61e140fb82c11bca08de269827e841b17bc2f88a7a835b0c342c68025052a083402681ad046e110a14ac20d009a06b427b83c5052a1574094844684d72c3c1ce8a72841b0c34106858d0a09083622a8768809b0834026830d04d629242c48a47052e0a2c65f83e906090a5e1068a4b04d70834026838109f209ac1ab8296870309ac182820d056109ae106850b081e0e042f6826a881f08340ab4381841a0c3426e420d809a0c34012858f0b1a083446b8a2d14ba0e0427c8fc91de60a2c52089c5063a28d21c0c58f0b1a2974182858d081d08362c6858f009a0c341c084f9041a0d5c7e48b2f0b1a163c01284f906ae3f2454085f10c221d2435b849b0b1a163c0128a8105822d4c18a44438a46140c2d2839d93fe2aec18e8a988703083418683050b1a163c4a8420d835a0c342c6820d0be21414135c04d078a0a5408a8524841b16341ce41ad8b1a163c1868482809b083402681ad070209aa1f4c357149216241f48a4687030d5c27a82979f920ac2135c35707d20ac20d6c04d041a0c340d68ae50b120c1457140cf89d2033a10dc4b304ed06b6026820d061a133c2c482c104d60a2c0d6420d809a) (ReplayFast.packedGroup 6 0x157484982cb013a2eb4110806e8517136c45f4287874e07da13fc34703bd09a629783b706e218aa0ffc947080624a20fec441087e18b20fbc1d91d59054e0f182a080c70454031815281ef03dc22e400d84d2003202ec0591ad90036677805d03ee003202ec32f052a003600681ff00b901be7968238801b003402ec05d00dd003600683c10525074e14c905d050d003600681d303ef07f417b41d380ba33bc500418397221034725400d830607f40e9818303ee0d4c00682fc84d73d04060400d858200320fec785013a0a320e9c183065e074a071c22102b2038a0f7c5a512b506de0db83f916ed060e19d81ee801b00340c1827e83df01745004131971a0e9c2a441299bee39dc3144071921e23fc1ae88ea80bb0174038828a80bb04c402e81ff05160cbc1e0845504d501760988e0b05160b6c09885e90c060e9c0ff832f05f601741e785e900ba04a424785e102fe0f8a098c26905160b6c17889fd06120c74098802b005a152434b413185f213dc30482db0bd207f40988129009e3c0c0f783bf1c7610aa0f7c1ef006907f60fa81fc863b27f422a82f104d507f62f482fb08fe07f2184c9fd08aa10ba111c2230b810bfe01683d31cd10bc6076832f00110ba6275829085bf2bdc570840315dd0afe0b68302856b0e5c11c4283850622a2155c45b00a10a665fa903308bd09be5dc826f1a9909de2d18b2a81d303a413b428b81da002210ec4e1043a139a141c94f0356243a137c3f71a9d03be077827e84d7130463884c8841b08344ad424992b6169449442378b462552076c34d0bd208dc6b580ed046e0cdc17c90730991038607080bc81db08dc19b80ed0492410c1ce4249846e0cdc076813b073908de1a6833705960e542f4823680632f34018841682d712547904169836e2ddc1fb816b000209240b48ca8849332dc1fb8cb8848300c41e940ed866e03b2104c3db090903b6124834d048208240768d1081eb03d47ff4241848209241a68cbe84830904263425184a2158c2b28dc484a336042b08d8684930d3412882491a220cdc75e82fe84a30d3412482311baa39fa124c4c5067209066339073061906fe0df83d4846f14dc77c40f5a08603d211ac3f71b1d08762108b4a8387031c0e1420d8b4e2302104c05100fa04c417f4203a00e40945c841e989d20daa0cdc3e307461a5a0a9c2f3065a0f1427b8dd1158a015c0a98ec11e050636018815c82cf180c1a241358bda17bc565412f8bde15a2096c6030c5504ae160821f046d038e1538628814b325c2968115031901ce04680890cc609ea035c0a51c6d018e1e2833280a7168c538400b825a049c1f14009801623a4004805308aa002c1354053843a182c029800f0016038c11a400980e60874029800f001601ac026860b01c60cfc0e2820d0012168c03140e383f6103a04dc5ed11cd01ae03580738016026a035c00b00a6182c0cd840e801701342f8806b0c1a1d1c35f87490df61b14029849902ce080c0718073001612c470583b308aa122421989f705ae0d7417888850a5a3654184407380a612dc005c05300d6002c071804d0be218343a986db0ea21c8c14c888506f60d6c4c281e9154d002e101826902ce01342f8806b0c1a1d243948053001601cc0ff812a80e701ac0b38bc880170134236800b12a601cc1d98135025e002c1aa89fd146e0efc16f81e70aa614f4234420382ce01342f8806b0c1a1d4c36d87490d8a1adc46b82d305d2243445f832111f9059e10e8053001e01342f8806b0c1a1d2435b860b11ae280c0f3823481c72434035c06b01c609a414a81670c16169c2d282931169059e0ff83c109b501ae1018167009a182c19f80e300d6424c0f38383048101ae071820302ce0824305833f00a601341208bad0c160cfc2f8860d0e921adc6c984b7038a35540358a0303ce10b2104c167009a17c430687490d6e038c104909303ce280c1454209809a038c1018167175a182c19f85f10c1a1d2435b809d04420824120c13704de335a104cd930802079c50188c682cf038c029860b03f600240b3420381c6080c0ff800b025715642ee812a8407182c02980e303362eb412a804d067e3684115859d1b8e023c5a88809079210642938034833707ec004820302cf003c10640e381c6066c0fb82091bda1d4c36d87490d8a014c0078b6702cd066e2d18ded0e921adc0cd8481048224bc72788d28483066c026860b067e12045a68099099108361608442833708340cd8ded0e921b1410e82b48337066c10ec269052908562d28a96841b08340cd804d0be20afa106c04d0be218343a986db0e921adc10687a70b46294c5018e4f03ce0454497840515f10836029804d0be218343a986db0e921adc305833f042a09042d1848711a611b42f3800f1406393c0f38115014601ec25b807d012a0df410682ab0c0a087431d827684830854029804d04a20904029860508da179c305833f0582328c124863a8483168c007860b067e17c430687490d8a0b041068ca303ce09046718de7146509462d18486842b01342f8860d0e921adc10a8053001e182c11ac2c1099609fa10ac1e70b46118451f420d858211c2101c203042904ae1aa8fc9025613ec71b41678b4623e20abc5a71155014e029843c8137169c456407381360d02035cb97111d018e04a8d5480a7059c27c804d0c16)))) (q (q (ReplayFast.packedGroup 6 0x6a201ec091172a00dc15484550bca024425d84a100b212f401e822f1c5e01dc30a800d20b20f3a03bc253006e0aa422a8091097614e42f285211ff6353c5fe814b007633fc3f58633057e31fa02cc22f08aa00340ad403d812212ec25080370552115411785e5097a33541e7800d172a185482c403788aa08bc04884bb097a38bc01b8b95029500de03b822f012212f422a85e50bba17547c280591c5e150c76e8541097602dc2aa85450c16094c29785390a4203fc01b8001007a03145c38b73093e047c2b2856116f203645c5411f96362c642018afc818b152c1c5403d8a422e0c65c8c9b198200f407d40378a4214e422a852f04a6024425d85450a8208bc2aa80b70baa150c25e8edd0bca17747c2803700b201dc07f8e2f0c16152c06240d9854e2e5411040c5872a03ec06280d907ba255c4a18403124903665b68bbd173e2f2c0b681930e720964130825517d5031606280d907f2047c01e82bf18c500f601e816502c206da08fcc4502da0d0c7638d0d0d1e06c207dc915123a100c48840d9818a036408f80fb071633c208fc38b1ac503ee0438431093e068469f8ef71dfe0a04323864f0cda1c6c07d859106023d5c1108d4281b3317c08f8c5a818b031406f80d918be047e24f8c3e81ff0e5408f89bd01fe35a46488d15029235da07fc0dd01fe127c6468d651aea05260b6803c81ff311c6798cf502da2cfa03bc09109761754006822f097a11542f285dd1f0a016401b8e2f0a863b742a080b717ea182c129852f0a72152c2908c5d01fe01dc6708de11ace376c6478d1301ba091a07fc4bb029101de62e824900ee05940b583f91ac2336c0b68c8880ef0a5c1fc807701fe165214bcd610606342a124cc5d177e306c5c28c1316de2e840cb8247893e0eca117c0910a5e17942ab85d51cbe14d43a1837f172a03020ffc3f907f6373a0b5c13706ee00041178b84812311540488248829b26e44d884031345032e0ff895a8123115400281fb08aa14bc22980910012180c313845b02fe0f52048c45b0a5e32d42058f75098a053422a80050bca013428f8b0b0a5e32d41238dbf0a7232fc065845308b60f6c1f0862d0baa407c2ab816b0556024463b8c6b188e1b74641409181220e2414b42ab997a024400042a99b821562129c2ab066909460028a0081b7094406d422385960e4c2e082a90c4603c41f242078c4e02bc2eb8252839f1444228415791ae073c46b83af02ad029623180a4806700cc00f8206835317e465290931cbe06a402f8f4a80c3018415382228773144c1a282a90c550ed60068132872b31a449b410182020e521d9c16d1d1236d204bc6490caa025a1c6c5f706e618a218ace950719048e0918d79006906d618a81b519450dde1bb891282330e6c08c8628875f3a0418243a786623ffa1cfc5130b9a0d1431582a9076d0e7600688d6872b12546f8438789160f4a1c2c45106410ab61c289eb055a2ba4182838513d62bac1568ae90bca38042d28ade870b169c575430b867a03d20aac30b067d03ee07d8154870717542ee8e351c650df62f081d9021e0f9a073c0e716e109ae2fb826a80bb017c02e424184820fd41fd8bbc86f7031c1b94379868e07621b8c905127109066ad83f91775006e00d824086d70ebc20843638536392a1aac25f00090d4e34984c485bb00bc00d820684370d3c1c382dd04350d36276899a8683178c70043118a220b2c1b6831119690cee1ab8c0a863f129418f4339804607d219bc2e302020c9a0f1c1e301d10b261da836d05920f52193c21f064d09a6301826885ff006417f416f811a05ba17dc209001102fe28d8ecc815f02fc0578e508413028c7e9876901460b2c213836f06ca0d7c10440a3801211ac00685a305f62ed405184f70bce387a051c6130e922ed446b82fb0d6e028c19b8ee31c9d028e37d86b720860d3c17d898513523b6c0f38551014638c413689ac866f0d3c5ad810b14f10cbe02d8f4302650ca65c68f7886430c4c00282fb12450c4e00282fb08e90c26007835885f716a417d42fda086083a17dc5a3124d0bde1cd83848533022c21c4295831a2d2a145cd29031d096e5c0862684130d940de835108b60822129c36509ea096c06a41d388de0a540e982fc82f30aa41c8408f8116023c271414186a2416a037c3bb0a3901ae160824c800b0a640028c5700d5001614c8309000a156c0bf800a800b0c2417d82990ab20f2c037860b05ee1444129804d02fe111409384c7045605041f98179000a0a2a184c55d061201341d986350c250c26037860305f60a6430581af16a234ec25f42fb853201bc28884f50626180c0bf81f085330c24037804d0c261d4c36d87510e46180c17d83210652169c14c432180de0c2402686130ea61b6c3a887230c060bec2d68299860a279c197829886130c2417d800d0bca0c847fe432f88f227ea194c7530db61d443918b07157a11e44d04321860a0d6218ec4650c710c26182800d009a27dc4df82f10532169c5c7400b8bb6002c4ea419b87960f0c0cd40af815e040a05fc1bd09ea0d4405f42fb85960bea17ec29506650bee03782fd05f632d41b6853307250bf6198806e85f71ebc6c84103837a13d4081840885f313a419442f789f23f22178c11d19861fbc306420988a6082214cc95f12c50a56011813c85272ccc7c8406f8012) (q (ReplayFast.packedGroup 6 0x12dc00f81550c02003400785e7005600742ee8121001e003425b801f02aa00ac00e8283038a00ec038801f001e179c6a5837b1eda02b201dc2d1030225d44be8993130e0d7431f8d4b03ce0abc13e402b838a00b4044802b03021f6a00ec5e708da2ce481484b7003e1804006800f041e3db414181c502aa003c0188d5105be05341828131027e00740c083ab007500ae0158029029500d60aa81c50012032c1418d50803f315c01a801f008a12e402d860908da179c02e869703b207dc1438b55075a12dc03c806b01e20142035c499038a01ac6aa8c031b86371c0378dbc80f301742f3846d0c12016c022801f006a12e414384b70d2e07dc1d681d916aa08c40e28499045a01ac0c88d671782357c6b280e11a9101ae0e280250506046c158405d806a03b400f804500b6182423685e70d2e0a1c09f801f001e1d7c0354035803e07e4007810b08da016c2f3900d0c12007c022800f096e0f4401a849700ba07741da904318d9017602284b70972049c03c8191161a2c14012878a806b13e400f84ad001e007c236805b0bce403410f860903b201f4116904f01ca017401a407d80b60c9c2558ce880d70e9c19882bd01ce0c5200fc01f001e04aa02ec609028a3c6c195401f813e11b400f807b00f9007e007805b013e12dc022860908da179c02e89d50d2e007400f8dd90c7603a202ec045001e2e3402e806a813f003c2f384930c3d01be06f80bc808b07ec007904b008a05140cd855c808b016c34b8545008a3c6c1444045801e016c34b81fb0eae0f2c0228383049900762a481f7003a078a02dc5dd00de1d9425c8c5700b501f6007806b85820114126405b80d60b6c17182e102660bbc02d8321161901ae03784b705c2003c23689d50ebe01ac25680b080d735b4795806a80df0b8c066808903360b6c08482e3019a022425b80a705c200d41df83bb0bba182403e84eb08ee01bc04f8d8880fb03bc007807d02ca13e40c44165842e033625b82e1014e0b6c00784951ada059483d81f5074603348274165801e0b846b680b1858202c2053c2e1001e017202dc00f08da029c03d805b1ad903be00785e71ffa03bc62b81c481df003c085833118ae070c146821b178902c6108827a80ab015400780b080fb0b8c72840459e5603bc03e403b9e5609ba000c045007600020a5c035198e04ca03cc331066d01a6301822b00d2083c1f980490b8201e42ab855d00ee17740a28167064901e6034822b07e6052c075816b02ca2e54301807903360b8c18d825082d7180c00781cb1f9207cc15080e482cf18941c04165839e01a6034832d00f32e54264402180420224046808b00f221c43f1406980d205fa055c36d06620c8a02bc0eb00ae2dc40558429133505866818e1482bb0a741b1415b8bee108a0abc88d116206ac45c40c5818a23e447e80db0b4e22ba0aac00d067d026604c80c511f1052e115851101a905260128612813302641d788af0b4e23f204cc8ff11e200142d681fb115d00f601e84550f1100f625e85e301320b9c22a85350079047e48e82b101b6101a08dc241029103fe0e38e4e80830e941c3403b80760102001c0eb000502fe27680be80df023c03740fb83f60ebc00240db9c561a342838288819f38ac1d78f5908823a7c01f8f1b2031029608b88f681231bec38580a480cb03c4048404987da38247eb403f869e0b1412240238a2633a4011402796d60fd45b640239882144c01185f71e2a07c2011c00d01b60124011803f1882144c07d8603004e09a403283b9019e035407880ff098a179c237817d04660ccc225837d02aa0c6207fcc410c060ee413480cf004e012401184e905220be40dd861b063d03ee011851309d20b1c1198a450665036e024803f1882144c2748b9102ce3afc1a2862d001a175c26f83a9067e03ec06d800912b103ee79182a507e203c40f640498a2613a421d844106d1008e22a804900460d1422080fb03d1008e28984e90bae137c0068023169503ee1dc8298809313a402485d7205a05dc3d1404987720d142208049053240b2024c5d1009205dc82d4049868a110422a81e8808301040248b6a807f116c22a8037001a0d9c0e980ff01f6102c28987431eea131201cc039007e321a07fc0fb0a2613a406980c90876113c2208207033103ee28984e901f60d9c07f84df08760d9c620811f023505266b28d5f07ee2f0208fc4e9073e387a08dc4e90a2603ec07f84df031a104a07fc47d02b903ee1a7851309d240b4271825b08f637cc08d40d988360c4a062c5a311f902de006807591ae055c2d288ca80b31334465403d807a2d0c01b83cd0562116c22985390a5e33a402c86270b7604dc0af83d500ea0224010858b0ee205a467087c30f9e100c3eb40598bee1804262403d88a6144c0f482951f1900de01b84e908aa016401e879481233cb4028855c807b202401e40778aba155c2a1850e80b311bc7f1403d88aa2d2a01bc091006e156402c803d00c32e54030403d812208bc12984bb08aa2fd405b805900ee00f415683f9072a24ec2b28bda816f00f422a809100b2036422a820a80ef00f401b82a908aa08bc5fa8091097614bc2f28059097a02dc03b80d901f603146f040d987ba0c1a062c49f1a2502de71784bb02963fec2fe830e80ef24f42d2892080b3115402c403d8122115401e8059897a) (ReplayFast.packedGroup 6 0x364406b8cc519ee0bac03d81c5023e046c0ab819706e2004c5d289bd013e33f401c803500060f646464085845a213a013c001001a0d62009c027086a0fe41fa8bd717d215940094027810a021c12e802707f63212043cdaf07f62fda042cbeb07f6368a03dc1c5023e0a7c08d815700f63694645825d1b6501ee1fc83f5181901de000800d021607241ac40678bee000430180090baa39745004001800218042fb8005806e131a000c001078a3f4c01b800d000a01a425c828f0276020c107826d059e03c45d687ab03ce005402680750132045c2f8809a800b00dc04340019fa60004275833308de1134404813d194a0ba401b8e5d098e175430b4001994a00dc0418085012e01a409d826d08a200042ae80f10009000601b80831fce16e404b80690276114474f809708da125c30e84b9006e3f4c0418fe70b7221543c38069027609b422882cf01ae057c6528375072240e43128d930092157403b8231044a02cc07c850b023605a4000804d1182261c0a689b9048607fc5f64001853e065c04f807b000234e46078db11e663362000c00100cd01ee66f8c171e1234f2033c06707ee10d41cc8bef03d6074403d409f9b1608d45ef4097806e0214043c617098d001630b8005061902162ea85568107034c1b785bb19d9020654982f112fd01fe43687ec80fb0f5c7ac4003800602ea03dc0031d1901e6263801f099101c628b811880df319c11485b519d20d842fb843680d718ec1a3825680c711746c487d280bb14bc674405b928a168c4a040578b760adc2e040218662008202aca0b0b4e2c92022c60f0e921adc02a82ed00c6011202ac60f0e921adc76d898316b62a72022c04d0c1e1d2435b8edb154a169454a403f818e03241d0403b81e6179c0ee4035812e0d0a017c51b057500ae0528074802b256c11b820d006e07bc4948015099100160fd82f5022a079c500804d17e226fa001c02b00060dd4004807f0106021400680350e921b14002835b007616941a481cf1055001600287a9006a1d2439886c5001a00ac0018375001200ec2468087010a015a002c07f041d000e015803f00060134002805510c2206a002c02b007e00bc10481c10089000e015804d005e00ac07d80051fce020404280030366075463b4003805e3f9c2208bad005603ec0018087010a099420c82551b550016015808701020134002855d083e3664647404596ba1ea2001c055005e01142f281410056021c040808501f62eb402d825518ee000c6d5405b809a00aa022c02b005e082401f804480ab00ac012803f005e070466587a8808b37b440d403f805e00fc3a486c5001a011436285a30075011630c8810807f1d2401f8055049e011202ac00d00a9015e29f85a080ab1d24362858700e9014601b80ce808b01443f0403f8d8a1adc0418085001a00fc2c3849b0ff100fe006802b010e02143fd88191406079c2ae809d009a00140f2841f1b5500ee46b8587106d00be01a802f0e9100d60158031809a184a017c6c5001a00ea015c02b005e021c01a800d008a015c25c80310f9a1f443dc87c900aa378a018c045001a00d4018807500b6218c4208fbd0d023b0c01f405b80621dfc022802b0f3e020c0438fbd03561a043438e470db2339426a4057801a01d401a805700ba1e3202bc035005e020c04387cd0f8a3edc02ac7110d96161c3de4045805612f40158083010e01143408e471d8601547db84d708ca12ec4294055801a00d401f880a808b0034017876700ae1e3201dc7fd0b0e209201ac0c5005e1d9c01a80230f3d00d601a802b010602147de86811d860d241ad8fbd0d121c9c0ca8742806b00c43bf402b805e1f640188845005621d47de86811d8600ec41d402f805e20ec018802f108a003440b80350fea020c042858700aa0784362811503ce1b5420288510b4a222201ac035005f00bc02240518b4e20da017c08701020214028833b005e016c63a81a71e2a058a02dccc9067601442f1805b044e17dc1a0901306d5016e017833b100e2e42017c33b00a20d0420a85f7010e02040428c75034e394401782a080a30d5c2f1905b001a02a40288c5700d6016c2d4884c80b7020c043805b1f6d01ae2d4884a80b7016c2d4880280b71c4436585870b5220aa028c00d0106021c028883310ce20442c386c918ae1c3c7db885680a301440548e2b0bee020c0438085199e0a84697405182f6068a018c03100b6014202ecb3d0f2d016e25e878d01da016c3b38351020d016e02b86851c7e1bf403a811d0e81015e041808102e601d2028c031005700ac01b887c8077161c01d40318f3e00c43da800d01061e5c02b878d09721e4c08f84650a023bb438687051cca014202bc075010e020c7db87110d96161c3bc40559fba161a01fc587105d00c601f803080a30ffc3d4403f807e014402a834d0089015618589fc80a301141a682c51eb238ac6e6824b0a0e015c0b840458ed6169c3d6403f86a2302a018c0310fb213bc44485a31d9221f2018c0310077003440b403180621fd401ac5a7111100c601880b910b500c6041808102e61a047618587107500ae2d18888804303d4165836d00420c4200ec4b9003e00740158008803b315c00e802b801e042c25b860108da179c0a9803e803b003c00e889d02bd007625b801f0c0211b4814801d00aa01ec0188034803b))) (q (ReplayFast.packedGroup 6 0x17606a839b19f500b625d84bd1e56004e01185f700ba2e5411c802d0025016e0168e4c80b300b40354057805a041202ac02d02e9014e016837880a300b47ae404d805a054a024c02d03ed011e01682b2808b00b42544043805a1faa01fc02d03bd00e60168f4e806f00b42f0402f805a3802004c02f006e002400280350072315c02a4039806e00240028c57006a16ac50785a3141500de023800904ee2c9c7408a108013002405a8036801311540044037801200dc4a04009801200be001805a801300bc01c8ad1005e003451e898d16b6240c0048acf009a16942d385a315722784566801f033a0d5409a81e7008900e601c8b23005e009c1424039807200fc55285a7060a275a01fc039154a168c5514039801a00fc4b78a59005e00e4004403f85aa00fc0f38edb0d761c8c02189b1035618fc1ad835d14fe3ecc09640439db61af43a9802f0292002201fc0150642010c01f80048087010c01c80430f9e073a01fc04d189a0bca017c02f00020052017cb95005e00fc021c0a3128100fe01786d3164e1b4c13b402f80021b4c0288a10805b178c2f38005002900a62d1839c800b001400c402186ae34b41f240058042001410284728043008430580788043008400bc0190052144400b8f7f006e008c006835700e60e82014c02908aa05fa015c4f305fd008600c800d006e115401040298a221122010cb450642079c0a487490d6e00940334017802e180c00cc0010011005e2fb8014802709fc07140078bbe3e5477e8da88003001c07d8007006e001c0008768800f00644fe8013000e006400b813b0106114200cc007002e082400c800d005200ac1b787b7004206e481183db024a0bda010c7b706de008406a802d04e100ae026862b09fe420c4a440298032005c003800d009a17ac30687490c0200a41048351002600ac0f382bd02de00bc1ad81fd04ea0f54676402f92921b14503844700b23d7c7a9402b8c1a1d2435b802b140e111c76d8058805b0dbc3db8e931a560f6a014c0170412001c00c84fb18ae02a402680130c261d243a88723005a14ac0d28028805b2c74048892c80530d4414580fc80430d440458089208e062a003c019000e0d94009852f007e00843db83e08043006427a83510f45001e00c8013000e040c07580ae800f00640de8021005218b428b800680530d941b783b6804306f41a8802106ca0eda00bc1490ea21c8c65a84ff00320db41a8824f066204341c7801705b201fa010c29d02f1006600c834f001a01cc1628f5900ae1104010901907b6114422d832104222d62010c01900ae00341a7807300f9006600c8021027600a428b80490b760d7a014c0210276006401481bf0b82408c31640298032008409d802f005a182c00684550642114c22d832900520f840b085d706a500be22d826c8053088c1864019859600b402680130042082400684670c1618343a486b71292132426385e708da180450384ff0c4e18ac220835b08160064078802903ce08e40ef8158805b00bc02182c9008600bc0368111005a0fac055404985761702017c02f00870bf409d820e805f004c65a836d033e388405540199456295c4b88a3305ae054476a4013801a004c00c8043192a02e401786210b7608ec1c2402f8032010c64a802f0b81010e00c851900463e6a014cedb168229a2003c351000e0e3c02182ba803300a400c8049196a0824009804d0642079c6718053150501262768e1f011e0122014c019196a0824009800d102600a42768e1f009317442e680bf09c218ac31383db0586402c0da8744805332d41048013001a293a00cc01313fa32d40068013003237f405f84ef06a204ec02689c3035a1e8c43983e1022a06e4050818e8033004c4fe8029003216bc316862708b2175c05f840a8053003465a801302fa01344e181ad12c20a4c4cf401999d213b465a8209002600340a78f9700321804653401988ce013430687490d8a270c0d68ce305a60ac400c85a704c60d2c5554019943628240978a188027008c3b480fb0001000e0068061006e2e5436980db0006012428c8019083a004a00cc019005204e469b80750f1e1dd43cc877101fd01260248037001a0b2c16682b9172a018425c85fb19d608b413990930aba176c2a18f83096a04047cc821d20760194034818506123fd421284fc80d300dc0248061097233ac11680db1b321572032cd531ee1018606d803700d101260328061175a17045ca863d047201241328ce91f05012610085c1088201dc652804880ef034425c8f4a80d3000c2604061972a160c0308615067a0302030c23d00c208fa033cedb05da061c2d2808080171edc64f800a8073180c0128146806b315c001402781f60014004401389b6115c45f400b8f6e03541ea85c1053618a2002cb95006e01a42618003806e000c03b822b000a030c22e40058002000c107803700d2027425c8005059a03c40aa81ec800b08ac06a4003800a000401b80030016157424a8d3707be16e41f98003006e0004005855d092a34dc1ef85b90ab2151472b8077193a0f2c27c81231b2203c467b811302b5002e27c80671cae213c03b8001006e002c1e58495063634dc04e850f07be0f5c0878316801700dc2ab800b018608b46c84003909e024c1018077000200dc0138ff5113a1244249855d1b7e01841188b0b010a) (q (ReplayFast.packedGroup 5 0xe00580010bee0024006822b001e000c25180c0801f01541f640038456000400980070bee000c002800d0022003c03983971fea107427e804d013a0082008c0010bee002c006826b096a00240088003002e00540ae85bf0719005600a8238802f0114019804905ba0b9200ac58b083a3f92009c00109720004003800519ee002c04e837280171b4c00040078002002c001800713f9004601f80e28017000400184ed002211641ea83df0001001e003805b000213b44cd800d005e0c2422c85f70006002400284c108de011c00584e0800f00140038013000217dc0d7800900c603dc6ec80c301d6008407282910981001e00085f7000600240068c5708de13ac02383b109c2001c2254013800217dc0d78ee702520a840eb808d00ba03c415a4009801201bc0004011992a0bfa004c5b50b8100160098001802a001400e832104be005c000801f038a002404a8005003a0c8400683390032009418080d90902182c00d80231f06157c10f8d451a82357c0e68213098e129c02586990d3a12642578d690dbe386c67980dd077a00440a140238036005c000801f038a002404a801d0642047c305811b009e1df200dc005002e007419083c70002007c0e28009012a00c43a887230032009400d8d411e06318429582671425007600e801f801a006c00b80010a12001200ec019003a006c00b800d065e007c006801d00363de417081db00be01042178609006d007e00e8005003e1d7c217401f803627f200ec001004d006e00e832103f600640a4874900121adc0f380b71db6006a00ec0190c16115403c4017802e007c00489530b4e007c0048005085e007445d401f806a001200dc2151555002617d800d001205243a481e70b461adc30588d71db60262004c32105f60814004801f00090026004860b0046131a004c02905f605243a486b70e8e00240158edb005a153400d402d805a0bec102801f043100b617d81490e92002437d811f1a020a8a015c2fb0b4620e40e7401b8bde0c72009c023005612ec25e800d11023844027801b0bee14bc3158b910b7e000c6748b95109e015c38a803b002500ae5ca85f70a5e2e44220802b01820d941f080eb1c5900ae00d85f7001a185c1ac8042803700b400d8231109d006e01681fb097a003401685390a6a00e402c8023097617dc029803d001a0f3400d8051005609a4172405986ae37e201ec25900b2003425e892f007a01d202cc4bd001a04dc25d852f00b2047c0308b8919b20fdc66f40618a5e2e44220845b07d101666748202805b00b429785bf172100b601685f704f212ec0308071097a3c54011805880c303c425d84bd0025) (ReplayFast.packedGroup 0 0xc5ca80008007001400080070016000c0c185b902b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23801 : (runProg 6 (evenMask 217) (s23801,get4 s23801 0) p23801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h93 h100 h104 h108 h116 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s23801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4266 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z906 84),(R Z5264 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R Z6845 u28 28),Z1871,Z1871⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4694 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5494,Z1129,Z1129⟩,⟨Z2136,(R (R Z6999 u28 28) u116 116),Z2136,Z2136⟩,Z3451⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5728 u117 117),Z1341,Z1341⟩,⟨Z2402,(R Z7254 u28 28),Z2402,Z2402⟩,Z3715⟩,⟨⟨Z695,(R Z4969 u93 93),Z695,Z695⟩,⟨Z1635,Z6740,Z1635,Z1635⟩,⟨(R Z2662 u116 116),(R Z7590 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4356 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨(R u104 Z1952 104),Z6884,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u127 Z3254 127)⟩,⟨⟨Z288,(R (R Z4744 u12 12) u76 76),Z288,Z288⟩,⟨(R u71 Z1169 71),(R Z5559 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u44 44),Z7054,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3506⟩,⟨⟨(R Z462 u12 12),(R (R Z4850 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,(R Z5819 u117 117),Z1388,Z1388⟩,⟨Z2454,Z7308,Z2454,Z2454⟩,Z3760⟩,⟨⟨(R u7 Z723 7),(R Z5008 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),Z6758,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2745 u61 61),(R (R Z7650 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4439,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z5347,Z1023,Z1023⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6905,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3337⟩,⟨⟨(R u7 Z317 7),(R (R Z4782 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5609,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7088,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3579⟩,⟨⟨(R Z515 u12 12),(R (R Z4877 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,Z6202,Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R Z7409 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3840⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5199,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1744,(R Z6791 u116 116),Z1744,Z1744⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7751 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨Z88,Z4602,Z88,Z88⟩,⟨Z1082,Z5406,Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z6944 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386⟩,⟨⟨(R u7 Z340 7),(R (R Z4803 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5661 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u125 125),(R Z7161 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3642⟩,⟨⟨(R Z650 u93 93),Z4931,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1556,Z6718,Z1556,Z1556⟩,⟨Z2619,Z7468,Z2619,Z2619⟩,Z3966⟩,⟨⟨(R u65 Z853 65),Z5239,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,Z6817,Z1788,Z1788⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7840 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4282,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5279,Z917,Z917⟩,⟨Z1894,Z6850,Z1894,Z1894⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5513 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7016,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3458⟩,⟨⟨(R u65 Z424 65),(R (R Z4832 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),Z5738,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2425 u63 63),(R Z7270 u116 116),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3733⟩,⟨⟨Z701,Z4980,Z701,Z701⟩,⟨Z1644,(R Z6746 u116 116),Z1644,Z1644⟩,⟨Z2668,Z7605,Z2668,Z2668⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4376 u93 93) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1001 84),Z5320,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1965 104),Z6888,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z293,(R (R Z4749 u12 12) u76 76),Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z5572 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2221 108),Z7060,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3524⟩,⟨⟨Z476,(R (R Z4857 u12 12) u76 76),Z476,Z476⟩,⟨Z1392,(R Z5828 u117 117),Z1392,Z1392⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z7332,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3776⟩,⟨⟨Z773,(R Z5017 u117 117),Z773,Z773⟩,⟨(R u65 Z1698 65),Z6764,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7672,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4494 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R Z5358 u100 100),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z6920,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z5615,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z7107,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3595⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z4883 u12 12) u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6422,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R Z7442 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3859⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R Z5210 u100 100),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1757,(R Z6796 u28 28),Z1757,Z1757⟩,⟨(R u57 Z2947 57),(R (R Z7766 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4087⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4630,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,(R Z5425 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2100 57),Z6964,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3415⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5674 u100 100),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),Z7176,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3649⟩,⟨⟨Z654,(R Z4940 u100 100),Z654,Z654⟩,⟨(R Z1578 u63 63),Z6722,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2634,(R Z7486 u116 116),Z2634,Z2634⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z873,(R Z5248 u100 100),Z873,Z873⟩,⟨Z1805,Z6821,Z1805,Z1805⟩,(R u126 (R u121 Z2998 121) 126),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z5290,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,Z6862,Z1919,Z1919⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z247,(R (R Z4736 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1146 7),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2173 108),(R Z7034 u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3472⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1372,(R Z5748 u117 117),Z1372,Z1372⟩,⟨Z2429,Z7277,Z2429,Z2429⟩,Z3741⟩,⟨⟨(R u7 Z707 7),Z4985,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u128 128),Z6750,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2688 u20 20) u56 56),Z7617,(R (R Z2688 u20 20) u56 56),(R (R Z2688 u20 20) u56 56)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4396 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1010 84),(R Z5331 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),Z6892,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3318⟩,⟨⟨Z297,(R (R Z4771 u12 12) u76 76),Z297,Z297⟩,⟨(R Z1206 u56 56),(R Z5588 u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2226,(R Z7066 u116 116),Z2226,Z2226⟩,Z3548⟩,⟨⟨Z486,(R (R Z4863 u12 12) u76 76),Z486,Z486⟩,⟨(R u84 Z1425 84),(R Z5858 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2487 108),(R Z7355 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3803⟩,⟨⟨(R Z780 u12 12),Z5034,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),Z6772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2848 u56 56),(R Z7710 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4547,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1072 u117 117),(R Z5369 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z6925,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3359⟩,⟨⟨(R u71 Z329 71),(R (R Z4792 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5630,Z1235,Z1235⟩,⟨(R (R Z2316 u46 46) u61 61),Z7119,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613⟩,⟨⟨Z609,(R (R Z4889 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 Z1542 126),Z6618,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u54 Z2579 54),(R Z7447 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3863⟩,⟨⟨(R u1 Z823 1),Z5217,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),Z6807,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2952 121),Z7800,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4095⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1110,Z5458,Z1110,Z1110⟩,⟨(R u121 Z2117 121),Z6973,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3425⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1325,(R (R Z5689 u100 100) u117 117),Z1325,Z1325⟩,⟨(R u126 Z2386 126),Z7195,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4946,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u127 Z1597 127),(R Z6729 u116 116),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2652,(R Z7520 u116 116),Z2652,Z2652⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),(R Z5253 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1816 u100 100),(R Z6829 u28 28),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u57 Z3022 57),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4315 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z945 84),Z5298,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1923 u117 117),Z6868,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u126 Z3205 126)⟩,⟨⟨Z269,(R (R Z4740 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z5537 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2189,Z7044,Z2189,Z2189⟩,Z3500⟩,⟨⟨Z450,(R (R (R Z4843 u12 12) u76 76) u100 100),Z450,Z450⟩,⟨Z1378,Z5791,Z1378,Z1378⟩,⟨(R u127 Z2439 127),(R Z7297 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3754⟩,⟨⟨(R u7 Z716 7),(R Z4995 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z6754 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u54 Z2725 54),Z7637,(R u54 Z2725 54),(R u54 Z2725 54)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4408 u93 93) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5338 u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),Z6898,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3323⟩,⟨⟨(R u7 Z306 7),(R (R Z4777 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5600,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u108 Z2271 108),Z7075,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3566⟩,⟨⟨(R Z490 u76 76),(R (R Z4869 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1433,Z6002,Z1433,Z1433⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7375 u116 116),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3825⟩,⟨⟨Z798,(R Z5052 u117 117),Z798,Z798⟩,⟨Z1723,(R Z6783 u28 28),Z1723,Z1723⟩,⟨(R u127 (R u120 Z2859 120) 127),(R (R Z7739 u28 28) u116 116),(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4576 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z5395,Z1076,Z1076⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6938,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3376⟩,⟨⟨(R u7 Z335 7),(R (R Z4797 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),Z5641,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2323,(R Z7150 u116 116),Z2323,Z2323⟩,Z3618⟩,⟨⟨Z625,(R (R Z4896 u12 12) u76 76),Z625,Z625⟩,⟨(R Z1547 u93 93),Z6714,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7459 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R Z5230 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z6811,Z1770,Z1770⟩,⟨(R u121 Z2957 121),(R Z7817 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4115⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4676,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1125 u118 118),(R Z5469 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2125 121),Z6981,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3443⟩,⟨⟨Z387,(R (R (R Z4820 u12 12) u76 76) u93 93),Z387,Z387⟩,⟨Z1337,Z5711,Z1337,Z1337⟩,⟨(R u126 Z2393 126),Z7227,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨Z686,Z4961,Z686,Z686⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6735,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2658,Z7567,Z2658,Z2658⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R u84 Z902 84),Z5260,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,(R Z6837 u116 116),Z1828,Z1828⟩,(R u121 Z3046 121),Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4271,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,Z5266,Z908,Z908⟩,⟨Z1879,(R (R Z6846 u28 28) u116 116),Z1879,Z1879⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4696 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5495 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z7007 u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3452⟩,⟨⟨(R u65 Z418 65),(R (R Z4828 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5730,Z1355,Z1355⟩,⟨Z2403,(R (R Z7255 u28 28) u116 116),Z2403,Z2403⟩,Z3716⟩,⟨⟨Z696,(R Z4971 u93 93),Z696,Z696⟩,⟨Z1637,Z6741,Z1637,Z1637⟩,⟨(R Z2663 u116 116),(R Z7594 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4364,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z997 84),Z5314,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1954 104),Z6885,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u127 Z3255 127)⟩,⟨⟨Z289,(R (R Z4745 u12 12) u76 76),Z289,Z289⟩,⟨(R u71 Z1171 71),(R Z5560 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2216 108),Z7056,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3517⟩,⟨⟨(R Z463 u12 12),(R (R Z4853 u12 12) u76 76),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z7313,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,Z3762⟩,⟨⟨(R u7 Z725 7),Z5010,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),Z6761,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z7660,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,Z5350,Z1032,Z1032⟩,⟨(R u71 Z2016 71),(R Z6907 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3339⟩,⟨⟨(R u71 Z318 71),(R (R Z4784 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5610,Z1222,Z1222⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7095,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3589⟩,⟨⟨Z519,(R (R Z4878 u12 12) u76 76),Z519,Z519⟩,⟨Z1464,Z6206,Z1464,Z1464⟩,⟨(R u121 Z2541 121),Z7416,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3841⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z5202,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1746,Z6793,Z1746,Z1746⟩,⟨(R u57 Z2940 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4080⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4623,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u54 Z1083 54),(R Z5408 u117 117),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2089 57),Z6952,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388⟩,⟨⟨(R u7 Z342 7),(R (R Z4806 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R Z5666 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u125 125),(R Z7170 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3644⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4933 u117 117),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1559,Z6719,Z1559,Z1559⟩,⟨Z2620,Z7471,Z2620,Z2620⟩,(R (R Z3973 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z5241,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1789,Z6818,Z1789,Z1789⟩,(R u126 (R u121 Z2992 121) 126),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4283,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z928,Z5286,Z928,Z928⟩,⟨Z1897,Z6856,Z1897,Z1897⟩,Z3071⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5519 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2164 108),Z7019,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3469⟩,⟨⟨(R u65 Z427 65),(R (R Z4833 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R Z5739 u117 117),Z1368,Z1368⟩,⟨(R Z2426 u63 63),Z7272,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3735⟩,⟨⟨Z702,Z4981,Z702,Z702⟩,⟨Z1649,Z6747,Z1649,Z1649⟩,⟨Z2669,(R Z7610 u116 116),Z2669,Z2669⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4379 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),Z5321,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1975 u118 118),Z6889,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z294,(R (R Z4768 u12 12) u76 76),Z294,Z294⟩,⟨Z1182,(R (R Z5573 u93 93) u117 117),Z1182,Z1182⟩,⟨(R u108 Z2222 108),Z7061,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3545⟩,⟨⟨Z483,(R (R Z4860 u12 12) u76 76),Z483,Z483⟩,⟨Z1393,(R Z5833 u117 117),Z1393,Z1393⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z7334,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,Z3789⟩,⟨⟨Z774,Z5019,Z774,Z774⟩,⟨(R u65 Z1700 65),Z6766,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7676 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R Z4032 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4515,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,(R (R Z5359 u100 100) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2022 71),Z6921,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨(R u71 Z325 71),(R (R Z4788 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5620,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2295,Z7109,Z2295,Z2295⟩,Z3596⟩,⟨⟨(R Z543 u76 76),(R (R Z4884 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6542 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2560,(R Z7444 u28 28),Z2560,Z2560⟩,Z3860⟩,⟨⟨Z811,Z5211,Z811,Z811⟩,⟨Z1758,Z6799,Z1758,Z1758⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7768 u28 28) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4090⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4632,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1104,(R Z5444 u100 100),Z1104,Z1104⟩,⟨(R u57 Z2102 57),(R Z6969 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3417⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4811 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5676 u100 100) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2380 126),(R Z7178 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3651⟩,⟨⟨Z657,Z4941,Z657,Z657⟩,⟨(R Z1579 u63 63),Z6723,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2635,Z7494,Z2635,Z2635⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z882,(R Z5249 u100 100),Z882,Z882⟩,⟨(R Z1813 u100 100),Z6822,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z3018,Z4218⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z941 u20 20),Z5292,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1920 u117 117),Z6863,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z265,(R (R (R Z4737 u12 12) u76 76) u93 93),Z265,Z265⟩,⟨(R u7 Z1148 7),(R Z5532 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2175 108),Z7037,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3489⟩,⟨⟨Z436,(R (R (R Z4839 u12 12) u76 76) u100 100),Z436,Z436⟩,⟨Z1373,Z5761,Z1373,Z1373⟩,⟨(R u127 Z2430 127),(R Z7281 u116 116),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3750⟩,⟨⟨(R u7 Z710 7),Z4989,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u128 128),Z6751,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7633 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,(R (R Z4015 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4399 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),(R Z5334 u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1993 7),Z6893,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3319⟩,⟨⟨Z298,(R (R (R Z4772 u12 12) u76 76) u100 100),Z298,Z298⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5590 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2233,Z7070,Z2233,Z2233⟩,Z3550⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1427,Z5958,Z1427,Z1427⟩,⟨(R u104 Z2489 104),(R Z7356 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3821⟩,⟨⟨Z782,Z5042,Z782,Z782⟩,⟨Z1712,Z6773,Z1712,Z1712⟩,⟨(R (R Z2850 u56 56) u63 63),Z7715,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4555,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5376,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6926,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3372⟩,⟨⟨(R u71 Z332 71),(R (R Z4793 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),(R Z5634 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7126 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3614⟩,⟨⟨Z615,(R (R (R Z4890 u12 12) u76 76) u117 117),Z615,Z615⟩,⟨(R u126 Z1544 126),Z6642,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2584 u58 58),(R Z7450 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3864⟩,⟨⟨(R u1 Z827 1),(R Z5218 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1762 u100 100),(R Z6808 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2953 121),(R Z7801 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4098⟩⟩,⟨⟨⟨Z141,Z4666,Z141,Z141⟩,⟨Z1116,Z5459,Z1116,Z1116⟩,⟨(R u121 Z2119 121),Z6975,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3427⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1326,(R (R Z5694 u100 100) u117 117),Z1326,Z1326⟩,⟨(R u126 Z2388 126),(R Z7200 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3665⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4947,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1600 u79 79) u93 93),Z6731,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2655,Z7549,Z2655,Z2655⟩,(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z897,(R (R Z5254 u100 100) u117 117),Z897,Z897⟩,⟨Z1817,Z6830,Z1817,Z1817⟩,(R u57 Z3032 57),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4347,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z947 84),(R Z5299 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,Z6871,Z1924,Z1924⟩,(R u126 Z3206 126)⟩,⟨⟨Z270,(R (R Z4741 u12 12) u76 76),Z270,Z270⟩,⟨(R u71 Z1163 71),(R (R Z5538 u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2200,Z7046,Z2200,Z2200⟩,Z3501⟩,⟨⟨Z457,(R (R (R Z4844 u12 12) u76 76) u100 100),Z457,Z457⟩,⟨Z1379,(R Z5807 u117 117),Z1379,Z1379⟩,⟨(R u127 Z2441 127),Z7299,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3756⟩,⟨⟨(R u7 Z719 7),(R Z4996 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6755,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2726 54),(R Z7641 u116 116),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R (R Z4021 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4415 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5343,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6899 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3325⟩,⟨⟨(R u7 Z308 7),(R (R Z4778 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u120 Z1217 120),Z5603,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u108 Z2274 108),Z7076,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3569⟩,⟨⟨Z491,(R (R Z4871 u12 12) u76 76),Z491,Z491⟩,⟨(R u84 Z1435 84),Z6030,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,Z7377,Z2507,Z2507⟩,Z3830⟩,⟨⟨Z799,Z5195,Z799,Z799⟩,⟨Z1726,Z6785,Z1726,Z1726⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7741 u28 28),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,Z5401,Z1077,Z1077⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6939,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3382⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R Z5643 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2330,Z7152,Z2330,Z2330⟩,Z3619⟩,⟨⟨Z632,(R (R (R Z4899 u12 12) u76 76) u117 117),Z632,Z632⟩,⟨Z1553,Z6715,Z1553,Z1553⟩,⟨(R Z2611 u118 118),Z7461,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3881⟩,⟨⟨(R u65 Z847 65),(R (R Z5231 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1771,Z6812,Z1771,Z1771⟩,⟨(R u121 Z2961 121),(R Z7821 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4116⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4680 u117 117),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1126 u118 118),Z5476,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2126 121),Z6983,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,(R Z5713 u117 117),Z1338,Z1338⟩,⟨(R u126 Z2394 126),Z7231,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨Z687,(R Z4962 u117 117),Z687,Z687⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6736,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7568 u28 28),Z2659,Z2659⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R u84 Z903 84),Z5261,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,(R Z6840 u28 28),Z1834,Z1834⟩,(R u121 Z3047 121),(R Z4259 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4272,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,Z5271,Z910,Z910⟩,⟨Z1885,(R Z6847 u28 28),Z1885,Z1885⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4702,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5499 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z7009,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3454⟩,⟨⟨(R u65 Z421 65),(R (R Z4829 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5732,Z1358,Z1358⟩,⟨Z2412,Z7258,Z2412,Z2412⟩,Z3719⟩,⟨⟨Z699,(R (R Z4975 u93 93) u117 117),Z699,Z699⟩,⟨Z1638,Z6742,Z1638,Z1638⟩,⟨(R Z2664 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4371 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z998 84),Z5318,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1961 104),Z6886,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u127 Z3257 127)⟩,⟨⟨Z290,(R (R Z4746 u12 12) u76 76),Z290,Z290⟩,⟨(R u71 Z1172 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 Z2219 108),Z7057,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3519⟩,⟨⟨Z472,(R (R Z4854 u12 12) u76 76),Z472,Z472⟩,⟨Z1390,(R Z5824 u117 117),Z1390,Z1390⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7320,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z758,Z5014,Z758,Z758⟩,⟨(R u65 Z1694 65),(R Z6762 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z7670,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4463,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,(R Z5352 u100 100),Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z6910,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3341⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),Z5611,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7100,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3591⟩,⟨⟨Z535,(R (R (R Z4879 u12 12) u76 76) u117 117),Z535,Z535⟩,⟨(R (R Z1469 u30 30) u61 61),Z6266,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z7421 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5203,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1755,Z6794,Z1755,Z1755⟩,⟨(R u57 Z2941 57),(R Z7753 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4624,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1088,(R (R Z5419 u93 93) u100 100),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z6957 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390⟩,⟨⟨(R u71 Z361 71),(R (R Z4807 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1282 u93 93),(R Z5667 u100 100),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u125 125),(R Z7172 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3645⟩,⟨⟨Z652,Z4937,Z652,Z652⟩,⟨Z1564,Z6720,Z1564,Z1564⟩,⟨Z2623,(R Z7472 u116 116),Z2623,Z2623⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),Z5242,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,(R Z6819 u28 28),Z1790,Z1790⟩,(R u126 (R u121 Z2996 121) 126),Z4204⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4284,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,Z5287,Z935,Z935⟩,⟨Z1899,Z6860,Z1899,Z1899⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4734 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5521 u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 Z2166 108),(R Z7020 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3470⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1369,Z5741,Z1369,Z1369⟩,⟨(R Z2427 u63 63),Z7275,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3737⟩,⟨⟨Z703,Z4983,Z703,Z703⟩,⟨(R Z1654 u128 128),Z6748,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2674,Z7612,Z2674,Z2674⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4382 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1007 84),Z5322,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1977,Z6890,Z1977,Z1977⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z295,(R (R Z4769 u12 12) u76 76),Z295,Z295⟩,⟨(R Z1203 u20 20),(R (R Z5577 u93 93) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2223 108),Z7062,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3546⟩,⟨⟨Z484,(R (R Z4861 u12 12) u76 76),Z484,Z484⟩,⟨Z1421,(R Z5839 u117 117),Z1421,Z1421⟩,⟨(R u104 Z2482 104),Z7336,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3799⟩,⟨⟨Z778,(R Z5025 u117 117),Z778,Z778⟩,⟨(R u65 Z1701 65),(R Z6769 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R (R Z7695 u28 28) u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4523,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,Z5364,Z1049,Z1049⟩,⟨(R u71 Z2023 71),(R Z6922 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355⟩,⟨⟨(R u71 Z326 71),(R (R Z4789 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5626,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2308,Z7111,Z2308,Z2308⟩,Z3609⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 Z1539 126),(R (R Z6562 u28 28) u116 116),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u54 Z2567 54),(R Z7445 u28 28),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3861⟩,⟨⟨(R u1 Z814 1),Z5213,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u100 100),(R Z6804 u116 116),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2949 121),Z7769,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4652,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R Z5446 u100 100),Z1105,Z1105⟩,⟨(R u121 Z2112 121),Z6971,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3422⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5680 u100 100),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z7181,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3656⟩,⟨⟨Z663,Z4942,Z663,Z663⟩,⟨(R u127 Z1586 127),Z6724,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2637,(R Z7502 u28 28),Z2637,Z2637⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5250 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1814 u100 100),Z6823,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u57 Z3020 57),Z4228⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4300 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z942 u20 20),Z5293,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1921 u117 117),Z6866,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u108 Z3107 108)⟩,⟨⟨Z267,(R (R Z4738 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z5534 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),Z7038,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3491⟩,⟨⟨Z440,(R (R (R Z4841 u12 12) u76 76) u100 100),Z440,Z440⟩,⟨Z1375,Z5774,Z1375,Z1375⟩,⟨(R u127 Z2433 127),(R Z7290 u116 116),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3752⟩,⟨⟨(R u7 Z713 7),(R Z4993 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),Z6752,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2692 u20 20) u56 56),Z7634,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4404 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R Z5335 u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1995 7),Z6894,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3321⟩,⟨⟨(R u7 Z304 7),(R (R Z4773 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1209 84),(R (R Z5594 u100 100) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2241,(R Z7072 u28 28),Z2241,Z2241⟩,Z3563⟩,⟨⟨(R Z488 u76 76),(R (R Z4866 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1429 84),Z5962,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R (R Z7360 u28 28) u116 116),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3823⟩,⟨⟨(R Z783 u12 12),(R Z5043 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1713,(R Z6777 u116 116),Z1713,Z1713⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7716 u116 116),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4558,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5380,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6934,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3373⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4794 u12 12) u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1242 57),Z5638,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7130 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3615⟩,⟨⟨Z620,(R (R Z4892 u12 12) u76 76),Z620,Z620⟩,⟨(R u126 Z1545 126),(R Z6646 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2596,(R (R Z7451 u28 28) u116 116),Z2596,Z2596⟩,Z3866⟩,⟨⟨(R u65 Z840 65),(R (R Z5223 u93 93) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u100 100),Z6809,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2955 121),Z7802,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4100⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4667,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1119,(R Z5460 u117 117),Z1119,Z1119⟩,⟨(R u121 Z2121 121),Z6976,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3428⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1328,(R (R Z5698 u100 100) u117 117),Z1328,Z1328⟩,⟨(R u126 Z2390 126),(R Z7213 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3666⟩,⟨⟨Z681,Z4950,Z681,Z681⟩,⟨Z1606,Z6732,Z1606,Z1606⟩,⟨Z2656,(R Z7550 u116 116),Z2656,Z2656⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z899,(R Z5256 u100 100),Z899,Z899⟩,⟨Z1821,Z6831,Z1821,Z1821⟩,(R u57 Z3033 57),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4350,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z950 84),Z5301,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R Z6881 u116 116),Z1931,Z1931⟩,(R u126 Z3209 126)⟩,⟨⟨Z271,(R (R Z4742 u12 12) u76 76),Z271,Z271⟩,⟨(R u71 Z1165 71),(R Z5543 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,Z7050,Z2206,Z2206⟩,Z3503⟩,⟨⟨Z459,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z459,Z459⟩,⟨Z1384,Z5817,Z1384,Z1384⟩,⟨(R u127 Z2444 127),Z7300,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3757⟩,⟨⟨(R u7 Z720 7),(R Z4997 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),Z6756,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u54 Z2729 54),Z7642,(R u54 Z2729 54),(R u54 Z2729 54)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4416 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5344,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6900,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3326⟩,⟨⟨(R u7 Z315 7),(R (R Z4779 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1219 84),(R Z5604 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2280 108),(R Z7080 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3570⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4872 u12 12) u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u84 Z1438 84),Z6074,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2509 57),(R Z7381 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨Z800,(R Z5196 u100 100),Z800,Z800⟩,⟨Z1737,Z6786,Z1737,Z1737⟩,⟨(R u127 Z2868 127),(R (R Z7746 u28 28) u116 116),(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4598,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1079,Z5403,Z1079,Z1079⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6940,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3384⟩,⟨⟨(R u7 Z337 7),(R (R Z4800 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R Z5648 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2336,Z7155,Z2336,Z2336⟩,Z3620⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4925 u100 100),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1554,Z6716,Z1554,Z1554⟩,⟨(R (R Z2612 u116 116) u118 118),Z7465,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z5236,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1773,Z6815,Z1773,Z1773⟩,⟨(R u121 Z2962 121),(R Z7830 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4192⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4687,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1127 u118 118),Z5481,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2128 121),(R Z6990 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,Z5720,Z1339,Z1339⟩,⟨Z2396,(R Z7246 u116 116),Z2396,Z2396⟩,Z3710⟩,⟨⟨Z690,Z4964,Z690,Z690⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6738 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2660 u116 116),Z7571,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),Z5262,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1842 u44 44),(R Z6841 u28 28),(R Z1842 u44 44),(R Z1842 u44 44)⟩,(R u121 Z3048 121),Z4263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4278,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R Z5273 u117 117),Z915,Z915⟩,⟨Z1893,Z6849,Z1893,Z1893⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4704,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5510 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7014 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3456⟩,⟨⟨(R u65 Z422 65),(R (R Z4830 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5734 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,Z7265,Z2423,Z2423⟩,Z3722⟩,⟨⟨Z700,(R Z4977 u93 93),Z700,Z700⟩,⟨Z1640,Z6745,Z1640,Z1640⟩,⟨Z2665,(R Z7596 u28 28),Z2665,Z2665⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4372 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z999 84),Z5319,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1963 104),Z6887,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z292,(R (R (R Z4747 u12 12) u76 76) u117 117),Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5568 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2220 108),(R Z7058 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3521⟩,⟨⟨Z473,(R (R (R Z4855 u12 12) u76 76) u117 117),Z473,Z473⟩,⟨Z1391,Z5826,Z1391,Z1391⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z7325,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3764⟩,⟨⟨Z761,Z5016,Z761,Z761⟩,⟨(R u65 Z1695 65),Z6763,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7671 u116 116),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4464,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1041,(R Z5357 u100 100),Z1041,Z1041⟩,⟨(R u71 Z2019 71),(R Z6915 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨(R u71 Z321 71),(R (R Z4786 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1224 120),(R Z5613 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7105 u116 116),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3593⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R Z4881 u12 12) u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6322,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z7437,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3858⟩,⟨⟨(R Z808 u79 79),(R Z5204 u117 117),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1756,Z6795,Z1756,Z1756⟩,⟨(R u57 Z2945 57),(R (R Z7757 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4627,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u54 Z1095 54),(R Z5422 u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2097 57),Z6959,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3413⟩,⟨⟨(R u71 Z362 71),(R (R Z4808 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1288,(R (R Z5668 u100 100) u117 117),Z1288,Z1288⟩,⟨(R Z2347 u125 125),Z7173,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3647⟩,⟨⟨Z653,Z4939,Z653,Z653⟩,⟨Z1574,(R Z6721 u28 28),Z1574,Z1574⟩,⟨Z2632,(R Z7477 u116 116),Z2632,Z2632⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨Z1791,Z6820,Z1791,Z1791⟩,(R u126 (R u121 Z2997 121) 126),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4288,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R Z5288 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,(R Z6861 u116 116),Z1908,Z1908⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4735 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5522 u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z7025 u116 116),Z2171,Z2171⟩,Z3471⟩,⟨⟨(R u65 Z430 65),(R (R Z4836 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1370,(R Z5743 u117 117),Z1370,Z1370⟩,⟨Z2428,(R Z7276 u116 116),Z2428,Z2428⟩,Z3739⟩,⟨⟨Z704,Z4984,Z704,Z704⟩,⟨(R Z1655 u128 128),Z6749,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2680,(R Z7616 u116 116),Z2680,Z2680⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4391 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),(R (R Z5328 u93 93) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z6891 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z296,(R (R (R Z4770 u12 12) u76 76) u93 93),Z296,Z296⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5587 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2224 108),Z7065,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3547⟩,⟨⟨Z485,(R (R Z4862 u12 12) u76 76),Z485,Z485⟩,⟨(R u84 Z1422 84),(R Z5853 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 (R u104 Z2485 104) 108),Z7337,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3800⟩,⟨⟨(R Z779 u12 12),Z5029,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),Z6770,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z7705,Z2825,Z2825⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4540 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u93 93),Z5367,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2058 104),Z6924,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3357⟩,⟨⟨(R u71 Z328 71),(R (R Z4791 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R Z5628 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,(R Z7116 u116 116),Z2310,Z2310⟩,Z3611⟩,⟨⟨Z599,(R (R Z4887 u12 12) u76 76),Z599,Z599⟩,⟨(R u126 Z1541 126),Z6602,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2576,(R Z7446 u28 28),Z2576,Z2576⟩,Z3862⟩,⟨⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u100 100),Z6806,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2951 121),Z7797,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,(R (R Z5450 u100 100) u117 117),Z1107,Z1107⟩,⟨(R u121 Z2115 121),(R Z6972 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3424⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R Z5685 u100 100),Z1322,Z1322⟩,⟨(R u126 Z2384 126),(R Z7192 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3661⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4944,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u127 Z1588 127),Z6725,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2651,(R Z7510 u116 116),Z2651,Z2651⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),(R Z5252 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1815 u100 100),(R Z6827 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u57 Z3021 57),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4307,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R Z5294 u117 117),Z943,Z943⟩,⟨(R Z1922 u117 117),(R Z6867 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z268,(R (R (R Z4739 u12 12) u76 76) u100 100),Z268,Z268⟩,⟨(R u71 Z1158 71),(R Z5536 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,Z7041,Z2187,Z2187⟩,Z3498⟩,⟨⟨Z446,(R (R (R Z4842 u12 12) u76 76) u100 100),Z446,Z446⟩,⟨Z1376,(R Z5775 u117 117),Z1376,Z1376⟩,⟨(R u127 Z2435 127),Z7295,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3753⟩,⟨⟨(R u7 Z714 7),(R Z4994 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z6753,Z1659,Z1659⟩,⟨(R u54 Z2723 54),Z7636,(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4407 u93 93) u117 117),Z35,Z35⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5336 u93 93) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1996 7),Z6895,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3322⟩,⟨⟨(R u7 Z305 7),(R (R Z4774 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u120 Z1212 120),Z5599,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2269 108),Z7074,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3564⟩,⟨⟨(R Z489 u76 76),(R (R Z4868 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5990 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u104 Z2495 104),Z7370,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3824⟩,⟨⟨(R Z784 u12 12),Z5045,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1714,Z6781,Z1714,Z1714⟩,⟨(R u120 Z2858 120),(R Z7734 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4567,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5391,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u104 Z2071 104),(R Z6936 u28 28),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3375⟩,⟨⟨Z334,(R (R (R Z4795 u12 12) u76 76) u117 117),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5639 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7135 u28 28) u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3616⟩,⟨⟨Z621,(R (R (R Z4894 u12 12) u76 76) u117 117),Z621,Z621⟩,⟨(R u126 Z1546 126),Z6713,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7452 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),(R Z5227 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1767,Z6810,Z1767,Z1767⟩,⟨(R u121 Z2956 121),(R Z7815 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4674,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1124 u118 118),Z5468,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),(R Z6980 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3441⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1336,(R (R Z5703 u100 100) u117 117),Z1336,Z1336⟩,⟨(R u126 Z2391 126),Z7220,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3670⟩,⟨⟨Z684,(R Z4954 u100 100),Z684,Z684⟩,⟨Z1614,Z6733,Z1614,Z1614⟩,⟨Z2657,(R Z7564 u116 116),Z2657,Z2657⟩,(R (R (R Z3994 u12 12) u76 76) u93 93)⟩,⟨⟨(R u84 Z901 84),Z5258,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1822,Z6832,Z1822,Z1822⟩,(R u127 (R u121 Z3045 121) 127),Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4352,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R Z5303 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z1951 104),(R Z6883 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z287,(R (R Z4743 u12 12) u76 76),Z287,Z287⟩,⟨(R u71 Z1167 71),(R Z5553 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z7051 u116 116),Z2207,Z2207⟩,Z3505⟩,⟨⟨Z460,(R (R (R Z4847 u12 12) u76 76) u100 100),Z460,Z460⟩,⟨Z1386,Z5818,Z1386,Z1386⟩,⟨(R Z2449 u79 79),Z7301,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3759⟩,⟨⟨(R u7 Z722 7),(R (R Z4998 u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1678 1),Z6757,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2735,(R Z7645 u28 28),Z2735,Z2735⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4422 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5346,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6902,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3333⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1220 84),Z5606,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z7083,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3572⟩,⟨⟨(R Z514 u12 12),(R (R Z4876 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1443 u76 76),Z6138,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u57 Z2518 57),Z7404,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3835⟩,⟨⟨Z804,Z5197,Z804,Z804⟩,⟨Z1743,Z6787,Z1743,Z1743⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7748 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4600,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1080 54),(R Z5404 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2083,Z6943,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u7 Z339 7),(R (R Z4802 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),(R Z5654 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u125 125),(R Z7156 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3633⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4926,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1555,Z6717,Z1555,Z1555⟩,⟨Z2613,(R Z7466 u116 116),Z2613,Z2613⟩,Z3947⟩,⟨⟨(R u65 Z851 65),Z5238,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z6816 u116 116),Z1787,Z1787⟩,⟨(R u121 Z2963 121),(R Z7832 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4196⟩⟩,⟨⟨⟨Z194,Z4688,Z194,Z194⟩,⟨(R Z1128 u118 118),Z5486,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2131,(R Z6994 u28 28),Z2131,Z2131⟩,Z3447⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1340,Z5725,Z1340,Z1340⟩,⟨Z2401,(R Z7250 u28 28),Z2401,Z2401⟩,Z3713⟩,⟨⟨Z691,(R Z4968 u93 93),Z691,Z691⟩,⟨Z1633,Z6739,Z1633,Z1633⟩,⟨(R Z2661 u116 116),(R Z7588 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨(R u84 Z905 84),Z5263,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z6842 u28 28),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u127 (R u121 Z3055 121) 127),Z4264⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23801 ok23801)
