import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 6494019608349008805910) (lf 57349)) (node (lf 18143888220177) (lf 1117012563684425818) (lf 18143888220177) (lf 18143888220177)) (node (lf 175926222913568) (lf 1008905279020531764) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805189808295) (lf 1080983765792981082) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9740205138888510980100) (lf 136348770959384) (lf 8781587012478017601562) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 1116991671687872536) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126457663250566) (lf 1008906378532274230) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507191877809) (lf 7231844327605877866504) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436088337) (lf 1116991672695062580) (lf 882806693175001126) (lf 5436088337)) (node (lf 7449485359) (lf 9150359765465805717532) (lf 7449485359) (lf 7449485359)) (node (lf 131956429430990) (lf 105558888218688) (lf 131956429430990) (lf 131956429430990)) (node (lf 3227907) (lf 5682272791614206427148) (lf 3227907) (lf 3227907))) (node (node (lf 1261021641035644936) (lf 105562445430848) (lf 1071978769453793374) (lf 1261021641035644936)) (node (lf 828761849185206420) (lf 810742496027377708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 69825364418639) (lf 1080990361923141704) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211569) (lf 6493947549655459119124) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204357) (lf 3506553) (lf 999903580947988502) (lf 1204357)) (node (lf 123708011454621) (lf 1117018060974129252) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197630113) (lf 1116991671688151092) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121098313) (lf 9150666050922397696102) (lf 8121098313) (lf 8121098313))) (node (node (lf 80999653353768227677749252) (lf 85771235721244) (lf 8781442900588476366880) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 1035933474257109016) (lf 12416589989) (lf 12416589989)) (node (lf 12175256455500754599946) (lf 9150611981338590085174) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023635) (lf 8781397851398063046664) (lf 2023635) (lf 2023635))) (node (node (lf 3422724115) (lf 1008906378532012043) (lf 8781650069469870669862) (lf 3422724115)) (node (lf 62126769446959) (lf 1035913683047759900) (lf 62126769446959) (lf 62126769446959)) (node (lf 1728709) (lf 1026926274868330560) (lf 1728709) (lf 1728709)) (node (lf 3195149) (lf 7674539165976971395084) (lf 3195149) (lf 3195149))) (node (node (lf 981870491076804746) (lf 126452897726536) (lf 7674755369545411149892) (lf 981870491076804746)) (node (lf 101717107859607) (lf 9150449846254446313516) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510223393) (lf 119855223881804) (lf 6510223393) (lf 6510223393)) (node (lf 3440955) (lf 6493992585651732906004) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1409359877) (lf 94560952975371) (lf 7453205266386399789082) (lf 1409359877)) (node (lf 15235063971) (lf 136347898544135) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 8855473082258443518004) (lf 14161600707) (lf 14161600707)) (node (lf 130857051963562) (lf 5682263782215928414216) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 253963) (lf 819749699509993516) (lf 8191264183819008819232) (lf 253963)) (node (lf 11745468587) (lf 126450682920984) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 126450682888250) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 891817188951375880) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029715) (lf 5100748811) (lf 8191291210914331230250) (lf 29138736029715)) (node (lf 16174817457) (lf 1035913683047874588) (lf 16174817457) (lf 16174817457)) (node (lf 2031840) (lf 9150620994035402981440) (lf 2031840) (lf 2031840)) (node (lf 3277079) (lf 8781397853597086302220) (lf 3277079) (lf 3277079))) (node (node (lf 86322065875085) (lf 125353654517836) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526455) (lf 1008900880974135340) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 1008926169741606998) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 936849887495585812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074183301) (lf 5100470283) (lf 7674638252865355120666) (lf 11074183301)) (node (lf 12148056227) (lf 864785690750451736) (lf 12148056227) (lf 12148056227)) (node (lf 47833655337027) (lf 8412580088802280210486) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175194343) (lf 855766401699463176) (lf 16175194343) (lf 16175194343))) (node (node (lf 1302663) (lf 98959939239947) (lf 999900283352629284) (lf 1302663)) (node (lf 130303739125901) (lf 123153758814232) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 119855223881786) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640414) (lf 8191291192222633558024) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 47830836387863) (lf 9329164346) (lf 111063426596938) (lf 47830836387863)) (node (lf 1482805) (lf 8855419025868775440412) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 136347495612488) (lf 794715) (lf 794715)) (node (lf 3162407) (lf 7453367388276404027404) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 131950455947350) (lf 2080595991) (lf 2080595991)) (node (lf 12953559197) (lf 8486322028001467220020) (lf 12953559197) (lf 12953559197)) (node (lf 129757741613220) (lf 126452293746774) (lf 129757741613220) (lf 129757741613220)) (node (lf 3424599) (lf 7453178242589612261398) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 855780696290361366) (lf 548869)) (node (lf 35736342700049) (lf 1026943867054456843) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 1116991671688036404) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 9150612004428334268512) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 79174032212100) (lf 774704907143184412) (lf 828753601639006240) (lf 79174032212100)) (node (lf 15503515811) (lf 1026920777309929496) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 100064014549046) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153054011731837104) (lf 8191075019440519381000) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879456909) (lf 98965375664180) (lf 999900283486847014) (lf 11879456909)) (node (lf 11879702699) (lf 8264952078723155656732) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898670224) (lf 1035933474257174592) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3449251) (lf 828744804203675660) (lf 3449251) (lf 3449251))) (node (node (lf 32437673615379) (lf 5771952135) (lf 999906882167226436) (lf 32437673615379)) (node (lf 30239992635415) (lf 819749695013699628) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 131949851967560) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 7453178241490100633620) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204359) (lf 3416479) (lf 8191246163922941165590) (lf 1204359)) (node (lf 1008911880453079196) (lf 1080990363466727526) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595480224) (lf 8855419039062914973748) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361844068057160) (lf 5460866824533992112136) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 95118293082253) (lf 1008892084880637963) (lf 909828290536620064) (lf 95118293082253)) (node (lf 828759099600830600) (lf 5100863512) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982089117834) (lf 9150666024534118629430) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 7305676339897124077576) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1080963973643681803) (lf 891813892698193962) (lf 5570256915)) (node (lf 11216124826914795126800) (lf 864776896133988380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14094467220) (lf 8486484164185122619456) (lf 14094467220) (lf 14094467220)) (node (lf 3162383) (lf 828750301761896460) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236557) (lf 131948912115723) (lf 8781587038866296668234) (lf 18143888236557)) (node (lf 100617327796375) (lf 1026915279751938092) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321377) (lf 1117015860944044108) (lf 15101321377) (lf 15101321377)) (node (lf 3375425) (lf 7453232284685629177876) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483134469) (lf 100064618266648) (lf 7453223280784909303834) (lf 2483134469)) (node (lf 12013887651) (lf 810733698323546136) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 1080962875072053300) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177957) (lf 855765302187819016) (lf 16175177957) (lf 16175177957))) (node (node (lf 385055) (lf 94563100622859) (lf 855775199671664676) (lf 385055)) (node (lf 1417261) (lf 119852807929880) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 119852807847994) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 1071961174046523400) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10182728842672787832836) (lf 119856096297018) (lf 936849889374634032) (lf 10182728842672787832836)) (node (lf 1466419) (lf 981870486714155036) (lf 1466419) (lf 1466419)) (node (lf 6107521051) (lf 119852807848008) (lf 6107521051) (lf 6107521051)) (node (lf 3162395) (lf 855780695619272716) (lf 3162395) (lf 3162395))) (node (node (lf 103914654638229) (lf 131950724382796) (lf 103914654638229) (lf 103914654638229)) (node (lf 136902151184565) (lf 8486484153190006341676) (lf 136902151184565) (lf 136902151184565)) (node (lf 1859779) (lf 1117012562409111638) (lf 1859779) (lf 1859779)) (node (lf 3375433) (lf 936853186030469140) (lf 3375433) (lf 3375433)))) (node (node (node (lf 73735) (lf 123154362794008) (lf 909828290133966874) (lf 73735)) (node (lf 15369347237) (lf 1008900880973791256) (lf 15369347237) (lf 15369347237)) (node (lf 47834057990211) (lf 100061330079798) (lf 47834057990211) (lf 47834057990211)) (node (lf 16040911023) (lf 7674521149379438624776) (lf 16040911023) (lf 16040911023))) (node (node (lf 1695903) (lf 98965106786356) (lf 999903581887512612) (lf 1695903)) (node (lf 130304007577741) (lf 125352782102552) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 1117015860944044090) (lf 53331750412361) (lf 53331750412361)) (node (lf 1720444884563640414) (lf 6051198665889813790732) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 84023517438318590189256710) (lf 105562445021248) (lf 891820490707484740) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 8855446047466539712540) (lf 169328347742228) (lf 169328347742228)) (node (lf 794653) (lf 1080983764853276744) (lf 794653) (lf 794653)) (node (lf 3309863) (lf 7674755338759085572108) (lf 3309863) (lf 3309863))) (node (node (lf 10805829783) (lf 136347495612427) (lf 10805829783) (lf 10805829783)) (node (lf 864795044384964764) (lf 1008905279020417076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7449927719) (lf 8412724223781565628506) (lf 7449927719) (lf 7449927719)) (node (lf 3244383) (lf 7231844335302459260950) (lf 3244383) (lf 3244383))))) (node (node (node (node (lf 286731) (lf 3506547) (lf 882806692101259286) (lf 286731)) (node (lf 87046200935750735069642768) (lf 1117015860944044039) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 141300197744817) (lf 1026919677798481972) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121016421) (lf 1080987064327864416) (lf 8121016421) (lf 8121016421))) (node (node (lf 352267) (lf 819740903416971292) (lf 855777398426517536) (lf 352267)) (node (lf 127005875298467) (lf 5100748824) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436416069) (lf 8855419040162426601526) (lf 5436416069) (lf 5436416069)) (node (lf 1153054011597390000) (lf 855774098280972296) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14026940553) (lf 864791193341919286) (lf 1071961176059789350) (lf 14026940553)) (node (lf 11745452199) (lf 819740898920677404) (lf 11745452199) (lf 11745452199)) (node (lf 5839151171) (lf 105558888251456) (lf 5839151171) (lf 5839151171)) (node (lf 3383707) (lf 6051225687487578062860) (lf 3383707) (lf 3383707))) (node (node (lf 85232590957989897410068490) (lf 119856096297032) (lf 1071965575716913222) (lf 85232590957989897410068490)) (node (lf 1396180759362289686) (lf 1008900880973905964) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 123160269373598) (lf 125351037157452) (lf 123160269373598) (lf 123160269373598)) (node (lf 3359031) (lf 6493974571253223391252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335435) (lf 3441023) (lf 8781559988681230073878) (lf 1335435)) (node (lf 1335331) (lf 1117019160754192486) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 8486511179185817124916) (lf 4765294659) (lf 4765294659)) (node (lf 16040878283) (lf 6051162634893771505672) (lf 16040878283) (lf 16040878283))) (node (node (lf 774698310208405636) (lf 1035913685531148316) (lf 936853186835775520) (lf 774698310208405636)) (node (lf 101166882275464) (lf 126450682888216) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167996941) (lf 1026926274868150330) (lf 5167996941) (lf 5167996941)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 1116992772475125814) (lf 909831589742592042) (lf 14161191059)) (node (lf 16174686383) (lf 8855301932278463594524) (lf 16174686383) (lf 16174686383)) (node (lf 52232641372183) (lf 8486511185782886891584) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 855774098549407756) (lf 3293455) (lf 3293455))) (node (node (lf 1946378253) (lf 9060728904) (lf 1946378253) (lf 1946378253)) (node (lf 7010591510958326464662) (lf 94563771973676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248821409) (lf 1117018059967332428) (lf 17248821409) (lf 17248821409)) (node (lf 3522881) (lf 7453250299084138692628) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 105562176487448) (lf 828755800259641370) (lf 4630814725)) (node (lf 29140078338083) (lf 85767678558232) (lf 29140078338083) (lf 29140078338083)) (node (lf 11953832472922519257092) (lf 1008906378532044854) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69826572574823) (lf 7674512142180183867400) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1187979) (lf 1008900883859898412) (lf 855777398694952996) (lf 1187979)) (node (lf 26941055082509) (lf 1008926169741606936) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 123151745466426) (lf 14027448519) (lf 14027448519)) (node (lf 141303956299961) (lf 8191237149027105013768) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 99516339626117) (lf 125353654517818) (lf 7453367408067613327408) (lf 99516339626117)) (node (lf 3691405347) (lf 1116978477548535836) (lf 3691405347) (lf 3691405347)) (node (lf 122610245066907) (lf 131948912148552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 882806691430170636) (lf 3293467) (lf 3293467))) (node (node (lf 846764701413228692) (lf 8456339467) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 32439015923739) (lf 8486529189186280128556) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778560549) (lf 1080987063388209238) (lf 6778560549) (lf 6778560549)) (node (lf 3244363) (lf 8191246162823429537812) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122439) (lf 125351036649483) (lf 936853186433122330) (lf 1122439)) (node (lf 99517413499013) (lf 819754091852234776) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 1116992771199664182) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584210993) (lf 6272586614173472079880) (lf 7584210993) (lf 7584210993))) (node (node (lf 1140957193) (lf 98965375254580) (lf 7674755351953225105444) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 136347898544152) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 1117018059967332410) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248952545) (lf 828743704692031500) (lf 17248952545) (lf 17248952545))) (node (node (lf 100065692762246) (lf 1008911876090232843) (lf 909835988728627270) (lf 100065692762246)) (node (lf 103915996995733) (lf 8855464061865049227292) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332690034767) (lf 1035951066443415624) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244331) (lf 828744804740546580) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 1008926169741606919) (lf 12819095707) (lf 12819095707)) (node (lf 105565935550638) (lf 864790089333997620) (lf 105565935550638) (lf 105565935550638)) (node (lf 61029808136231) (lf 1008926171754922074) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 8191075027137100775446) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 999900282413105174) (lf 548899)) (node (lf 123705863954589) (lf 123154631475296) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 1008905279020646452) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121016393) (lf 1035953267077333092) (lf 8121016393) (lf 8121016393))) (node (node (lf 1400971) (lf 864776899690758172) (lf 855780696961450016) (lf 1400971)) (node (lf 11208532105) (lf 105557948629016) (lf 11208532105) (lf 11208532105)) (node (lf 12101424440460528091144) (lf 8855446061760190873654) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 811059) (lf 7231871349203642138632) (lf 811059) (lf 811059))) (node (node (lf 7674638256168252833928) (lf 100064618528822) (lf 8191246172719034187814) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 864776894657544220) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 1035933474257207360) (lf 1728707) (lf 1728707)) (node (lf 3260681) (lf 828747003226963980) (lf 3260681) (lf 3260681))) (node (node (lf 120407194820755) (lf 125353386082376) (lf 999913479236993104) (lf 120407194820755)) (node (lf 101717107957911) (lf 8043645201829859950636) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 1008926169741606988) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 7305631310497920057364) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597603) (lf 9060401163) (lf 6493974574551758274586) (lf 1597603)) (node (lf 6644097059) (lf 1117024658043895920) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 8486529193584326639668) (lf 13624713411) (lf 13624713411)) (node (lf 130857723248842) (lf 7231754255613330292744) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 139271) (lf 85770362912779) (lf 7453376406470775062560) (lf 139271)) (node (lf 32438613270563) (lf 5771984920) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695823) (lf 5100863546) (lf 1695823) (lf 1695823)) (node (lf 8523800663) (lf 909828288926007304) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 105562444922938) (lf 7674737340853250474026) (lf 12013756563)) (node (lf 16174686381) (lf 85767678918684) (lf 16174686381) (lf 16174686381)) (node (lf 12618104422856248672278) (lf 8486529200181396406336) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227925) (lf 828753600296828940) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 119856096297036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651826838) (lf 1080958476085723180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778806339) (lf 126452293746764) (lf 6778806339) (lf 6778806339)) (node (lf 3227973) (lf 104465953882132) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221568645) (lf 9060286488) (lf 7674611231267590848538) (lf 13221568645)) (node (lf 55528894275589) (lf 1035913683047514136) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543813) (lf 1116992771199549494) (lf 15369543813) (lf 15369543813)) (node (lf 69826438291535) (lf 6051207670890045292552) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 7305703376888051138596) (lf 1695889)) (node (lf 97318390292645) (lf 1026943867054456856) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 1008926169741606970) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 8781541966586139164680) (lf 2105581) (lf 2105581))) (node (node (lf 810733704834072708) (lf 136347495383047) (lf 8191264192615101841456) (lf 810733704834072708)) (node (lf 12148170899) (lf 1116978477548617756) (lf 12148170899) (lf 12148170899)) (node (lf 122060489244826) (lf 123151745466440) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244321) (lf 999900281742016524) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 123154631229526) (lf 1302559) (lf 1302559)) (node (lf 1414162721943142426) (lf 1116987274044571692) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 129757741859012) (lf 1080989262411497558) (lf 129757741859012) (lf 129757741859012)) (node (lf 3244369) (lf 5903651740395191353366) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 131948911722507) (lf 7674755346455666966554) (lf 1122313)) (node (lf 56628540137507) (lf 1008905279020367896) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486173379) (lf 1026920777310109750) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192107217) (lf 7453178234893030866952) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2214731785) (lf 1008905279020367883) (lf 7453250308979743342630) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 774704902915325980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901283135817486237712) (lf 126452293746746) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162371) (lf 7453151215494289850380) (lf 3162371) (lf 3162371))) (node (node (lf 13745439023113) (lf 1080969471201902599) (lf 936859785516154954) (lf 13745439023113)) (node (lf 101716973625493) (lf 1035913684658733084) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701855) (lf 1035953265466703944) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391789) (lf 7674521155976508391444) (lf 3391789) (lf 3391789))) (node (node (lf 14966841503) (lf 1026940571136852058) (lf 14966841503) (lf 14966841503)) (node (lf 105015575691422) (lf 8855301945472603127860) (lf 105015575691422) (lf 105015575691422)) (node (lf 127008828350631) (lf 1026940570264436826) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457383) (lf 828753600967917590) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 828755799991205910) (lf 90117)) (node (lf 35736342732825) (lf 119855223881739) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421881) (lf 1026919677798449204) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720846534) (lf 1117012562812010586) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9740205143286557491204) (lf 9060728856) (lf 8781650062872800903194) (lf 9740205143286557491204)) (node (lf 10847144912193109417990) (lf 100059450884120) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 1026920777310191670) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057660081) (lf 7305631303900850290696) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436219409) (lf 1116991671687872523) (lf 891813892429758502) (lf 5436219409)) (node (lf 3154468903) (lf 810733699665920028) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751184) (lf 981890277923422272) (lf 123159329751184) (lf 123159329751184)) (node (lf 3252619) (lf 6051207673089068548108) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 9060319304) (lf 891820491110137924) (lf 1269787)) (node (lf 846776247694688404) (lf 8043591158634331406380) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 69825364418591) (lf 1117019159478976584) (lf 69825364418591) (lf 69825364418591)) (node (lf 3244337) (lf 828747003763834900) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335429) (lf 3539321) (lf 7305793441184017317910) (lf 1335429)) (node (lf 123708011454609) (lf 1117018059967332363) (lf 123708011454609) (lf 123708011454609)) (node (lf 7121298999747529801888) (lf 98964502921268) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361844068073572) (lf 1080990362862747750) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 81000833945388945089052676) (lf 85767678558219) (lf 104465953980448) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 1080969471201902616) (lf 11879620745) (lf 11879620745)) (node (lf 13893198019) (lf 1026920779055136822) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 6494019600652427411464) (lf 2023603) (lf 2023603))) (node (node (lf 5570207763) (lf 1008906381418037302) (lf 855780697632538666) (lf 5570207763)) (node (lf 35737416605713) (lf 1116978477548388380) (lf 35737416605713) (lf 35737416605713)) (node (lf 1728661) (lf 1116998268757917760) (lf 1728661) (lf 1728661)) (node (lf 3244301) (lf 8191048000041778364428) (lf 3244301) (lf 3244301))) (node (node (lf 981871590588432522) (lf 126453166161992) (lf 7674755370644922777670) (lf 981871590588432522)) (node (lf 135802102669463) (lf 94563100852268) (lf 135802102669463) (lf 135802102669463)) (node (lf 1585320401457250336) (lf 1026943867054456908) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473723) (lf 7453223277486374420500) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483101701) (lf 94567328481304) (lf 6272631660065350516762) (lf 2483101701)) (node (lf 11476983971) (lf 136347898544139) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 9150620987438333214772) (lf 15235342531) (lf 15235342531)) (node (lf 1974509) (lf 5903624711100845686792) (lf 1974509) (lf 1974509))) (node (node (lf 385035) (lf 94561892663307) (lf 8781559994178788212768) (lf 385035)) (node (lf 11611234467) (lf 131948912148504) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 131948912115770) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 909831587460890632) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004497941) (lf 9328754746) (lf 104465954111536) (lf 29139004497941)) (node (lf 16174686353) (lf 1080949679992668188) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 1035933475868033088) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 855777397084340236) (lf 3293463) (lf 3293463))) (node (node (lf 103914386186389) (lf 126450682920971) (lf 103914386186389) (lf 103914386186389)) (node (lf 136902151184567) (lf 1116987273641639980) (lf 136902151184567) (lf 136902151184567)) (node (lf 1892579) (lf 1026940568519524438) (lf 1892579) (lf 1892579)) (node (lf 3260743) (lf 999900282278887444) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221666949) (lf 9060401176) (lf 8191147086930162090010) (lf 13221666949)) (node (lf 15369281699) (lf 94562832187416) (lf 15369281699) (lf 15369281699)) (node (lf 47834058006599) (lf 9150449851752004452406) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194319) (lf 7231799291609604079624) (lf 16175194319) (lf 16175194319))) (node (node (lf 1433735) (lf 98965375107124) (lf 891817190830424100) (lf 1433735)) (node (lf 103915728511141) (lf 1035953265466703896) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 1026943867054456890) (lf 1712209) (lf 1712209)) (node (lf 210015244697710) (lf 5534689831825006821388) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 47832447000599) (lf 105562176553024) (lf 114361961480272) (lf 47832447000599)) (node (lf 29140480991253) (lf 9150566931048665137180) (lf 29140480991253) (lf 29140480991253)) (node (lf 745549) (lf 8456421448) (lf 745549) (lf 745549)) (node (lf 3211559) (lf 7453376395475658784780) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 131948912230411) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 8855256909476329340980) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 1117024657037197398) (lf 1892455) (lf 1892455)) (node (lf 3490135) (lf 6125039690877872898070) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 286727) (lf 3359091) (lf 7453277321781414592534) (lf 286727)) (node (lf 53328528744465) (lf 1035951066443415559) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691389089) (lf 98964502806580) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 1026943868799320160) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1138699) (lf 810733698323546123) (lf 7305658338692754096160) (lf 1138699)) (node (lf 12282355879) (lf 1035927976698888216) (lf 12282355879) (lf 12282355879)) (node (lf 5436416071) (lf 8265123229802647207990) (lf 5436416071) (lf 5436416071)) (node (lf 1085498367919390896) (lf 6125057697579801018376) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940557) (lf 100059450884107) (lf 1071957877524906022) (lf 14026940557)) (node (lf 11879702695) (lf 8412526031313100505116) (lf 11879702695) (lf 11879702695)) (node (lf 131956429430928) (lf 1080969471201968192) (lf 131956429430928) (lf 131956429430928)) (node (lf 3482023) (lf 855766401967898636) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 9060401224) (lf 909835989131280454) (lf 50031738740763)) (node (lf 65424633159703) (lf 819749695282135084) (lf 65424633159703) (lf 65424633159703)) (node (lf 123710025195679) (lf 136347898544200) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424565) (lf 6051252713483388846100) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3359103) (lf 8781541974282720559126) (lf 1335431)) (node (lf 8265006124671624773776) (lf 1080990363735162982) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933327044768) (lf 9150566944242804670516) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040960227) (lf 5534653800828964536328) (lf 16040960227) (lf 16040960227))) (node (node (lf 95118293049477) (lf 1008892087766876188) (lf 936849888300892192) (lf 95118293049477)) (node (lf 101166882275492) (lf 119852807815192) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921925) (lf 1116992771602710582) (lf 44535388921925) (lf 44535388921925)) (node (lf 135255098540210) (lf 7453250292487068925960) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 1116992771199516679) (lf 909828291207708714) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 8265006121918684200988) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470535) (lf 8855419045659984740416) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 855771899526119436) (lf 3211535) (lf 3211535))) (node (node (lf 2214830107) (lf 131950724382792) (lf 2214830107) (lf 2214830107)) (node (lf 105015642742935) (lf 1080958476085690412) (lf 105015642742935) (lf 105015642742935)) (node (lf 123710025113761) (lf 123153758814284) (lf 123710025113761) (lf 123710025113761)) (node (lf 3408193) (lf 6494019607249497178132) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 100064886702104) (lf 828753601236353050) (lf 4630618117)) (node (lf 15235113123) (lf 85765799510040) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 1116991672091082804) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 7231790284410349322248) (lf 16175177901) (lf 16175177901))) (node (node (lf 647199) (lf 94567328825388) (lf 7231871364596804927524) (lf 647199)) (node (lf 26941055131685) (lf 123151745466392) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 123151745384506) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 123154631229498) (lf 999900284157935664) (lf 99516339626131)) (node (lf 3691421747) (lf 1026906483658948636) (lf 3691421747) (lf 3691421747)) (node (lf 52232909905947) (lf 123151745384520) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 7305703363693911605260) (lf 3195163) (lf 3195163))) (node (node (lf 103914654638221) (lf 136348502523980) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 9150566939844758159404) (lf 16711622837) (lf 16711622837)) (node (lf 1859747) (lf 119855223881814) (lf 1859747) (lf 1859747)) (node (lf 3457353) (lf 7453367392674450538516) (lf 3457353) (lf 3457353)))) (node (node (node (lf 188423) (lf 123151744958475) (lf 936849887898239002) (lf 188423)) (node (lf 12148056197) (lf 1026915279751708696) (lf 12148056197) (lf 12148056197)) (node (lf 56630151012419) (lf 1008906378532159542) (lf 56630151012419) (lf 56630151012419)) (node (lf 1080995317645164718) (lf 8191029983444245594120) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1695919) (lf 98960878764043) (lf 7453367401470543560740) (lf 1695919)) (node (lf 103915460010125) (lf 1117019159478976536) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843434569) (lf 123153758814266) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018097) (lf 6124985642184786214924) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517546408279781031942) (lf 105558888153099) (lf 909834889216999492) (lf 84023517546408279781031942)) (node (lf 103916265447603) (lf 9150593952646429409308) (lf 103916265447603) (lf 103916265447603)) (node (lf 630813) (lf 1117012562409111624) (lf 630813) (lf 630813)) (node (lf 3326247) (lf 8191264172823892541452) (lf 3326247) (lf 3326247))) (node (node (lf 12819112095) (lf 136348770959446) (lf 12819112095) (lf 12819112095)) (node (lf 106115691372719) (lf 1026919677798334516) (lf 106115691372719) (lf 106115691372719)) (node (lf 6912794663) (lf 8486511200076538052698) (lf 6912794663) (lf 6912794663)) (node (lf 3277151) (lf 7305631311597431685142) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548875) (lf 3539315) (lf 891813891356016662) (lf 548875)) (node (lf 87046201075363972919820304) (lf 1117015860944044043) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197744801) (lf 1080962874132234292) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040457) (lf 1117015861346893920) (lf 6913040457) (lf 6913040457))) (node (node (lf 614411) (lf 85765799510027) (lf 7453250305681208459296) (lf 614411)) (node (lf 8486322024707295297670) (lf 123151745237016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 9150566945342316298294) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 7453223270889304653832) (lf 974947) (lf 974947))) (node (node (lf 11879587985) (lf 100064618414134) (lf 7453367402570055188518) (lf 11879587985)) (node (lf 12819226795) (lf 8264961085922410414108) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 981890277923455040) (lf 5839151123) (lf 5839151123)) (node (lf 3178761) (lf 6125012663782550487052) (lf 3178761) (lf 3178761))) (node (node (lf 87421711769747) (lf 123151745351687) (lf 936859785918808138) (lf 87421711769747)) (node (lf 11437512780695877238806) (lf 1026915279751823404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 126450683002956) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 828750302298767380) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1597579) (lf 3506559) (lf 6051252716781923729434) (lf 1597579)) (node (lf 2617548835) (lf 126452293746699) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 8855446060660679245876) (lf 5033730115) (lf 5033730115)) (node (lf 16040878251) (lf 6272523563778688778248) (lf 16040878251) (lf 16040878251))) (node (node (lf 774704907479523466) (lf 1116978478555529244) (lf 999903581619077152) (lf 774704907479523466)) (node (lf 101166882259080) (lf 131948912115736) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436448837) (lf 1035933474257109050) (lf 5436448837) (lf 5436448837)) (node (lf 8121147479) (lf 104465953783816) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 100064014286859) (lf 999903582290165802) (lf 10403111059)) (node (lf 132504104607919) (lf 9150449837458353291292) (lf 132504104607919) (lf 132504104607919)) (node (lf 65427317907479) (lf 8855446067257749012544) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326223) (lf 7305649320498383061004) (lf 3326223) (lf 3326223))) (node (node (lf 18143888187405) (lf 5771984907) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 1008900880974053420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345375905) (lf 125352782102604) (lf 141302345375905) (lf 141302345375905)) (node (lf 3547567) (lf 7674611227969055965204) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 105557411430411) (lf 855777398023864346) (lf 9463472261)) (node (lf 55528894275619) (lf 981870486713761816) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 1026920777309962294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856897103) (lf 8191020976244990836744) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187975) (lf 1116987273641295879) (lf 7305676355290286866468) (lf 1187975)) (node (lf 1351106279510458404) (lf 1035947767908483096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966989007) (lf 125351037157434) (lf 14966989007) (lf 14966989007)) (node (lf 16712130745) (lf 7453376393276635529224) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537312389) (lf 126450682773515) (lf 7453376415266868084784) (lf 10537312389)) (node (lf 3691405331) (lf 85770363306012) (lf 3691405331) (lf 3691405331)) (node (lf 122610245001371) (lf 136347495530568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 891813890684928012) (lf 3440925) (lf 3440925))) (node (node (lf 846764701413228684) (lf 119852807929867) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 172627285393450) (lf 9150611975841031946284) (lf 172627285393450) (lf 172627285393450)) (node (lf 1603336999258325028) (lf 1117015860944044118) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342667) (lf 7674755343157132083220) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1237127) (lf 125353654517784) (lf 999903581216423962) (lf 1237127)) (node (lf 125906229502117) (lf 98959939239960) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 100064014434358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856716849) (lf 828747002958528520) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214731789) (lf 98965375336500) (lf 8191264186018032074788) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 6715389547731715719196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 125352782102586) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248952513) (lf 855765302456254476) (lf 17248952513) (lf 17248952513))) (node (node (lf 100066162565254) (lf 1026926274868150279) (lf 936857586492899398) (lf 100066162565254)) (node (lf 99517816152213) (lf 9150611967044938924060) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701915) (lf 1080987063388209224) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 855766402504769556) (lf 3260715) (lf 3260715))) (node (node (lf 14966579355) (lf 1008926169741606923) (lf 14966579355) (lf 14966579355)) (node (lf 105565935550622) (lf 8265006135112823734324) (lf 105565935550622) (lf 105565935550622)) (node (lf 108203214782563297027211302) (lf 8486529214475047567450) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3514795) (lf 6272631657866327261206) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 891817189890899990) (lf 77978150488493595035746308)) (node (lf 123708011454623) (lf 1035953267681312868) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288670369) (lf 1026919677798563892) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098341) (lf 9150666049822886068324) (lf 8121098341) (lf 8121098341))) (node (node (lf 1663115) (lf 85770967253020) (lf 7305703374689027883040) (lf 1663115)) (node (lf 12416589991) (lf 105558888153112) (lf 12416589991) (lf 12416589991)) (node (lf 1663051) (lf 9150593966940080570422) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 1204243) (lf 100061329932299) (lf 7674755353052736733222) (lf 1204243)) (node (lf 16040583343) (lf 85766739279900) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 1116998268757835840) (lf 1728659) (lf 1728659)) (node (lf 3293449) (lf 855768600991186956) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 125351037042699) (lf 1071971073275052112) (lf 711654513434574986)) (node (lf 105015777091751) (lf 8265006130714777223212) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338129) (lf 1026940568519524428) (lf 6510338129) (lf 6510338129)) (node (lf 3522871) (lf 7453205263087864905748) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7158066364012550996100) (lf 85770966892568) (lf 828750302701420570) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1117024657037197323) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 8855464075059188760628) (lf 14161584323) (lf 14161584323)) (node (lf 130857723248810) (lf 7305541231908302716936) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 253969) (lf 810742494416699403) (lf 7674737335355692335136) (lf 253969)) (node (lf 90067113590792198824411146) (lf 119852807847960) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 5771952186) (lf 5436465227) (lf 5436465227)) (node (lf 8523800631) (lf 936849886690279432) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 9060286522) (lf 7674755355251759988778) (lf 14161240211)) (node (lf 106114751766673) (lf 981870486714122268) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 8855464081656258527296) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 855775198061051916) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397525) (lf 123151745384459) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653868811560468630) (lf 1116987273641558060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 1117024657037197388) (lf 15504023779) (lf 15504023779)) (node (lf 3342661) (lf 882806691967041556) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10000375941) (lf 4832034827) (lf 8191120065332397817882) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1080949679992307736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125357547602052) (lf 864791188845625398) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438291503) (lf 6124994647185017716744) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1302667) (lf 94566456066059) (lf 7453277329477995986980) (lf 1302667)) (node (lf 97318390292621) (lf 1035951066443415576) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1026940568519524410) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 7674755336560062316552) (lf 2105533) (lf 2105533))) (node (node (lf 1237015) (lf 136347495383051) (lf 8781560002974881234992) (lf 1237015)) (node (lf 12282388643) (lf 8265123215508996046876) (lf 12282388643) (lf 12282388643)) (node (lf 122060489179290) (lf 125351037157448) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277089) (lf 891817189219811340) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 125353386082390) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 819754093060210740) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 129757741858980) (lf 1117018059967332438) (lf 129757741858980) (lf 129757741858980)) (node (lf 3260753) (lf 6125012669280108625942) (lf 3260753) (lf 3260753)))) (node (node (node (lf 40133852274697) (lf 136347495104519) (lf 8191264180520473935898) (lf 40133852274697)) (node (lf 56628540203047) (lf 1026919677798285336) (lf 56628540203047) (lf 56628540203047)) (node (lf 113263053914246) (lf 1035927976699068470) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192107185) (lf 6125039683181291503624) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3288473609) (lf 1008905281906409524) (lf 828759099599880230) (lf 3288473609)) (node (lf 1433647) (lf 774704903586414620) (lf 1433647) (lf 1433647)) (node (lf 101553901350691461298454544) (lf 1117024657037197370) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 7674512144379207122956) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768329) (lf 1116998268757737483) (lf 999910180299456586) (lf 18143619768329)) (node (lf 103915996881045) (lf 9150666010240467468316) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232909938767) (lf 1080989262411497544) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440941) (lf 5903651739295679725588) (lf 3440941) (lf 3440941))) (node (node (lf 8191210140627843104918) (lf 1035947770391609434) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 9150449850652492824628) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 9150621008329054142554) (lf 135805726941383) (lf 135805726941383)) (node (lf 3309929) (lf 855775198732140566) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 7453250300183650320406) (lf 155653)) (node (lf 53328528777241) (lf 119856096591962) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691421873) (lf 1035926877187407924) (lf 106115691421873) (lf 106115691421873)) (node (lf 1108016365720846502) (lf 8486529217773582450784) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9740205143287027277830) (lf 8455913483) (lf 7305649331493499338784) (lf 9740205143287027277830)) (node (lf 11745419427) (lf 100060390408216) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 1035927976699150390) (lf 44535120453701) (lf 44535120453701)) (node (lf 141303419117745) (lf 7453205256490795139080) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9731940489) (lf 1116991672963498036) (lf 909828290939273254) (lf 9731940489)) (node (lf 7449468971) (lf 810733699934355484) (lf 7449468971) (lf 7449468971)) (node (lf 131955422773392) (lf 1008911876090298432) (lf 131955422773392) (lf 131955422773392)) (node (lf 3260675) (lf 6272568601973985820684) (lf 3260675) (lf 3260675))) (node (node (lf 32437673631771) (lf 5100863499) (lf 909834889619652676) (lf 32437673631771)) (node (lf 846777897163456660) (lf 8264952087519248678956) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 105784551419033653416149022) (lf 126452293746760) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 855768601528057876) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3187075) (lf 7453367393773962166294) (lf 1597573)) (node (lf 864779649745649808) (lf 1117018061242564708) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9445602264933595545776) (lf 8265123228703135580212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621357445350457416) (lf 1117019159881777254) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 81000834017446539126980612) (lf 85771235803164) (lf 882806692772347936) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 1116998268757737496) (lf 12416491657) (lf 12416491657)) (node (lf 14698537163) (lf 9150620988537844842550) (lf 14698537163) (lf 14698537163)) (node (lf 1859795) (lf 855777396815904776) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 1026920777309929483) (lf 7305703380186586021930) (lf 1812127763)) (node (lf 62126769446957) (lf 864776895194464284) (lf 62126769446957) (lf 62126769446957)) (node (lf 14161584277) (lf 8265123235300205346880) (lf 14161584277) (lf 14161584277)) (node (lf 3293453) (lf 8781343810401557757964) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 131948912115719) (lf 8191291226307494019142) (lf 1286173)) (node (lf 105015642841255) (lf 94563771940908) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321425) (lf 1035951066443415628) (lf 15101321425) (lf 15101321425)) (node (lf 3522875) (lf 828753600833699860) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 98965106622488) (lf 6493992588950267789338) (lf 4630585349)) (node (lf 12013854883) (lf 136348771008632) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1035926878798266420) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 6124985639985762959368) (lf 1941733) (lf 1941733))) (node (node (lf 647179) (lf 94567328596012) (lf 8781587015776552484896) (lf 647179)) (node (lf 11745452195) (lf 136347495530520) (lf 11745452195) (lf 11745452195)) (node (lf 6375989323) (lf 136347495497786) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 936853185225162760) (lf 16712130743) (lf 16712130743))) (node (node (lf 29138736029701) (lf 5771837451) (lf 891813893100847152) (lf 29138736029701)) (node (lf 132504104607889) (lf 1116978477548503068) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087635) (lf 9150666030031676768320) (lf 6376087635) (lf 6376087635)) (node (lf 3326231) (lf 7305676342096147333132) (lf 3326231) (lf 3326231))) (node (node (lf 103914386186381) (lf 126453166161996) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622839) (lf 8265123224305089069100) (lf 16711622839) (lf 16711622839)) (node (lf 15504007363) (lf 1035947767908483158) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 891817189756682260) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221798021) (lf 9328836632) (lf 882806692369694746) (lf 13221798021)) (node (lf 12148121765) (lf 94563100622872) (lf 12148121765) (lf 12148121765)) (node (lf 56630151028807) (lf 864791192469504054) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194287) (lf 7305586267904576503816) (lf 16175194287) (lf 16175194287))) (node (node (lf 1695879) (lf 864790088797028363) (lf 909831589339938852) (lf 1695879)) (node (lf 97318390243469) (lf 1080989262411497496) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750412365) (lf 1035951066443415610) (lf 53331750412365) (lf 53331750412365)) (node (lf 210015244697694) (lf 5682263784414951669772) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 47832447049751) (lf 105562444988480) (lf 122058542874718) (lf 47832447049751)) (node (lf 169328347856932) (lf 8412724189696705167388) (lf 169328347856932) (lf 169328347856932)) (node (lf 745501) (lf 1008926169741606984) (lf 745501) (lf 745501)) (node (lf 3227943) (lf 7674737324360576057356) (lf 3227943) (lf 3227943))) (node (node (lf 6375596055) (lf 136347495612423) (lf 6375596055) (lf 6375596055)) (node (lf 12685058205) (lf 9150404814656219037748) (lf 12685058205) (lf 12685058205)) (node (lf 7449927779) (lf 131949851967574) (lf 7449927779) (lf 7449927779)) (node (lf 3162463) (lf 828750302432985110) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548871) (lf 3391859) (lf 7674638250666331865110) (lf 548871)) (node (lf 53330676293657) (lf 1035951066443415563) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744825) (lf 981883680853688372) (lf 141300197744825) (lf 141300197744825)) (node (lf 9076870067985174806694) (lf 9150621011627589025888) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 106507) (lf 810733704162213916) (lf 7453232291282698944544) (lf 106507)) (node (lf 15503581351) (lf 1116992771199516696) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453641) (lf 8412697182392592056374) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445818464107209818288) (lf 6272631650169745866760) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10805715081) (lf 100064886734902) (lf 891817190964641830) (lf 10805715081)) (node (lf 12819243183) (lf 9150395794262824747036) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 1116998268757803072) (lf 1728595) (lf 1728595)) (node (lf 3514795) (lf 7453160222693544607756) (lf 3514795) (lf 3514795))) (node (node (lf 85231410240267290920763402) (lf 5771952139) (lf 936857586895552582) (lf 85231410240267290920763402)) (node (lf 1396146124410372118) (lf 8412535047308448284716) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123160269373646) (lf 119852807929932) (lf 123160269373646) (lf 123160269373646)) (node (lf 3473717) (lf 6125039689778361270292) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3383707) (lf 7674755344256643710998) (lf 1597575)) (node (lf 1008911880453079184) (lf 1117019160485757030) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602263833815416992) (lf 981883683269722164) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040960203) (lf 5682227753418909384712) (lf 16040960203) (lf 16040960203))) (node (node (lf 6346382602072256233604) (lf 1026906483658555403) (lf 999900283084193824) (lf 6346382602072256233604)) (node (lf 96768164659336) (lf 123151745351704) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 105557948629050) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 7674611221371986198536) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 1116992772206690358) (lf 999900283755282474) (lf 10403094675)) (node (lf 11879702701) (lf 8412580074508629049372) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 9150566950839874437184) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303))) (node (node (lf 15944730714125) (lf 136348502523976) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322663) (lf 1116987273641525292) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821457) (lf 1035953265466703948) (lf 17248821457) (lf 17248821457)) (node (lf 3440961) (lf 855777397621211156) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2483200005) (lf 3892510731) (lf 855775199000576026) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 85766739034136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336097181763) (lf 100060390441014) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676909) (lf 7305577260705321746440) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 981879286095626284) (lf 7305658340891777351716) (lf 647215)) (node (lf 26941055131661) (lf 125351037157400) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 125351037075514) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 7453367386077380771848) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537312403) (lf 125351036928007) (lf 891817191635730480) (lf 10537312403)) (node (lf 3959857203) (lf 1035913683047907356) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 125351037075528) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 7453277316283856453644) (lf 3244315) (lf 3244315))) (node (node (lf 103914386137229) (lf 136347495530507) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 8486511174787770613804) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 1026943867054456918) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 7453376399873705295892) (lf 3162443) (lf 3162443)))) (node (node (node (lf 319495) (lf 123154631229464) (lf 999900282681540634) (lf 319495)) (node (lf 15369412773) (lf 1035922479140667416) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 1026920777310076982) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974385) (lf 8781325793804024987656) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 98965375221812) (lf 7453376408669798318116) (lf 7600842271574581133446)) (node (lf 130303739076749) (lf 126452293746712) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 1035953265466703930) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018081) (lf 6272559594774731063308) (lf 17249018081) (lf 17249018081))) (node (node (lf 819742003734659206) (lf 105562445103168) (lf 936856486981271620) (lf 819742003734659206)) (node (lf 101716973740197) (lf 1008892086894460956) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 119855223881800) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 5682272796012252938260) (lf 3162411) (lf 3162411))) (node (node (lf 14966595743) (lf 8456421387) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372703) (lf 1080962874132086836) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808365639) (lf 8855446081551400173658) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 7453205264187376533526) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 909828289865531414) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1117015862219309152) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115557171377) (lf 1116991671688069172) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121098343) (lf 8855473108646722584676) (lf 8121098343) (lf 8121098343))) (node (node (lf 1155211) (lf 85771235573788) (lf 7674611234566125731872) (lf 1155211)) (node (lf 11879637157) (lf 125351036928024) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 8412724203990356328502) (lf 4899512329) (lf 4899512329)) (node (lf 974899) (lf 828753600028393480) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 100064618446902) (lf 7453376409769309945894) (lf 14027071633)) (node (lf 16040452267) (lf 8412535038512355262492) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 1008911876090331200) (lf 6107586627) (lf 6107586627)) (node (lf 3211529) (lf 6272586616372495335436) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 123154362794056) (lf 999910180702109770) (lf 120407194837147)) (node (lf 1396180759362191382) (lf 1116987273641410604) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123160269275294) (lf 131948912230476) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424567) (lf 855771900062990356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335443) (lf 3539327) (lf 6125039693076896153626) (lf 1335443)) (node (lf 2885984291) (lf 126453166358630) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 9150593965840568942644) (lf 5033746499) (lf 5033746499)) (node (lf 16040681643) (lf 6493884492663606050824) (lf 16040681643) (lf 16040681643))) (node (node (lf 774704907278172292) (lf 1116978477548142603) (lf 7305793446681575456800) (lf 774704907278172292)) (node (lf 1400875) (lf 136347495497752) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1080969471201902650) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147447) (lf 882806691161735176) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 100064887291958) (lf 7453367404769078444074) (lf 12013723795)) (node (lf 12953460909) (lf 864776898818342940) (lf 12953460909) (lf 12953460909)) (node (lf 65426780905495) (lf 9150593972437638709312) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178773) (lf 7453223273088327909388) (lf 3178773) (lf 3178773))) (node (node (lf 2214830101) (lf 9328836684) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651925142) (lf 1026915279751970860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564843680) (lf 1080990361923141708) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178821) (lf 855780696156143636) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000343173) (lf 105562444922904) (lf 7231889373497756303386) (lf 10000343173)) (node (lf 29140078338053) (lf 1008892084880637976) (lf 29140078338053) (lf 29140078338053)) (node (lf 11953940561512800755716) (lf 1035927976698921014) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129856897071) (lf 5682272789415183171592) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1302673) (lf 1116987274648551468) (lf 7453250307880231714852) (lf 1302673)) (node (lf 1351106279510458380) (lf 1117012562409111576) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040730831) (lf 136347495612474) (lf 16040730831) (lf 16040730831)) (node (lf 17249018041) (lf 7674737322161552801800) (lf 17249018041) (lf 17249018041))) (node (node (lf 12147990677) (lf 131948912001035) (lf 7674737344151785357360) (lf 12147990677)) (node (lf 12282405043) (lf 1008892084881113116) (lf 12282405043) (lf 12282405043)) (node (lf 120410684874907) (lf 8456339528) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178785) (lf 909828289194442764) (lf 3178785) (lf 3178785))) (node (node (lf 846763051944411276) (lf 119856096297046) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 172627285393434) (lf 9150620983040286703660) (lf 172627285393434) (lf 172627285393434)) (node (lf 125909316706469) (lf 123153758814294) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178833) (lf 8191264177221939052564) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1368199) (lf 126452897726488) (lf 7453376403172240179226) (lf 1368199)) (node (lf 8412526040113556504708) (lf 98960878764056) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 981884780365316150) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7583965233) (lf 855768600722751496) (lf 7583965233) (lf 7583965233))) (node (node (lf 3288473613) (lf 981883684142137396) (lf 828755801064947750) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 774704901707366428) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 1080990361923141690) (lf 62128917192777) (lf 62128917192777)) (node (lf 17248821441) (lf 7231790286609372577804) (lf 17248821441) (lf 17248821441))) (node (node (lf 819742003734659206) (lf 1026926277485690944) (lf 999907981276201030) (lf 819742003734659206)) (node (lf 103916265447589) (lf 1026906485403975708) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332690001999) (lf 1117015860944044104) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309867) (lf 7305586274501646270484) (lf 3309867) (lf 3309867))) (node (node (lf 12819095703) (lf 1008926172627337306) (lf 12819095703) (lf 12819095703)) (node (lf 105565935485086) (lf 8412580087702768582708) (lf 105565935485086) (lf 105565935485086)) (node (lf 131407143526599) (lf 8855464095949909688410) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 6493992586751244533782) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 909831588400414742) (lf 1106053)) (node (lf 106113677893777) (lf 1035953267949748324) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695665) (lf 1035926877187522612) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584129097) (lf 1080989263351119972) (lf 7584129097) (lf 7584129097))) (node (node (lf 1155085) (lf 85766739034123) (lf 7453277327278972731424) (lf 1155085)) (node (lf 11879637129) (lf 1008911876090232856) (lf 11879637129) (lf 11879637129)) (node (lf 99739700883462732043010058) (lf 8486529194683838267446) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1666396739890462770) (lf 7453232278088559411208) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1543675923) (lf 100064886964278) (lf 8191264187117543702566) (lf 1543675923)) (node (lf 1450033) (lf 1008892084880883740) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 105561572606016) (lf 14698569923) (lf 14698569923)) (node (lf 3326217) (lf 7305604284502109274124) (lf 3326217) (lf 3326217))) (node (node (lf 8043492070650799079562) (lf 125353654517832) (lf 7674737355146901635140) (lf 8043492070650799079562)) (node (lf 105015777091735) (lf 8412580083304722071596) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510338081) (lf 1035947767908483148) (lf 6510338081) (lf 6510338081)) (node (lf 3359035) (lf 7674566191972782178324) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1089541) (lf 85771235328024) (lf 855771900465643546) (lf 1089541)) (node (lf 11476967587) (lf 1117024658312331376) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 9150611980239078457396) (lf 15235326147) (lf 15235326147)) (node (lf 130857723052202) (lf 7453115184498247565320) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 385041) (lf 810742500255236140) (lf 8191246169420499304480) (lf 385041)) (node (lf 10994466657705893576714) (lf 123151745384472) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 123151745351738) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 999900281473581064) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 4832313355) (lf 8191264189316566958122) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 1008892084880998428) (lf 132504104607917) (lf 132504104607917)) (node (lf 12618104422856248573974) (lf 9150611986836148224064) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 7305658327697637818380) (lf 3211543) (lf 3211543))) (node (node (lf 88521223397517) (lf 123154631229516) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288719541) (lf 94566456328236) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876195) (lf 131949851967564) (lf 1876195) (lf 1876195)) (node (lf 3162439) (lf 891813891221798932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074117765) (lf 9328721944) (lf 855780696558796826) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 1116978477548142616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 864791189114060854) (lf 1630279) (lf 1630279)) (node (lf 13503521126143398363182) (lf 6493929528659879837704) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433739) (lf 819754091852234763) (lf 104465954013220) (lf 1433739)) (node (lf 103915460059301) (lf 1080987063388209176) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972615) (lf 1080983764853276730) (lf 14966972615) (lf 14966972615)) (node (lf 1941693) (lf 8191264170624869285896) (lf 1941693) (lf 1941693))) (node (node (lf 30238247673875) (lf 136348770959418) (lf 107764891713604) (lf 30238247673875)) (node (lf 12282388627) (lf 8412697168098940895260) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 126450683002952) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195173) (lf 909831587729326092) (lf 3195173) (lf 3195173))) (node (node (lf 2214846487) (lf 125353654517846) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 8264961099116549947444) (lf 12953559221) (lf 12953559221)) (node (lf 125909249589412) (lf 125352782102614) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342673) (lf 828747003898052630) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 136348502523928) (lf 8781559990880253329434) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 1035926877187244056) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 1080963973643862070) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 141303419363537) (lf 828750301493461000) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 7453277330577507614758) (lf 5435957257)) (node (lf 3288719403) (lf 8264916049926136627228) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 136347898544186) (lf 132506252353743) (lf 132506252353743)) (node (lf 3195139) (lf 8191020978444014092300) (lf 3195139) (lf 3195139))) (node (node (lf 18143619751945) (lf 1116998270033264704) (lf 1071967774337515594) (lf 18143619751945)) (node (lf 846777897163571364) (lf 1116978477951549468) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 69825364451415) (lf 1117018059967332424) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 6051225691885624573972) (lf 3457325) (lf 3457325))) (node (node (lf 1318945) (lf 1080983766665396314) (lf 1318945) (lf 1318945)) (node (lf 21475369008) (lf 98961147363380) (lf 21475369008) (lf 21475369008)) (node (lf 135805726941351) (lf 1035947769519194202) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342697) (lf 7305658333195195957270) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3457393) (lf 828759098526138390) (lf 286725)) (node (lf 53330676293661) (lf 1026943867054456839) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421857) (lf 1080962874132201524) (lf 106115691421857) (lf 106115691421857)) (node (lf 1071983720075411622) (lf 8855464099248444571744) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9731907717) (lf 9329164312) (lf 7453223284083444187168) (lf 9731907717)) (node (lf 12282290339) (lf 1008906378532012056) (lf 12282290339) (lf 12282290339)) (node (lf 4899528773) (lf 1116992771199778870) (lf 4899528773) (lf 4899528773)) (node (lf 1153054011731837136) (lf 7674566185375712411656) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10805715085) (lf 98964502642699) (lf 936849888703545382) (lf 10805715085)) (node (lf 7449468967) (lf 8043591149838238384156) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670224) (lf 1026926274868215872) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163))) (node (node (lf 50031738724379) (lf 9328754760) (lf 936856487383924804) (lf 50031738724379)) (node (lf 1499191) (lf 8412526040109193527340) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424664121374) (lf 1117024657037197384) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3375413) (lf 7305604288900155785236) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138823) (lf 3219847) (lf 7674737329858134196246) (lf 1138823)) (node (lf 1008894837821505680) (lf 125352782102539) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 9445602264933595545760) (lf 8412697181293080428596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361844068073544) (lf 1117024657439916144) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 81000834017453136398098442) (lf 981870490002604060) (lf 891813892027105312) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 105561572507672) (lf 12416589961) (lf 12416589961)) (node (lf 14698504387) (lf 1035927978309894198) (lf 14698504387) (lf 14698504387)) (node (lf 1859763) (lf 7231889363602151653384) (lf 1859763) (lf 1859763))) (node (node (lf 5570224147) (lf 1035927979182309430) (lf 7453277332776530870314) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 864776895462899740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1613973) (lf 8412697187890150195264) (lf 1613973) (lf 1613973)) (node (lf 3326221) (lf 6272613637970259607564) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236565) (lf 131950455947336) (lf 8781650087062056714310) (lf 18143888236565)) (node (lf 105015642841239) (lf 1008900880974020652) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821471) (lf 1080987063388209228) (lf 17248821471) (lf 17248821471)) (node (lf 3350935) (lf 7305658332095684329492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 98965375057944) (lf 855774099488931866) (lf 1409392645)) (node (lf 15235080355) (lf 774704900767711256) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 9150666023434607001652) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 828743704423596040) (lf 1941677) (lf 1941677))) (node (node (lf 385031) (lf 864785690750451723) (lf 828753601907441700) (lf 385031)) (node (lf 783720904639398026) (lf 8456339480) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 8456306746) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 999903580008464392) (lf 16577781943) (lf 16577781943))) (node (node (lf 83417800140907063963435012) (lf 9328836666) (lf 909828291610361904) (lf 83417800140907063963435012)) (node (lf 8855301943827497320592) (lf 85770363273244) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087579) (lf 5771984968) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 7453250294686092181516) (lf 3490073) (lf 3490073))) (node (node (lf 88521223348365) (lf 131948912148491) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 8412697176895033917484) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 1080983764853276758) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 909831588266197012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1105927) (lf 119856096296984) (lf 891813891624452122) (lf 1105927)) (node (lf 11611185285) (lf 981879282806915096) (lf 11611185285) (lf 11611185285)) (node (lf 56630687899719) (lf 100060658991158) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911055) (lf 7453160220494521352200) (lf 16040911055) (lf 16040911055))) (node (node (lf 1433759) (lf 864790093830291508) (lf 936853187104210980) (lf 1433759)) (node (lf 103915728511117) (lf 1117018059967332376) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 1080987063388209210) (lf 62127843434573) (lf 62127843434573)) (node (lf 210015244632158) (lf 5903624713299868942348) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 84022336846697872777953286) (lf 105558217064459) (lf 130854635896942) (lf 84022336846697872777953286)) (node (lf 169328347856916) (lf 8486511165991677591580) (lf 169328347856916) (lf 169328347856916)) (node (lf 794701) (lf 1026940568519524424) (lf 794701) (lf 794701)) (node (lf 3260711) (lf 8781541968785162420236) (lf 3260711) (lf 3260711))) (node (node (lf 10805829787) (lf 136348502523990) (lf 10805829787) (lf 10805829787)) (node (lf 12684992669) (lf 98960878813236) (lf 12684992669) (lf 12684992669)) (node (lf 7449927751) (lf 136347898544214) (lf 7449927751) (lf 7449927751)) (node (lf 3211615) (lf 855771900197208086) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 155659) (lf 3424627) (lf 104465953898518) (lf 155659)) (node (lf 87045020344130017658339344) (lf 1080987063388209163) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691323553) (lf 1008905279020564532) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584145509) (lf 1035951068054077536) (lf 7584145509) (lf 7584145509))) (node (node (lf 221195) (lf 819740903148535836) (lf 7674593220167616217120) (lf 221195)) (node (lf 15503646887) (lf 4832313368) (lf 15503646887) (lf 15503646887)) (node (lf 4899528713) (lf 8486484158687564480566) (lf 4899528713) (lf 4899528713)) (node (lf 1153054011731607728) (lf 6493992579054663139336) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 11879456905) (lf 864791188308672523) (lf 909831589474156582) (lf 11879456905)) (node (lf 16040468655) (lf 7084369465202851627036) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 105561572573248) (lf 6107619411) (lf 6107619411)) (node (lf 3547567) (lf 5903651734897633214476) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 9328836680) (lf 999907981678854214) (lf 85232590831888008332066826)) (node (lf 1396180759362289702) (lf 94563100737580) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 1008928926708908190) (lf 123151745466444) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522869) (lf 6272613642368306118676) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3408255) (lf 8191264178321450680342) (lf 1204363)) (node (lf 1008911880453062800) (lf 1117019159478976523) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1597507) (lf 8412724202890844700724) (lf 1597507) (lf 1597507)) (node (lf 15906463915) (lf 5903588682303826657288) (lf 15906463915) (lf 15906463915))) (node (node (lf 702640716170477700) (lf 1026906486276390940) (lf 909831589071503392) (lf 702640716170477700)) (node (lf 101166211170440) (lf 125351037042712) (lf 101166211170440) (lf 101166211170440)) (node (lf 42336231399437) (lf 1008911876090232890) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523817079) (lf 7305703361494888349704) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 1116992771199516683) (lf 891817191233077290) (lf 12013707411)) (node (lf 12953460911) (lf 8486367050803601473564) (lf 12953460911) (lf 12953460911)) (node (lf 65427317907527) (lf 8412724209487914467392) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260687) (lf 7453205258689818394636) (lf 3260687) (lf 3260687))) (node (node (lf 1946378261) (lf 136348770959432) (lf 1946378261) (lf 1946378261)) (node (lf 135802505322647) (lf 94566456295468) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101206689) (lf 1080989262411497548) (lf 15101206689) (lf 15101206689)) (node (lf 3473729) (lf 7305676346494193844244) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4630683653) (lf 9328607256) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 1351717) (lf 85767007469592) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 981884780365168694) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 7453151213295266594824) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 1008900880973791243) (lf 7453232293481722200100) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8456421400) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 136347495530554) (lf 14027448523) (lf 14027448523)) (node (lf 17249018103) (lf 7674728314962298044424) (lf 17249018103) (lf 17249018103))) (node (node (lf 12147925139) (lf 125351036928011) (lf 909831590145245232) (lf 12147925139)) (node (lf 3959873587) (lf 1080949679992700956) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 126450682921032) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277083) (lf 104465953816588) (lf 3277083) (lf 3277083))) (node (node (lf 720662262378037388) (lf 136348770959436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1116998273120780468) (lf 1008900882987483180) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6778806309) (lf 1035951066443415638) (lf 6778806309) (lf 6778806309)) (node (lf 3195211) (lf 7674737328758622568468) (lf 3195211) (lf 3195211)))) (node (node (node (lf 581639) (lf 125353386082328) (lf 909831588668850202) (lf 581639)) (node (lf 15369281669) (lf 1116987273641295896) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 1080963973643829302) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211025) (lf 5903651732698609958920) (lf 7584211025) (lf 7584211025))) (node (node (lf 1187857) (lf 98961147199499) (lf 7674737337554715590692) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1117024657037197336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 1080989262411497530) (lf 53331750395977) (lf 53331750395977)) (node (lf 17249018049) (lf 6493920523659648335884) (lf 17249018049) (lf 17249018049))) (node (node (lf 86871553228934) (lf 981890281211904064) (lf 999906881764573252) (lf 86871553228934)) (node (lf 101716973740181) (lf 8486529180390187106332) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690034775) (lf 1026943867054456904) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 5903633724897170210836) (lf 3195179) (lf 3195179))) (node (node (lf 10671579287) (lf 9329164374) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 1116991671687921716) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61029808365607) (lf 9150593986731289870426) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375457) (lf 7674566193072293806102) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 936849887629803542) (lf 548883)) (node (lf 106113677910173) (lf 123153758814219) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 981883680853770292) (lf 106115557171361) (lf 106115557171361)) (node (lf 7584145481) (lf 9150621013826612281444) (lf 7584145481) (lf 7584145481))) (node (node (lf 1269899) (lf 864776894657298443) (lf 8781415878990712094752) (lf 1269899)) (node (lf 12416508069) (lf 136347495383064) (lf 12416508069) (lf 12416508069)) (node (lf 5436416009) (lf 8486511180285328752694) (lf 5436416009) (lf 5436416009)) (node (lf 811091) (lf 855775197792616456) (lf 811091) (lf 811091))) (node (node (lf 14027202705) (lf 100060658843659) (lf 7674737338654227218470) (lf 14027202705)) (node (lf 12819226791) (lf 9150404801462079504412) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 1026926274868248640) (lf 1794259) (lf 1794259)) (node (lf 3227913) (lf 6493947545257412608012) (lf 3227913) (lf 3227913))) (node (node (lf 120407060603027) (lf 123154631229512) (lf 1071967774740168778) (lf 120407060603027)) (node (lf 105015777091763) (lf 864785691555921964) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610177917086) (lf 136347495612492) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473719) (lf 7231844334202947633172) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 9060286475) (lf 6272613645666841002010) (lf 1597587)) (node (lf 2886000675) (lf 1117024657037197319) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1008905281033994292) (lf 13356277955) (lf 13356277955)) (node (lf 15235375275) (lf 855760904141242376) (lf 15235375275) (lf 15235375275))) (node (node (lf 139275) (lf 1116978478823964700) (lf 7453367399271520305184) (lf 139275)) (node (lf 32438747504683) (lf 8456306712) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436448781) (lf 1116998268757737530) (lf 5436448781) (lf 5436448781)) (node (lf 8523800679) (lf 891813890416492552) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 105557411708939) (lf 7453376411968333201450) (lf 14161207443)) (node (lf 11879686289) (lf 85767007830044) (lf 11879686289) (lf 11879686289)) (node (lf 12618104422856248672326) (lf 1008911878103760960) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195157) (lf 6272640659568023879692) (lf 3195157) (lf 3195157))) (node (node (lf 2214830093) (lf 119852807847947) (lf 2214830093) (lf 2214830093)) (node (lf 9076626847213796245654) (lf 1035922479140929580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913040483) (lf 1117019159478976588) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7453277320681902964756) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074084997) (lf 4832034823) (lf 7453250302382673575962) (lf 11074084997)) (node (lf 55528894341157) (lf 1026906483658555416) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 1080963973643714614) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574767) (lf 5903633718300100444168) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1433745) (lf 1116987273641295883) (lf 855780697229885476) (lf 1433745)) (node (lf 1351104630041640972) (lf 119855223881752) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893198023) (lf 8456421434) (lf 13893198023) (lf 13893198023)) (node (lf 140754200477880) (lf 8191246156226359771144) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 12147925125) (lf 131950724382778) (lf 7674755358550294872112) (lf 12147925125)) (node (lf 12148170915) (lf 1026906483659030556) (lf 12148170915) (lf 12148170915)) (node (lf 122060489244874) (lf 119852807929928) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211553) (lf 936849886958714892) (lf 3211553) (lf 3211553))) (node (node (lf 846764701413179532) (lf 123151745466379) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 172627285327898) (lf 9150666019036560490540) (lf 172627285327898) (lf 172627285327898)) (node (lf 130307497435301) (lf 1035953265466703958) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211601) (lf 8781559987581718446100) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 131950455947288) (lf 7674737332057157451802) (lf 1630343)) (node (lf 1368103) (lf 98961147199512) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1008906378532192310) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792661942320) (lf 7305604282303086018568) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5435957261) (lf 1008905279020367879) (lf 855777398829170726) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 7084324429206577840156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 1117019159478976570) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1157561459784024256) (lf 7305577262904345001996) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143619768341) (lf 1035933476740448320) (lf 1071965575314260038) (lf 18143619768341)) (node (lf 103916265447573) (lf 9150620974244193681436) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701911) (lf 123153758814280) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375405) (lf 7453160227091591118868) (lf 3375405) (lf 3375405))) (node (node (lf 14966579351) (lf 1026940568519524359) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 8486367063997741006900) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143526567) (lf 9150612001129799385178) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 7453223278585886048278) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 936853186164686870) (lf 1138821)) (node (lf 123705863938193) (lf 1080989263955099748) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197695649) (lf 1080962874132316212) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121000009) (lf 1117018060370149476) (lf 8121000009) (lf 8121000009))) (node (node (lf 42334217805837) (lf 85767007469579) (lf 7674638256163890004000) (lf 42334217805837)) (node (lf 12416508041) (lf 1026926274868150296) (lf 12416508041) (lf 12416508041)) (node (lf 12175202411205714526218) (lf 8855464076158700388406) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2023651) (lf 7674593206973476683784) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 981884783653765174) (lf 8781559997477323096102) (lf 1812111379)) (node (lf 35737416622125) (lf 1026906483658801180) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1008911876090413120) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 7453178237092054122508) (lf 3178765) (lf 3178765))) (node (node (lf 981871590655615114) (lf 126450682888199) (lf 8191246189211708604484) (lf 981871590655615114)) (node (lf 135802505339063) (lf 8855301941074556616748) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332689952801) (lf 1117012562409111628) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391803) (lf 6272631656766815633428) (lf 3391803) (lf 3391803)))) (node (node (node (lf 872488965) (lf 94567060045848) (lf 7305631313796454940698) (lf 872488965)) (node (lf 12013838499) (lf 131949851967499) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1026919679543509044) (lf 13624729795) (lf 13624729795)) (node (lf 129757540335786) (lf 5534689829625983565832) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647185) (lf 819749693805658123) (lf 7674755349754201849888) (lf 647185)) (node (lf 10994520702000933650442) (lf 125351037075480) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 125351037042746) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 882809989696618504) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 9328721978) (lf 8781559999676346351658) (lf 1220629)) (node (lf 12953460881) (lf 1026906483658915868) (lf 12953460881) (lf 12953460881)) (node (lf 2040033) (lf 1026926276613275712) (lf 2040033) (lf 2040033)) (node (lf 3227927) (lf 7453232280287582666764) (lf 3227927) (lf 3227927))) (node (node (lf 103914654638235) (lf 125351037075467) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416639157) (lf 981879282807259180) (lf 12416639157) (lf 12416639157)) (node (lf 15369789635) (lf 136347898544204) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 909828289731313684) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221601413) (lf 9060319256) (lf 7453277323980437848090) (lf 13221601413)) (node (lf 11611185315) (lf 85770362912792) (lf 11611185315) (lf 11611185315)) (node (lf 43435608825923) (lf 8265006136212335362102) (lf 43435608825923) (lf 43435608825923)) (node (lf 110621361578709332299202606) (lf 828744803935240200) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695883) (lf 819754097556504628) (lf 909828290805055524) (lf 1695883)) (node (lf 95119232770189) (lf 1117015860944044056) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 1117012562409111610) (lf 16040714439) (lf 16040714439)) (node (lf 17181802684) (lf 8781559980984648679432) (lf 17181802684) (lf 17181802684))) (node (node (lf 30238650343447) (lf 8456192011) (lf 108864403341382) (lf 30238650343447)) (node (lf 819754100241744018) (lf 8486484144393913319452) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 999919527894007962) (lf 131948912230472) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227941) (lf 999903580276899852) (lf 3227941) (lf 3227941))) (node (node (lf 6375612447) (lf 126452897726550) (lf 6375612447) (lf 6375612447)) (node (lf 12953559213) (lf 8412535051706494795828) (lf 12953559213) (lf 12953559213)) (node (lf 1062975421309026468) (lf 1117019159478976598) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3359063) (lf 855768601662275606) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 136347495104523) (lf 8191291202118238208026) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 1080962874132037656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126457193447558) (lf 1116992771199696950) (lf 126457193447558) (lf 126457193447558)) (node (lf 141303419363505) (lf 855771899257683976) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3288604689) (lf 1080962874132037643) (lf 104465954029606) (lf 3288604689)) (node (lf 3288719399) (lf 8855211860285916020764) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 105558217130048) (lf 132506252353681) (lf 132506252353681)) (node (lf 3219847) (lf 8781316788803793485836) (lf 3219847) (lf 3219847))) (node (node (lf 1261025489527685140) (lf 105561572507659) (lf 999913478834339920) (lf 1261025489527685140)) (node (lf 846777897163571348) (lf 810742495758942252) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 69825364451407) (lf 125352782102600) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 6272586620770541846548) (lf 3178801) (lf 3178801))) (node (node (lf 35736342749209) (lf 1117012562409111563) (lf 35736342749209) (lf 35736342749209)) (node (lf 21475368992) (lf 98961818452020) (lf 21475368992) (lf 21475368992)) (node (lf 131407143297191) (lf 9150666044325327929434) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162479) (lf 7453232285785140805654) (lf 3162479) (lf 3162479)))))))
set_option maxRecDepth 524288 in
private def p39397 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13da9a3c59909f54d161c383f8a68700fc0525341a5961dc299fc0fb09864cb299dc4bb00d210d499d533d80d24cee2468472a67303ec26485eb26594cde3ea84f8a5a30c0c96847338e66033a99ac0cf0e5220943898080a66701a40bd8168a663035406d80aea3af167c8eb532fa5961f62996c48f0e0701a4381532b8e52033a925d24b0655495e92b827ea6530554294480d9052203434e532180d24c82993d2cb0f0511ee21b847aa64b03e4991c06901094c86021807ca63f05ec07c82ff00294a8e0349288a4d301a4022849500fd1da62cf84fa802b01a495187ed0ed209f400a800724d14a8e034871b0e864a8a94ad29505054c7618692e8a6374a643a652798036033c93c86fca6331fb43ba5317873a487a98ac12b26214c4e0758508a62301cc0fb816e8f7320543dc530f847a0bd2986c12b25b51f1e3d387c6a6171cac06751d7819e13ec8eb8728a6130c3c3435307a59a083a982c06901e2028403f9303a5961c8a980c30d07e90aee04882baa5ff20bc3cfc8290f3d4bf694c8758a5f720043b952f983e20c5c1fa52f78fba1e9c39352f58eea1fb439252b9812a042417292b8a5e7206c3d6521f88120fc23ced21f0f39206e40e881a8e631cc406752f18fc61fcc41952ef82ee0d9a8ffc34d06cd1db63b691ff064d48961fe92250f3948e691c8364a5db1ae42bb86e4a5d70d341b252e983e20fe2973c78f0f66208c8d952e58f1e1ecc41186cca5c70d3c1ea52e1820e4912415c82d105648fa96fc3f903d610b296ec4d501d91c1e0828706a5b701cc0fa839d02d94b66205810d04494b161a692c4a5af0af406792790edd4b56412876ca5a70fec19552d1819e4a5492852cf902a1d92966c7592597205438b52bd80da4af2964c17b041d4b1e03580cf252e05aa962c365048e0f52961c82d0f394b0607483f8a53f1dbc94f8328a57f01548ef52bd808201f2390c8270e41493692683288163025405852bb8e521db4067818b057d1c46388882b0dc94ae602e80aca55b02440368237255a0af43b192b7904e1dba94ad2950ec94ad6110842ca523025402e80b1821602c23e0c06d25591c1e04a805301591bee3b087690df61c1c38987c525211cb639680ce8e07033c394872d0df61c0c38987c125234a4404052b3902a1f02958c76125594abe3b487ed0f894ab611b827ea5570b2405852a9886a14c423b52a7822a4a962d7822ca54701f40028166a54302841938721253f209c3c0529d81364a6e26780eca5274a4c0675299902a1cfa94bc73f252b205439652938e5e47d40b347858e0e1e12948c00908e54a3e02e928d812a02c2922c095038e491239dc8250e751bfe03586fea51701ac02180f902f64a2603e9249819e4924389528790021d3a942c3fb25070e1c1f85281812a02ba932d2650ec149fe0f08166a4fb20943b0527b904e1d2a3dec8250f7949e6413872aa4ef07ac93ac30d081e0fd2939c755042149c610780cf24921d520cfc097033d49be1fc830d085949b60f5840b07e91bfe09280cf0e521cac39686fb0dfe1c0c3aa874b0e7e08440c7856f02d149ae095816c8e831d044008766a4d3059c03e92678e7649964128712a4c71d5c930c8270e6d497e02991eaa4bb025402980b0a4b71c1c3b45259844216d292bc769019e1c1c3985255873a494e20583f08347025c0d15251846e09f20d1c1330345493e193924d819e492e3bf9249904a1ca2923c4390bb1491602d80aca42b0354903c0d707f1201e1e286d68e171c2c403479b84da481a1f9c09703450fc61f980e707e11c3e387879a848f48543ce4245848a091c355524384ee0e3a920d223246b48d4415523f8d5e1b92908d2110f3948f61a6923b8d9a0d9c91cc8190f1320a43c4470990361c2491bc7ad07f948d638888170d9948ce18e83fca4630d541bf522f83f20fd4916c0eb0b2948ae37586d6a4531abc3665227a3e200ea912c7110f51488e35d86e4a44308341ff521f8e221ea41ff521d87fe486e1c892198f521e4641687908f171e2c1ff87090f59485e4159215905a1e1a909c34b06cd203e0b183908e8f203c34e470d8e1a1d1a908c82d102d483e384879507211f7e41687de868b20743c54333868a0ccc076520d82c614e2285c313058d140628080d90a15482e35d838e85bb08f416e82c6a4130dcc0978158a3a710fc8e95207878e48161ee837ca40704ac0ac4db5a40636d4307861b1b6d36d66dd86111b69480e6d88daf0c2a36b2900c3290ec247fe412877ea3fb0f7c36f51fb81b203a411351f980ee11ea8fbc7c323eb20043a051f381be039401d51f1847e090435551ef80ee135c23d51ed86f205628f5c071022a02228f4c10d03d208928f3c6870d220c3c8f2c4e101d9478e26991e183da163a8efc10d0fcb01c4044422f904a1f92114c22f01aa08a28eec4d30a11476e0898346a3b313dc3de91d7904a1f528eac30f0cd5474e04d84d7095147462d986dea393026c21c91c8a39f13442c8c077086e11f22c6c59101d216328e6c07109a211f28e5c071022202228e4c4cf0951471e268847aa38b0f9c36f51c387c21b7a8e0c243058d46fe2ff91aca37b04c409d81d0a3771b8c40b91b9905a20aa8dbc6b30d9946d609d819ca3671ad436651b18a32146c01d51af869e0f4a8d6c24306220a4a8d5c32505a5) (q (ReplayFast.packedGroup 6 0x495e0369256a52b01b494a528b81264cfa416c2ff26711bee03786fa90530774945482781fa4d223b4c4bf0ed120960499354903b13149544815811a4c12409c1dd26e9204603b936490130774999480583ba4c7a401c4bd2679200604693428fff0c0c956408180d2020203ec06900f9020e034808280ff01a403f418d811e063213ec06d04f9029604680a4857b024415e418f811e063a0c8c08f032111ce037847281430234050449f8126127a238c06f08e111de037847688eb01bc23a428180da0a02141c06d050505ae035816a82d301ac0b4416780d6059a24ec0930939028e04680a2814f023405342bf81220afa250c09309411d1e40e87468fc320743f04795903a1e523fac81d0fe91de641487788e032054380475f902a1d7a39cc8150e711fce412932a8df3209437c47cd904a1ffa3d9c8250f991ec63d987b08f4b1ecc3d2478f8f661e3a3f8c7f30fe11f8e3f987e28ff320243fc47cb90121f2a3fbc8090fed1c1641687048f4f1e9c40247fd8f4e1ff23eec7a70fb91eee3d387ba8fdb1fb440147fb8fda1fea3f5c8010fd51d6e400875a8dfb209c37e47b7904e1eda3aec8270eb91a76409869c9017204434e470590161a7200dc70500351c06380801a8dfb1bf400d46f98df2006a983c0f900d24c1a9c4c06903b603ec0be8041034e4c1a928c06d24a149fe092806b24fd4e1e1bc806102b14aee0ed92baa663017c99852d983d64b62285c0990a154826030920885bb026416e51c780ee471a254c09b095102d604a80b4a37f01d48df429380ea0a4a163c099058d470604c91c082eb01cc0ba40ad812a02b2059c095016505be039816ea36b025c8da419d812e06720cdc0970335068604b81a088ff01dc23f448180ee12028f7c43f23dd4e0e02c91dea35b01d48d64775838e02ba3a4c6710cea447c88d808986364b72042c085221e453c837913105fe023c11b936b215e03fc0448f5d059a06a415e87750fda1c94050803f00921d247614089a29e4dac857906f01123b0c95e93791f8d1db63b682bca6f304ac0b8c07302e14af607f811f02fa069c02092bd0e6f1c54413873702910226029810500e602229b5c1e902e701cc0b95307a60e01f297dc1e924d701cc93552bb811e047c0d3818ca563172401d52ab85ae1e343bec8090ef9491602d9280a3db03ec95e416d80e607a40b6476f80da1dc49bc876ea3c7478c0d481a71df1478e79781ad1f351d961528f348ec30af43b78775104e1fb43c08725064e02841fd93568ea30b341658f348e9f167c88e4085810a1cae887914f20de44c417f808f046e1cac85780ff0e963d7416681a9057a1dd43f68725014201243a4474b80a604143f2472b89063d743958749a1ca0a948b0472b85fe023c11b82cd057a1dbc41387810ee220543af80f500924ab4194860f04b9120e02991de88fb16ac8f1445fa19e09fe1529104819f014c0829280810b117c887914f20de44c4761901d00da0bfc0479161046e03ec0f0808502f605e48578fc7020e1d22042c47d03c203ec11b808f05fe01b40428482815f025408380ae810b09fc7e3805b03c203ec11b808f05fe01b40d281c7215e1c5c04280cf0216125c8c9471783c203ec38b88150eb213a62b08210819f03ec042873f057a1dbc413872b0eae1e040678211065212e42cc84e90cda14248c9473f812a4aaa13fc12501f608dc04782ff00da010495e8713104a1be43b092bb003609fc25c842f08d6462c03b847a88fb078407d8237011e0bfc036847d215e05ec39f81a50907120c95682bd0bc61dc43b78815104e1c5c395878100fa02140678329008a119497d4483812a0b2416590e500ba02d223dc06d08f6120c38985e3104a4ac223dc07d008a11ec8c2473f82f604940f0808f00da063c3a6874b102a209c38b873f0eca1cac3ab807d010a4ccc13f80cf0422011423185e309d21d3a23ec1e101f608dc04782ff00da041c23e81791f8e1d260e39245270a0b248ca82bd0ede209c395878126d60c9c9c1919288fb04940f080fb046e023c17f806d0e924ab415e85e30ee21dbc3ba8815104e1fb438b873f0e561d4495e932100fa02140b480cf031e3f1c872803d08c612e40d291ed231600a401b847c8e93041c07d808f012a0b2416592e121ca3f1c02e92bd015a1c4c0d288250e92063a9c2c1ed0b52089a9c1c3fb0b5e08a29c0c42f08d6178c25c937fa2a64df603b848288bf443c8a7906f22623b0c80e8f5d00da0bfc047823701f60784092803f059a0af495687710ede1dd42f18815104e1fb438087170e561e04392801b0102033c19480a5089a117c97dc4eb0e9f46148c591cf232510ae97d874e884710ac36d84228fa71e9c3e9537b904a1d229bcc815104e1d7c3b2878104ba09fc9bbc60f06514dd608e817702cd4dce0f480eca6e301648e5524b819e19cc925536f80ee05ca9b6c06d04fd4dae08184bf019d4da62d782268e5f1cbc067536780a604149465365822e13440765363822e4d8626980eca6bf0cbc076535d866203b29adc67309f14d663de8712a6af069411252fda5fa08529aac43509414a5694a80cea4a30c0c9285353822e4d3a9a8c7bf0f9f209c3e7534f81320c24076472980d2033c39488250e2602040039256a69b044c1135297819e4a5c0b4534b80ea0c2c07653498926) (ReplayFast.packedGroup 6 0x1b417e80910ffe0af43b6929f256e0fec98593b501c60fba9f1c1791fda42a49e3c39d274b07d40b94fcb815e120c13f80851f9642a4036930d1fda4eac1c3930d1fda04940f093d9210e03ec17e8091278e035c06a80d9274a06949f187130e764dec3f981690af7063c2bd85430b2e43029f1c07d008a149c85b53a581f64e74164845f27494f1e02e93b7039a4d5694682ed26a94ede9ce93af85da0bac9aac40d0dbd3f2e057848327b2421c02e827f046e0bf40428f9b023e47b402087130e2a49f496a926104fa0af41c382c90292069490a80ac815f120c07d827f046e024404281eb020e02bc7e593b7020e07ac07d82371f7e4f1c86f805d275e4f8c9aa822ca7c70174083809107f61cfc3b653e1a3e209d27e5c10703d6102c116822503963f2c08385b127bf4d9436f536fa59602029aac5b126aa1b7a7e5c40b046e0bf47e5871324fa3f36941827c9f9707ac083840b044a071c11685af01f63f2c020817901023f349ef848d05963fdc876839d26dd4f7e11b87ff0c2e4a7a7e6d3c721e13f2e07d82371f463f4c16580430ffe4a7c04085e30ce6124c2468fd71f963f349eec4df0b214f6e0d28148a7af1d8c95b93d38e7e0af2057d3d727b601743ba80af1f7e06949e953dba7ae437c9ecc0fb05fa0b2c9a053d7820e07ac2058225034a071c995810726ca08940e5822d27ab16c436f532ba6560b2c7d193d3823e4f3e8f680410e6d4ece3828786a65703ec11b82fd26820af47d18771259647b2241c27f05fa0214241932b1e5e3a1416680f527654cae995810301ea38f47b493711ec23d5411b82fd054a1d4479a82bd00a21dc43af85d104b94cae0f5823701224cac71e82cd0eda4a7c1fd8675254e3b6a995c10d279e4cac9e8c0570fc94cae17e87511eaa4cac86f53cf821a08dc17e82a525b21d440d282bd26321c943f2803d00aa028477c93c71e694f267b4938f21e1120e241874b1d0946a62f592a90f81120e13f80850906040c8d48edb1d72041c0f5840b254946a68d48084a3d717ac8b851a980a6041c39f810703d6014c0388103012a1ffc8f585eb0bd2468c9dd91a88907041c042827f09061dd472793c71d26017439f93c8a79b166411653cb873a0fc29e4d3af00ba041c0f5823701221db494f83fb045a19d476d935523a14f1e11b82fd059601349e2c76f05794f0e02987e4a78310c423953bf89a24df29dec1c725014ece99593b2a7770c6c179c4df01d90bbe17986dd05dd4ee632382f0a76f4b840e382c90eda0fec112529f85fa4a7c15e53b58972194c076831b21854ece84382a521514ec618d83f4a75f017408382eb039602b29d6c10725194eae928874124fd4e6e18d80ec90171f8c40553978e7649fa22fc3fb07dd09fe13f908d01fe021422f8e9d27363cfc16681a9007e0284391910525964e5c03e8fa902f64c347ff539ba73644129d4c21509da0caa9d3d2cb26454e9617e8091064e1db43c1800727474b2c03e53a183b6069c0209306a7374e5c7d4930d27363ffa9cfc43708b54e6e0bd80ff27360b249ce81a50e2e01f402291138a4e444a38bc12502f6076c389937b0e2e063a9cec05b01694e6e0bd806901fe076c17e809103564e6c00382bd0ee24adc965878126164c8c19484b909d619b488d810b0a094e6e0ed80ff02f604949ccc07d0e261c649bd875b09d2063a206c40d07e14d0611a8043057a4d0403e539781fe069c0be811f272b01049c9c73700f9117e13f908d01fe0bf43a58f3f059a06a49c7845ea723191c17a538f809208d49c6c0a125ea0af29c5c091059608d43b647498af605a213fc0850e9209fa88ac387073a3ffc0bc927e84ff3cfc07a82cd03d64e2c86791151f5206b402380a10e464b2c13f8e9d00fa05e48828fff270f0e740b95115a20a3cfc9c590cf01ea0b340f582fd0122102c98682a51ffe3a7403581e1007e4e3406c8115223644540d280a10e461c7c39292cb0fe61e1404084eb0651445688d82a51d3a3cfc9c38229006e149c2d4911323f2447424984b5222a14c46a3538d807e01ac07a82cd05fa0244112822d034a0284391871f0e4a4b2c3f9878501020ca427585af22354e2e07a82cd05fa4cae0248235057a4c64392932aa67f1ec41ff4749a67e02143a49104887710f421d86aaa6eb078c3f9536580ba4d56176928c8e930e1c1ce87751ffe3ea43a48e9d01f605e4020934980fa499c93f533fa67e44129a1c31b07ed4cfe9298084a67b1e443c353398ebe1dc23a4c071020e02540f582fd054a433c1658235009a1d2415e8771256e1d7c3c0825d06521744081911326e2446a042d14f010a44c2999c1150a05492692491eca65706c4050472b8ac6028a1dcc12b270d0216887872b010a0e1c1dc531f857a1dc49679250877308dc17f83b9057a0b347ae472b8e56453a982c17b24fd1cae3959130a55f16a42d7913d097e44ea956c73723d91dd602d87748e57443c17f872b00da02141c38091046e4ab4761906f215e03ec40281db257a494480e8fc70ec6496c95b8731057a0b2c872812b00b6025498891950992462c8b0812b00e60e8c1cc85230d5647c4221803aa55b08dc17f8387020e49443b192b7057a0b24165928f21c90ee63b892cf04f90ec61d886a307714aa695784728dff078c37f476d85fa1db2950c08d2541))) (q (ReplayFast.packedGroup 6 0x48541764fcb8aba165a3b3c17b0fe61c4c03e80450ca7149c89a447da0ae047c020847d2126069c0be92ac88fb194c89d810b0082415c08f80fb011e0bfc03681eb0816495480281e102f24d248f683870e264dec3f99343227e133489e85ab08fa1d9c115465381f6415c04782ff00da0254329909303b605f49c491ed07f61c4c3f982ed0ec3035c06a83f48ca703ec82b808f05fe01b404a810705da495480281e102f24922176d3d3097a01dc89b42eb85da0bac36f440d8ee24f9c94c838724fd051e206810b22b61d2c04293f90ca639e40a38f8900b64c347f081dd0e7d194e206810b27f2456c04286530ec2016c0ed810b0e7f1cfc07f810b046e01b417e8091057a4a7c95b866d261612e42824761a7f64cac02e810b0e7e3f2a206c761020e456c3a5808527be103473c9079204a3e249868fe102f64faa812c0ef01aa035c11b82fd02fa47b4389871924fa4b549da875b04fa1f0415f83fb0d7e0d3c1ea87a10f2a0e442d081b503ba084a206c761020e4f7c8ad8085081a194a38bc7130e321c6c3f993b50eb61e141fd93a889d74ed4389440da76e4c34206817b205a149c812804501de035406b82fd092e19d49698080881b4edc9f5930d09d60b249ec805b01de43c48168379100a4e741c381a5039a1c5c03e840d008a1b7c8d085d704ea4ff601c845aa76f03549db93eb02fa05ec9c38f76a7d703bc06a80d705fa125c33a932325a71c4c969871aa7bf02bc82051a38e7e13ae0ed80ff046e01b417e8091057a1ffc2758771256e178c965930b264612e4232848123454ede95e8fd28ec3456c3a5808527f21d8473c81471f124c347f0817b100a4f641c39049276e07349ef4147846e0bf40be804123da4f643898715209249f496a926100ba09f43e082bd057e1afc16492c5069e02b41ea81a50f42051c3ca811d07211d869fc915b010a194c3b0802100b6017496d932b02fa05ec7bb44eb85fa024415e929f0ee24adc965930b09d64c8a995d3d92656069c7d14761a7d64c3407f823727fa05ec81686750ec14ff698680ff27b23f2c16480ad034a07349ef90f11fee125c38b9322a7bf4c3407f93df2646125c8169365100a1b7c1c3840ca7bf08dc17e871324fa09f41c393dea7d707f49f593fb82fa05ec9e38f76a7d73f2c16480ad034a4fac99553f9a2b608dc17e874b010a02bc73c904103d6102c1128775034a3e249e580411fc205e408e93d923da1c4c38a92d524c20afc9628146a7ef0bfc2f48671240348049b6515b84fe413a8acc4bf22b607e48ac53f38a6205aa8adc4b9098203b418d915aa7d317a42f5915b2776454a939c7f324e54f4e25f93d303f244f299bc7f3266d4f4e25c84c101da0c6c89f5355806a09d298fc14b04c200ea276c4ed0421194e057827f010a4fa432980d701aa0364082810b1db603fc0ed823700da0bf4048931f0e62496c9a2827ca63f12fc76e85970a461572329c08504fe02bc9f493f300b603fc0ed823700da0bf404893d300b60bf43298e93263e073439f823705fa0af43b892cf04fa0e1c9aa531f80b608dc05693b705920e1c98f4653897208dc16587ff253e178c33686531dbe4fd618d866aa7374e6c9e953df881a4f7a9cdc4b9097e12f42608edd1da63b7c0fc807727354fce02d87e4a7a71cc498c93d28aeb15d42b8931b82d24c6c0c753f18b4a163c8fc84410ab94f9e0ed87730eb64f9a9f7c4b91fa612fc2608fd51fae07e49cd53e9a7d203540828e4f27de05dc9c38e66a7df035406b83f927db0e1c1ce93ab1ccd4b4e3c292d327694fa60fe823705fa4fa49f682bd05920b2c9e18e4f1d2605dc02e8e67015a0e740e883e107e14fb611b82fd0ee24b3c13e83872786393c0bb93a51ccd4fa611b82fd27d20af416582c903fa4974749805d015a4fae0e886dd07ca18fc2de85cb04e94fa611b82fd0ee24b3c13e838701fe076c3b9875b2786393c0d393e7841e49b61fd83f08ec31cfc94f4483838e0892057c27f046e0bf424180fb015e1d8479782cd007e0af498c872527cd1d86057848304fe02143b080d7022a03ec11b82fd24da45e47aa82cd007e0af494f877126324b2c392808109e220029f3c8010ad602829f2c1eb07e94f8e03e803f1ea94ed611b927d1f9b09f47b5c38707dd1d86057848304fe02143b081eb01f608dc17e857b1eaa07ac11b806d0122102c986822d1e1a07842d785a91ed23dac25f873124b63f329d3d2832755494e24b85af1ed13f2e07d823705fa1ffc15e929f0ee2185c9d3476d8bc64df47b14761810a07ac057848304fe08dc2bd8ef90ec20e1c928925b0e3647b47aa8179073a3c323b0c27f046e120c04281eb0af602bc9298f548af703ec17e8091059a00fc3b040af890603ec13f823700da0bf40488085015e3f2c9f18f9b21524c342bd8fed01ae035406c810b03c2049485f83f9070e49443b1925b24f64adc39882bd097e0b248608597273a1d9e2a1876c8af702bc042827f09063f2c9f18f9b261a3fb40f0857b01d207e43b390c08edb06940c7476780b603ec946823700da0bf404882c9057a4a7c95b866d261612fc28290be8af74c347f6812503c2016c07d823700da0bf4048876d070e49443b1876724b649ec95b91f50e620af40b584b9059202b40d2857a8edb4c347f6805b012a03ec39f81e1046e) (q (ReplayFast.packedGroup 6 0x3ffc9419304a22b445488252bd82120174956c2e52519445695e81471d3a413c04292ad038e3ea408f8041222a4b4e39a8148a59b0a848675115a09e106c39d910f061a07ac88a83eea57b0694956c0850212443c924c40f23cb07ac1124147828e44128e5c30d03f24d8a8d1c1f90af5456611a82bd267209728abc1a500a6043c94051538cd645462e1863ea28f10c42384147854e02160a38085228d44d62649256a24f1e9c3b5408983ea01cc04450fd86061ffc3e082c924b602b438d803d010542760b7905f806e47e2805c38724a13ede10880a31e9b1c843ab4085828e02148954eb189c24fd2392c2ff0bd219c432e457b86364792273c5bd0c7d0bb639c872284ff170c30440af8c8618fa042c14720d209fc11b82ff010a0b3415e93190e4a03d4048806d028e02bc0ed81a922a61cc42bd80a700963ae48b5937122f2139c94f4085828e41a40a38f55015e09fc0a380850e963ae4176817d02f63efc80a873f83ea1c5e095816e89db4b3410842ed85da076c07f84ed01ae035408591790e2e01f4022852722d51c5e07f809105fe01b438b44ed85da016c0ed873f234511f626e91f885db4af47df4147810a051c17690fd20be449c7a6808f08fa42740ed80f322a23ac489a803f09da3edc9869159201513b689a84ec8e5703cc38a87210e5545467a690fd0606417c84e81a901e61dbc15290da8edf0b3c9c7447da24e417c7a681eb081611f475880f1007e1dbc7db852722a20c0c24a80810e2649f49da87c101ba038c06b93e88edf102c27681792796402a2bdc03f01e24e32276c1ad023e00fc078939288fb102c0f5912706063d3408682a525b208b486d81a5059e4e3c07b85af22ad0bb60a3808504fe0bfc23e80ff05da415c78f8237059a0af43b892cb09da3e249868fe10af639e401f817b00f915ee07f9057046e0bfc78f82cd057a0a9482480490edd13b607f81b3008e15ea176c2ed09da3d1c8e5817d02f63ec49869004a39700fc0d481db01fe3b3603e87150e321c843ad876d8146159c1084765869a0f4a276c2ff046e13b401f915289db4af477c930d05fe03fc04781db1e1a049423780451ec24af42938ef888df05ec11b806d00fa1c4c39d927d0fe61be440487c1097210bc237876c85db03fc2768f471d5606a415282ed009243523a8c4b501450bb617f82a521aa08cc16882ec89db076c07f82ff046e13b43b2803d000a3b343a892ac9d9b1d940bb91cb1c7a393c02585271d99472e002803d046e076c07f82ff0ea31d4416681a9057a1dcc98c92870e4a063c2b180a68ecb08dc17f91531c7a1d949e38f0c8ecb0bfc11b915302ee3be402a87518eca08dc07f82ff05964e2c15e83fb0ee21f9496780d701aa3dac92844ed846e0bfc0368751249200f495691cb09d94ab671e8e67008e4c3472744ed81fe13b49868f0d059a06a49c782a51fed13b607f81fd09d91d4611b82ff249200f495691cb0ea14abe2f58f62a55b03fc71e82cd0352103415e4751846e03fc17f82a50ea24a7c95681a90cea4f22956cf691e6a0b2c33a929e89db478c95684ed008e1d92276c1fd23c6076c04780ff1df23f4c16682bd253e1dcc95b875b09da4c2a956c2cb271e013477c5249846e03fc17f91531c7a1d9411b82ff05964f128a9c0ff035215ee166938c88fb09fc17f8147010a11f482b8f1f208208dc16680f503d60af43b8931925961c948a98e79007e0204400929f09e215ec08a9078a2a70a9496c9049034a4e3a23ec27f05fe01b40a38085015e3d1c84980f503d611f475591532492194e20581eb011e07840bc8fb1254e3d1c01f913b255a1fcc38980810926194a956c1eb09724abc25f85952279454e23e8eab03d603d417f915324934e1c8025153807e01f4389840b03d6023c03681e126921fcc1c3915322760454957822ca3db06b40a4515389824d0c89f447d81ea0bfc15292d921aa069411982d100920bb605087230e4a1d7c967878504ba4ddc9b6427fa09e09fc87c4147810a1d2c0a390fd20be449c758847d213a44d4176915322ad46861b2915b8f121eac1fe5153a26a03e40ed808f22a601f438a926122b6402c9868fb7023e069c0a4515b811e45660929158a2a7042c181823700da00f40229151251a0b2415e87ff0ee24adc2f192cb2616473c991846522a54566181823700da01f4389927d0fe61be49c087c0a26b05f40bd8fb7261a402a176c0f903b6025489a900b03ea4c347db804101f2076c0478303274201f41fd871305da035c9da5135824a023c89a804522a24564389849726454566181806d24fa1fcc3e084b9097a178c2c89152a26b0c0c11b806d00fa1c4c93e87f30df21f0425c84bd085e44d223ed05f224e49543ba900b1f6e05e4020847ca1e305a48fa801a88fb023c0f0847d081643c289ac5e326fd43c608381eb0606025487880830e2649f49da87c101c64fa2878c107091e454c2d7902589a2140a3b3c1070a0911f6205810703d602548ab82ed81fa0c0c036807d0e264ed43f980e322b1051e3a58085028e43e482b8eab00da0bfc04780fb08fa3ec4986900503c204943ba9093100a0e1c176913b0ece435402d93af01611d9e0bd806d04664c8402188290e261c5437e84b90e7649f4217816926da11b42f1937d226d0bb6986900520ae078404780950ece) (ReplayFast.packedGroup 6 0x1a7c36b446586aa0df2206c185010a3aac1e8c2a7225506160c68085081a06141e884651e3e00fc181823700fa1c4c96a859088cb0f448348109061a0c0c20482a120924c84232871303b24ed2232c30d06060244036934126420b2438983470fe64ed483e81f920f50f461e881db03b20c3423d84651e5e00fc03e871324fa4d14928446588f611bc1e881d9061a0c0c207846488f711bc1e88f6303b60764186830326421c4c9da840f215111be1e881d9061a0c0c20493b50e264c8403e804500823d821e8c47b08de0f42272c4bf0fe50f461e893e30e321d6c38a87211eaa42a401f81a90ed911be23d83d1061a0c0c20781eb08cb4ed438993e287a30c34204931709ca0a8411b830308ca0af4237809100da13ac38987190fe64ed43ad81f9210e0f447fb857521e511be181809100860b3c7868f2f024a11ba275d32100fa00fc79a44e5a62e1024186830303d64ed41f782a10e260e1c99093ab1fed11ee27583031f461c4c11b92d5057a0b2427290a91fae11ec7df4fd78212413a3a4c07303ea03b2272cfa30e2649f4928838706061f0411b92d5057a0b2403680910fe64dec39d8109012a0c342049317068e0fbc07081f9209e3f5c3a481a509c91d2608f818f08f63fb43a490c0a09f016c9464575842204942ba4fd7a7de17a43408fd69f474c8403e803d008a01047b08109255a437a7b0c2a121d6149c7d144eb861a0c0c20781eb09d64c847b08f63a57a437a7b0d32103d6103c0848095061a3f3499184b901da01dc150848f21d906160c2906e8b230af41679049054241a2272c2c90165105620a86de830b063404281850212044c7ae90af03520c0c3b790e505424582235c03f092612d403f8469a606028a1e8cf350352421a0c4c1e9083608920c2c40d031a0c0c11b808508d20f44766846b1eba00fc03e87130e2a49f496a926124a20afc1c3818503124bec0a48fc688d73b34181823724e24b847e3811f008201f4389871525aa498415f818502910f46042818d081a11a4181809100da0f447ae803f00fa1c4c38a871924fa1fcc39092610eb649443e084b9070e413c7e392fb215e06a405182110b3213948c985070d0217a48cb4465860602440368771256e4b2c967930b00fa4c8c3e084b9008a00fc23285e31ec216447b143d1810a0634206846922c20c0c938846b215e056c18e847b1f8e016c05681a523da4a14181823726421c4c93e92d524a21f0415f86bf07a20e44983d21907f947b698382a10086439223dc11f0082069c9cc446b80e60c0c11b809100da4b847e3811f008201f4389927d0fe61be43e084b9085e11ac23d918aa09f047c8f64469a03a413c8b0812508d24a1615090e488d30c0c11b809100da010c99087130e7649f43f986f902d21f0425c842f08d2178c9be918aa4e30b24172934121c910360c68085219e10349bb507d899a12fc83e868120f1103620680d5021e0c341fa84091d71447e20483ee881b447c206917d9cce4c5c75c440d881a3ae28bdc1a90ede0a84749440d88120c34181823701224e04742917b081a0af4164834727da0fbc0fc8edd0dfe133425f8edf0d023b6a8bdd38103563a128abc01d2501447e88f915706060a9c8be917aa3d316f42ec517d835242a28abc303081e0a9c8ab91e9034a45ee3b782a321bd455e0f5840f06064d5c3b793812655447e93b915724ee447c03881f5061a025407684b9060645ec0ed81e3218215ec8e584dd218642fc85c85f10f821dac3d3866f0cb945ee03881f5061a025407684b9060608dc048806d26fe1cb47e692cf080a49441c3926b03a1455e88f82a7012a4e1c038830d06060244036915722f63fb4938917d0e5a1cbc967875b24a24a14107517d83f240bc07484cd097e4e2c818517b854e02549c38071061a0c0c04890a924e203a40fc917b0dfe133425f917d271745e49c4c6810a0949c6181809100da03b425c8fcd07f649c29c3c1db03c23fb27e6c303046e0244036872d259e3f329c0c1eb081e0c341f7838727554dfe0388091012a1c1c07682c909724b5a9bbd3391cf11d0e03688130e86496c9285373883641a299cc2a720d14cae1518ff6a0174b3c80552498d02454a88fc2a71ea9433e8678ec2a22701cc9b950cf810a0a9c8b0504f83c24072766c1db215d1d3e0738224831b021482781471d3a1d3c79f910f2492063484681db01e200fc766418d810a413c87c81471d3a1d3c79f910f24920c34078803f0226103c0f5818d219e0334182911f00fa1c5438e87210fba028416483470cda1a0488d9113279a13ea867c08521f2051c3a78f3f219e443a341c6850d061b7a0c6d04f1d3a4924078803f1f52047c86780c9031a01f2867d04f219e3a7296cc5b70ba54ae6078803f00f90636389871526f61c840c682b70141433e92480f10ede433c1509104a49306940d4908d0226492288ec3050e5944560758502a227124c889474f810a042404a81471d3a413c87c9115211a4ae4887830d0e9e00f402192ad219d1d3e07c81db00d2023c983807d07f61c4c38c92cb0e764dec3ad82110e9e3ffc0928809260a063c2b78387223a07e41f7474f80e607d407684b90e5a0c1488f80890af61d3c88d52b981f204240d281a725723ea4867805b008602b403e82c90e264d0439d8305221e447c19a93b103ea)))) (q (q (ReplayFast.packedGroup 6 0x3d8476e822b010a020c0a38e7903123b747b09161060616bc74982289dbb103c76e4f61810a020c0a38e79031249dc7b04fa38cf60d1a7b0cedd22c20c0c11b806d01223d840ec81ed2326465425f873126320af416492e11eba0a8416790e49ec3044c18182251d2706940e38e929dbb106c8b0418983123a740f4927522c206260c48113083608ac20d8edd03d23b7e7e3817920393b7608992a4831349dc0c44e9d9d3a40520c4c18922c13a760bc8fbe8313044c20d818903d608b4186830324aa3a748168f7700824ed4389840c9d3b07ac0f081791fa616a47e684bf1fa9062618181891f8e3d740d68e9385423a720c4c189004200f402f91931f8e46140bc8493203a02040f481750e260e1c93e92508313106c0898fc702f240740f48e9303113b6e81684bf205d3a4e11681cb0b6213ac36f4e79828e020c0428f611f463a147278eb91cf23b6c1818e9303b63b0c7ff830d0812045c1818237012213ac76e8fcd24ae03a42f48fa91dbd3b7625c8fa91dbe13342658edd1da607e49f84fa9861a492276dceb91db63b0c1818fa902123ffa7d4c3031d26076c7d48fffa2f638f27d4c303046e01b4048809527353a4e02d80611c7a3ea47494e4f9d0a393c0bb917d1d853fde85c90c10bd6078c89a4fa3810a051c0878fa31faf01543f24fa983521dba7d1d3390546043c18182a72786478c7d14f61810a3d840898fa91d86103c1154fa9854e3d8a7d1cf550ede437a7b0c085028e3d847b1d27722c13d867b082a71cf13d8620d818d02260a9c7b0822d1d860c3498b8e6703c216a476e84bf1f993d860f58ec29d3b3d743b790e4831b3b6c1539178828f020c0a38e9d031a42340be817b220a3ea47ff930d221d3c36221846d88821aaa0c6c1471d3a020c042818d01fa03c488d8f3f08da3ea43b6d2e1038e0ba417391d1083208a2236c11302f244142368ffe831b441404281130836063488d910f045707ac952418d828e3a740428083031a3ea41158f3f0836044c88781eb044a0694966803f059e028439192cb081b125c040422b8836044c241910e831b05e48828fff262e443a0c2c3e506f9020e042818d030a03bc05e822b081a3aac07c80fd01e2424c89d8f470eda020c86a82a12255020e7d88041012a08cc898830d03d6204489b848f0bd6020c39ad26526d9103604283d10457061405e80ef031a021420680f901fa03c4115904120f23c7c39a8f890edb016c9de4735812a0104837830d081e07ac40893b520ea1c4c247808288db07a420d92a48457061420680f101f202f4077818d010a08ac797846d1eba3d5498693811e1911b677c8f5d03d6103c1868041276a1c4c23680828b670b242f187fe88db07ac2079253045908ae0c2840d01f20634042822b08da1dd48548409261a4e9c7f6446d8456061420680fd01f2021485792e1038e0ba4173919322c2108620d8411a3a208a2115c185081a0634042841101fa03e405b80bb017a03bc1158f9b217e42a4020811f061a10242d981a5262e3fb49d5838707de03a4969823700da1cec93e86f902d21f04217846d0bc610822d9c30d08121cd404185b30e263fb40fa93b48e6b025424a848f216e42e499888108b6708dc036808321fa1c4c2f1873b0df24ed40b4842f01d211b4210d37d217108ae07e80bd01de10847df9179061a07ac05e840f276a010408f873527b607ac20780ef045616cc05982e90ecf0b9c36f4421881e0c340f593b50e6a495421093570082047c0a44421a7023dda208c185081a03e48578185081a0634042841122c1106621084190dbd13a60f492a4882303f48c98fc7023e010420d8237016e02f40368411004a017c8c2849501061c4c93e86f90f8210c42f193bf2315104607784eb082213a40e586df23a21a141a382c90ffe141c2f584d1231513a60779280882303ac1988766881b02149bb8185031a0214867840d08221d0c71e80f31d0a3ae498684e88e87015407787e4882310342088eb908124fb41f8448383d6120a208c05b046e02f4077841103ea04ac0ba838727ae4942208c0ef054e016c2758411274e4052208c40508221b7a275c2e92519103620687431c7a03cc2758e848e870a9c93b872b9eaa03cc85445b9881e4f92206c40d1c9e3ae42758e8508124c5c73392830e8513ae75c925509d34e04733440d81de02f493b82a7061a08dc20681f524ba0b2415e8771259e49441c3833507dd103605b80bd215204048bc82a321be405411b812527563efc1c3804d081a1dc415e82c90e0e074420283f0881b08dc03692cf0e021f0421785e3239a47aa1c5c2a71d8506160c68085030a1034275912b08120c3482b84e91f624c3480281e1024a0e2c7a3803f00fa4d24389838726f615d40c7872b07de07ac8494575881206940d49093022647921c5cfb1261a401409281e108120c34047806d02120a8402d90d50466010c99093490e261c5438c838707160e2439d937b0df21d743ad81690a2215d40c783ef03f207ac89e90930b2315bc1084575834a02b4164825b04ba0d9c2dc93b289d3102418690570aea3d1c0d684e88aeb415c204830d0aea13a62749317200913a6020807d0e321d6c389937b023e07849a4818f070e0fbc0f584e9212515d60848409034a069c8f2909289d70614898447b84664c84932827c88df) (q (ReplayFast.packedGroup 6 0x1adc3715275822649c60f580eca4c315648e4525d822649560f680eca4a7137c240524986120b648f6c23d058d47ae853914522be07ac18691e5881e0fba8e8c41b081645328dad1b12261360630f861b1b0135ee30a86190c2235ea8cbc6511b0d20ae4158816a05712b42558ef49ed33da48d9446d88da11c27fec115020e3bea34ad02b0bd23ff21cac4bd091a1a1423a438d871a1a541ca5195807e12b405151938a9a127215dc2cd01424bd415d518b8bfe0a4a8c2d3a30e4545f604c831301d945ee08e81251dc944fe09c83f2a27b1bf438a513780d64a5a89ac065007544c62e2912b8d8e1aaa88dc2fd046a0b2c15e50fd8996179c23950f983de04cc0ba50f389ba1202843c4d7210d43b61aa83e506fd43ae0f8831307dd437e17490cf82124a32861c5a90ab143061a287aca17f0c341fc50b9866a10b285bc26506f942a637786de945f04b40cd49c3862a0b724a9c9c312a614fc51750938c861b7a846c10b0a0d421e21f937ca0fb1bac36f507b8c921a4283cc6a70bbd405640c92289467145c2944953946620643cf901512a541d637983410d11415e1ee826d0709413e37886dea0930d2c1c84a33a45228ca820c355070140c61ee837ea05f1e841a291fea05b15b42ac501d8b7a18e280ac08f01220f5a802c221084d3fde36e86db0d0d3f86379834108593f5618983f49f6320643664f9b8de61b7a506c5170aad270e4e18a0c9f133d8c2da4f778d661b347b4d2f307fd3d8e10f821901d93d360aa838285ab0c9416a4f2f8efa1e8a76fc5bd0bb50f661a683d89387159c4e14ecd866a1092755c81b0d993a7626984ff01d93a161a783da9cf30c4c9744e4f80da1f14959925b0e5a00449b64e3d812a041c076476f886e47e23b6c10b0ecf017c94047498e421efa3a1c435091e1cae2398685a6b20202208c4dd03ce10442a8821f0b1d194e0f6811526c116ce0358531103a47dc0b5457583660282274c04501f6125404044e78b8618e2241c045091211cc236d35900fd05b6099816c884307bc099819a882315448da440d81b2170c9fa43d18cde179c32e439981423d34108422b8272066a105c0f7009612d4052418d8c8a139a0a3c19b033e04ec2ab4085859608d494f4083810a020c0a390f907a23aac0c6909302fa05ec895822b1f61063689583d11d56106c0c6820b01fa03c489d840d1e8d082e0c6820b04574014986913084170f447559057031a082c7a3803f0836044c0369131061a07ac3298575044a08b418381c90b6244fc36f867b068e0b240508723259616bc04084972275082e20d8113090644c20c6c3d11d563ec40bc9005262e44c20c4c05f2519051e0418085028e03bc0c480f901fa03c40c690bf1e5e42a4105805b09d642bc2049281039a1b7c34286d50b5a1bda105c22b262e42ba0c6c18d04160e643b68f54881b4b840e382e905ce10421ccc20b1d3a3d548b0809503d20c342078749044a08b427e81cb068e0ba48e8420b8836082c1cc85af045a07ac7ae4399a5c2071c17482e70841082e27485af045a07ac76f418d9ed245e420d818d205a05e47e992e1038e0ba417393d50451063692a9192831306340a38083010a06241cc820b1d721d0c0a3420b81de0a9c74280f3041208041058e3d00b613ac1538ec3081210340e686df0d0a16b4280440d89d62cac05685ad0ecd0e6672782a701de1f94029872a831b06340a380ef010a06242d79161081e0e2e0f5822c831b06240a380ef010a106c2d7838b045906260a38085031204040c64189810a06240428f6307320e2e0f5838a8733106c980838a831342a41538e84828f020c73c8189028e41040be817b20d23e247f0930d20dd051e0c48e79028e020c042876f081a0e64236873f0b6517d60fa816e8b670c0c11b8091270e16cc0748ecd02f640bc7bb92570bd217d27bbc4cd0beb17d48184ecd8b6603a49c38303046e024486085f5218613342f492568beb045c9c445b3a70e0c3408b85b302f6405481784091f9a12e480e45b3a70e0c3408b8303046e024486090a908123f347fb84b9099a204486180330d024df42d9834688db07e476e43a383f216521ccc0850106051c73c8189081a1dbc181806d01223b347bb8f9b01d207ec0959161232a3f5426684c9232e462c0b88481238e0e8c1cc85f508d94076266938920613dde0c480850106051c73c840d1dba07dc7bb4fff84fe19aa7b0c5cb25613b762d28edb89a61652206c303046e01b40488fff061a3d8406a81d903ea07e4206817b205a405476d902f08121cc43f993190faa0af416483470cda125c3b4440d812242fc76e90a90e5a4b2c1509087008610327b0cfff0ede3d8438b830d270e41240bd90151db64072824c30d1dba41227b0c76f262a3ffc18693871ec2413c0bd901d2029413e1869049a15240762048fcc9ec312e47b04fff8ede0c0c03680911d9a3e6c7bb812b03ee464c8ca84bf1fab1cc492d9251070e05c27d4c5f50bf61aaa7cdc7171eef42bc0bd901c9ec3165c749c5170ab91dbe749822b262e1dba76ed0bf097e4302749cfbf02fa42a23b7cfc702fa42ba115c22b1fda05f47bb422b82f205ec7cd41899cf2051c1818083010a06241158f8926e641bc0f59069022608940d281c705423c7c3b79048845705e48348fe1262e41ba0c4c0850226) (ReplayFast.packedGroup 6 0x4f1a8d3c07300e239ac8d38e88a7ab0f3411651a782ee394a890cebd203205e47e15119a34e44642f39120a34f17ac2f491a69e1f01dc8ba484581ca038c07088451e1e4f4e07180e100ea01cc1d886c5118a0fd2422c8830da621129e6d22310a30ff4424c7b11069211603a8071079640e41e2884510a221241a586bb0dca20bc41a87890f620d949e483fca797159c42f53c9849e0c7415653c7932a216410689629ef305ec0be8f788f331f8c3cc53c580ee01cc03890131d6e05ec85353c390ea21642338862a0f31934139907906f94efe03a807306aa0eda9dec07300e2405c75d817b21554ede03b8075276b16ec30453b38e321f0c2468471001201fa9d8c6350c6e180a9d7c2ff24ad1bee37d936ca43b078490e53a9a4320ffa9d3c139025e07429d0c1ef02dd4e6e1199399860e4db29c9c4f726df4dbc3ec5391a3e64df29c7c4df26f94e2e33385c30c054e2621c84a8a6ff047c0d6818e8aa315441f942bb85fa0aea98dc06b03ca1cc2347c4470d551a2e34586d90d1d4b9e0e08a2ea3fb078409281a702ee4c6a8a8c45900c2177a8a5c07302de00bc07650d78dea47f2836c1eb22f940e61e688c4938716f40c689c30c7140ce2dd85d89f6b0d640a783829e23017c05a4a05813602648a849d99d2a44042449102939f1b0c46248a7914e2252468c0950132193413982f6914f025404c833504ca0bba452c2650709225645288d1129627e444a8565114d1cd639a808091a31584453d38712912296452853f114d232e06f80dd0136026434f86c31181229e45289f9114e210c46c88b7012a025c4e7809f270e28040c38f18914b210c50289d9114a0f8406f80db012a026404b938703a6232c2c78f59225a0b348b2840f229522964ec8a0510864e1c45280df01b6025c4ea858f11a1276604d80970ada156c50289d513b215cc4f74a059e2215b45028f838136025c2ad4f119086037c06e80db1e1f0fe42ca916494331b0c36b4a05943227d42bb8a04943315bc2be8a1891a3061c83648c58dde1b5a453c8c511a2229c780d3871f59229e9c388a1914e158c4504923a3721b8a468c9f911a2248a4abc6490dbd234635a89f907c2025404b81d5027e055491e88fa918b15a47879387118a158445348c5a70e025404b83e103aa04fc0aa85611e0223d2460c63f0c82190c33548bd8c9e1b8a446c6610d1122267c98f8303523bc2421c3cd26fe2234462895711824e1c466884313f215844684843878e22f4421834f1e2222224abc33512ad3eb62b585651371255e1ef809501324e424a8c7f70f19231644683cd26fe025404c88c51f02255c30d833512a23e2e13482ee9f030f7c04a8099067a4dda7bec34b02860d9a471c095012e0752446c3cd26fe2234471890c93f30f8404a80972715238e1e3884f11c60d2c4fc88951e23050c973836693f3238c1a58095012e0f848d988190f124e241b3488d93f22232787d3870ac2247a4fcc3c707c24c5c20d840b13f23c3c04a809922460b447a14f0f878e0f8498b841b081627e404c90d101360264164801f00623c3a4fcc2c90136025400f809900624e347878f8e911b0f1c164809b003e026401889f90836102c4468f811e2200bc00f8159012a061c7be8ef3059a3ed27c0c40b005e007c0ac8099012e414c0c38fad1efb4e1c433814311e93c4686b90451e1f063413a488d813602640c6888d0592025400f8099006209d445782571f1e43424fcc3c7079a4dfc04d809913f22244446818d115e095c97392ea9e034b9c8ff49f9805e007c1e3815905924d0404d8095013200c404b8f2713f23df47c08f011e1e05dc423818d04ea21cc12b8f1093f30f1c0c3938711ea061c017801f02b20b2404d8095013200c4433818d028609d44fc82571f1606a47744f81859a0b3c0d99039054240ca7bec095012e3b9416682cf1f020a847be538d859e0b2c7a4537390321e2497550d7812a025c16782cb1e2d3e3e79882cd21ad3c9e04c93731e4e06a40d68f8e9e4f4dcc04a80991dda069c793538b8442074a9c4c13f03a93dbe7b68ee303523dba9c0c6c1101d4dfe4ae937f270222dc0c38a01270f026c04b8e92a7030f8404d8097262e088450a856127114dfe04a809726fe22dc1f083c7120a4e2c9c388d92702026c04c904504ae06345125045812a026404b8f1120860b34822538b878e241412792c4a7133a4c500538787c2025404c809705de4e0620d81d2a6ff4dfc9c081a5012a00bc00f8099012e0f1c4408159120a050c7728f7d059e3dfa9c0c1a5012a00bc00f8099012e0a841e3888102b224140a18ee51f020b347bf537f91b2025404c937f11b20f7c04a809905424e429bfc33505dd4d5e1f19356a6ef192c17a5373812a026404b8f15206e06cc7bf474389861d0a9abc26505ed4d4604a809725f71a5c97d534181b600bc0ba4f2b8d6a4d0234bc6971f2a06b4795520fa41e20c297dd2fb20794ce699c8390a6830e4436693398e1e208a998c03f00fe4c0c400532ba67a0e424b4c96f0ac625a298bc095012e074a986c747106142e61ef90b8a5f73e140d98f1a8d2f069c0d48ef28d271a4c34b8536a5eb092412586aaa5c302c41f39280a5a7130c21a8477259b4d4425052b18b521652956c125226d4a9604984c50fe54a5e08482db25194a160f8819aa507))) (q (ReplayFast.packedGroup 6 0x38406980670056105c11281cb07ce38ec163808d01ee4b4475448138a6638fc40985b10a7e01d403b80711d3601cc7328eb701c60384069802b10fa21bc36f8417044a0f941f381bf079e0b1c73b838727563aa2437c07700e221bc765862127fe21da437c44b1c89204e71f853f10fa204c378862110ed204e0e6807100ee3adc71f85991d0614cc76a810108061b7c42f84f10c8621da201c07100ee01cc73281dd01c60384033886f04221d6494c8813070e100c760486f81c201dc0388029034a069ca1547c983663eda299ce3f00e201dc0398e65039a16bc74181770b4a3b5c29984e31e1e01dc03a886f0c32112c43a84990c0e1f24327892311050bb602380f305d9394e10881a503664a0471d4e3f80e201dc0e68eb700e201dc0398e6501c2034c2a0884527b23b5471f93d51d0538fe0bb859f10d1073607280d3039a140c71f4e4d8bd60bfc07f8e4f08ee004c00c93ae9c7f38fc7ba8e4580ee01c4226ce4b1c8a3b2a0e6cf751c7e01dc03881cd089a3b2c74185af1c8b124476a444d80e2121c74085af1c9507367ba8e3f00ee01c40e694231d6d073674c8f751c7e01dc03881cd1d9611347264e438b5a391436f444d80ee01c42488ed50b5a113471d8e450dbe50cca08444d80e201dc2488ed50b5a01cc73280e300ce00ac04680f30096394c36f83772866507429f81a50386390c1638e77070e3aa40928303046e09f43b187210dfa11340514e538c8650b20e6ce3f1eea394c0fe8e990ada01dc03a81cd0db216d429f8e390bd614c44ef89e70c0e188433c89e09c8b1b6407280d3285214120e6ce531c7e3dd474c81cd0dbe16b475385311c893a9e03980711cc612147344e4b89165062722ce3f1eea394c74c81cd0dbe1bc436a89e70c42278271cc07300e2121c73141cd8992077c03885eb090e392c1bb941d1d4e07341f0853f01220c0c71c83cf01e6391274ccf751c7e01dc03a80711d36121c74c4f75892a3dd2a0ec029003a05629f4c71300f9029616880a4a04716bc9ec4f75891e38fc03b8f752017125c8ce4f75a7b201dc71f848f00e6408c2d790b502f621bc787c53f10f921be30c86210c3e21d443b886f1ca319248194e45870e4a5271fce5328723dd42478071005a0074293845b01ca034c03a80731c7e391478785311ca217aca1785030a7e16b44ef86df276e16ec9f486c70bb609b41e7441d80e601c40ef81e51cad105620e84149eeb01dc7ba85271f9e01dc03884971c993ebe0de92809f4f19449414f75a872394c9ec852700ee01c4a1785ad0dbe16bc2cc80e101a601cc014801d1c9a3dd47cc81e502f64b8429f941d033601c403b8e4d00e63dd40bd80f900ea3e9c071802b034a0f9c1f083e504220b1c1e7875920163ebaa1dc17b1f3150e603880770a4e391c2478fbca86f391c7de848d1f8150d607d82ff0fe644dc389800500f950ce014801d07c60f9c0ac5431846e495a3e0c3030f8150be07280d327fe1412a16c0d301ca1412a15c19b1ced1e063ae8780a853034c00e92e10162509e32586dea823034c00e9410a81f0fbc760519f87be0be2729d40f1ca601dc038919f284e169476b84870a4e3b42a13ce53233e50a4a134ea781c601c4014801d00560ddc0ac852707ce0b1c753542980e2122c24385271d9d509e8cf8e5300ee01c476a84910a4e3b2a8cfc4951ca6503c8cf85a50a4e01dc24b848f23395096855848d214d467e03b848f0a4e467aa11c4871d693f4640c87892425394e03b80711ca639347e884971f9d507603b8f871f32073ca0e8ef69fa3394c03b8fd128430394070941f8b4a1652729c48f1ca550760d4883a9ca701c4729940f00e216947878e50a837154c9c45419890e3b3aa0bc5bb0bb54f6ea0a93db1f35182e3c483688c0f182c34f8606a82b0384069822ca06b077481a5413a02205ec8525411839a02b28abc683056140fe069915685db06cc1764f1d9e3a40fc0d68f2c9e3b06cc0d38f1ca81f21142a0540d80ee01cc7f581791f31502e35786e0a813102c760540784664eba9ffc02d003a192422d53d7886a1272956c1e1255939be07180e10807100c1fb4e4386ee0f841e74e2f9c5e390c71481a91c8138be9eb8e2f035a39ba9ebc1b3034e38b2176c0a305da05229e9c78b23fd4f1e03b807109163ada787c07700e2122c7264845908a4f5c78793c702c6244c1e293d2a78f4f5c4c54f0fa7ae038478780d3045a4f1c07280e100e616547f8472b8032001c39553d781c24f5c072859527fd4fe603b807300e2122c7324f0f879a4fe47878858a80b19242ec540387be0cf4216540190d213bc42f53ed80e601c49f653f9a7f20f0e36283c311894fe69fc83cd1e1d4ffe03b807127e3122c24b8ed69e1f4f5c9f8848b1e1d4fee2469174a7f3244c9fa8073079a4fc480c53f582c6262a8d0c34b2341120e2188482a7e303940708594a7af0394070859527ad4fb69f593ed1c8e01cc03893ef82ee397a9f6c07327d601c473e53eba7d605ec0be8f70a7d73e4c0bc8fe4a7d301c42018e48a7cf39a40bb8e50a7c705e480b53d781c2034c9f193d5108a4f8c03893d727b23b829ebd3e7079a4f5a9f3c07702f642f4247898b02c60f1448953e3a7b245fa9efc17b21594f6e07080d3045a0f8411353d981ca034c28153d780ee01cc8148ff1091e) (q (ReplayFast.packedGroup 6 0x188448148ef91de14fc47c4e5587ae2382477c56711dd394e39582809c8b1a9c3044e438b7a19142ed4e3981f61bea716c6a9076d38ae08580b28df71cac37d4d7b8d7a1acc35c8e249af31b1c23f4a2f8c3a185c3108e1693c3183c30e861b1b05277e6be8d7b1af1154609d85508af701c4082857a93b7145c2ac488383e628ba434c5c70075218e8a29149108b10dc8e3468d8de61a322d6c433095612722bac13b0aaa0fca229c05109221744229453589b2154c2c9452f82664b6a295c3e320f1107e1f3841d8de2509a20bc23b0525100e047812503c249e211cc22721ae08920e6c5f1273100b60e6807300e200b420180e501a6123c11c85031cd108e601693f8839b100c247841700e601c40168403083e20e472f8e2d1c5601cc038802d082e100c20f88390b5e1694735841d1cae07340708029008e03cc2438e6304720b241f3857503361c7c2908e5526f649849bf854d1ccd08e6038802d00e601d472d84030bd6132472980e301a608e472c8233280e495c72e8307082a0d1c3408e6c847301c4016807300ea396c20185eb0992394c1508e5d1c9a0bfc9d7852f0a564a541a882390d3a1c3c1c8441fa85e38e220bc07300e200b472293f91cd100b6201848f039a100c016841702ee01c47259023090e3a0220bc403082e220c2a04417805a100c0388e4b10c6169429884871da100b67ba8e530806073409f80e501a601d403888690a6a05e4422802d082e39ec74385eb0a0616944ef8531234d105e03a807120463a7c2f58a2d0c4228a49ff93db0b52277c2988ee0805b05e403b80750c0e105c796802c882f039406980710b5a107c743867d0a1100b60bc884500e200b400e86df08b616ec9db85db0d8e0dd473783cf082e39fa2d6c5ad0b623a1a422c6d50da601c429f88450a62390c4ed861d13c24ffc9ed83c50dbe39bc73f4e4381ca034c03a8071276e140c4ef85eb1d3d14d620185350a7e220e72188448a6b14d42a0486990d207340bb93ca90d307340bb8869039a05dc29ac40300ee01d429f8863278621f429885350c0e193c4418fa3a46a1b823e4c0470f913dd62458402883f107ca0a4f2d805a0074787c64508b53b4e0da82109d5f150c2c74ea98cc2181a753c55303393a660ee80ff226d38b6047808d0122038c0708071005200ac72f8e2d1c660b1c1f3819a9cbf034c00e92e09ca7073409f8e5327da01c420180731d32397c246902327c53a660388e53039a05e409f93ed20463a62729ce4500e2394c74cd3c71d75394e07280d30a0601c40398e451cbe100c43185310b4a3af2722c48f0805390e29888628e6f0794299c53102d1100e0e6807300ee1cdc809840302f214cc020902322e603f49f48737080607340398077202605e408e8533204645cc07e8e430b5245d40f284bf1c8a07f439d8167070e47ac03b8075220601c4033802b063a0bfc3f98091011a44a47a982a905be142a722c07722bd390e20181cd00e601dc39b901302f214cc811940122e5151e2a3818e8e6f0734201853320461cda71fc1e502cd38ee20583ee8e6f1cdc07180e100ee01d471d81791c7e102ca0a85a9092e445c8aa91a505fe03ec0f28f6b002938fe03b8497231938ee03b80731c7520fe19284008e6f1cdc20d8077204620fc491c495201520fe07180d3005a00749ff83470c9a116a39bc737083601dc07180e101a601cc0159415044a16bc2d886df07ce0b1c1508497204e43bc7b2913902f20b3c41f487583961b7a39bc0d3003a4a0486f928d07ce106c36f85b1282914ce20181cd00ee248c853853321361cdc43a82e700ee039406984972176390c281487581a60074946473780ee01cc7f5811d027e50340208f2d01e221d415090850e6e4c8243ac077034a3c7401480e1033514ce0e680771246100c07080291c7e069443a81cd0806248c2998e3f80ee01cc7f5811d027e503403a93cf211538ee24b9026924738ec71f8923080607340398077204e04740be80f9272938fe49181cd01c201dc01481a5034e38ec0cd90769c77125c201492392460774039807703be5084814492381ca034c2818403039a05f407c804112464e8c3ac49238b32100c0e6817d01f2038403b802904220694299887583363c7241cc5ad0dbd14ce0d2903e880701dc03881cd01a601cc00e8eb71cca047429988391d0605dc0ee816925321d6471f88751daa100c0798e3b25c2390a201c59900e201dc0398e6503ba05dc10884030366390c71d48758b3201c403b80731cca077408e817702d24a643ac80d3003a0404729486f836603cc0514839907250540388077281120e6038807700e6399408e886f044216bc2d48ed51dae14fc41c89e710ea248c757861f0c3218844ed89df13c20a842dd93ff0bb5248e038807700e639940f284bf00ea3a6c07180e105fe040c9638387281d21d62d78e4490df01dc03880e101a6502411248138e721d32299c07100ee14cc76a8e3f039a01cc7328eb7005a0074409816302ee058474185b10b523b5c25f886f0dbe21d4326845b1c8921d625f807500ee01c474d80e301a621d449182ff060e3abc8e88fa31db1248e491807500ee01c474d80e300ce00ac39692cf24a20b1c754492380ee01c404880931d5218bc769487581a601dc038801d01ee4a3471d486f80ea01dc0388e9b01c6) (ReplayFast.packedGroup 6 0x15f45654ad795ae2b3e2b78aceaa3f0f4c97f86e69b7b36242778dbcaa3b1e54418551b8d8a544aa8cc12f02621aaa643c6af190d545e06c80e9045954563618608aa270d741d9551183da1652a87c24725d554361a6834b18a1542e2de91a78c8e469aa84c07301c20fd41d855078a3e1562609cc1309de301aa82c26905ed540e32390d6aa03340462d8163153153fe35786b31bc953f6308861b188153ee085818895ab2b542b18ac4a9f31adc6ef54f781ae03541fb54f597aa095c62154f38fca0aa2a78c43708fd53be623861d181153b615893d1055553ae3098e2090571ae4415520d8afa4832a74c3c71fc1539ea6b837ca41b143c90647098e1246caa72cbd704ae311a34ec2570d765074a5f834b0f1e151434e4c878d721aec64354e390921b8aa70d3f9248d537e3e787d6a9bb03642cb47118ada1c42a6dc5671b6153662b38c7490d31464a3745c58b8a21a2a53c5c7294d20ae8dc857d0dc91fd635c816324461a6697885388ba71abc41543698fea0d141b48365027e1a642e98528a5570d2c95554d784c209ac01d54d58ef21eaaa69c5631b614bde97b84f6a9a31ecc38f54cf820619cc180924ca87b1ad4a1e42d3856a0b4aa66c6bb0d823752a65c72f0fd616126c7c5631b1d53262be8d8ea98f060c0e854c5879a273aa61c15506fd174e22585d2a98315cc2bb8dc6a97f488c90b9418a557095c9554ac98ae615dc564470b8e160ff2a5ec15503ad0bce03b82f2a977159c6a654b99e1a4df215dc237057546ee8dd86cc8e171c2c3d754b781d2140aa5ac20d14cd52ce09b81708a0f03a428354b1879a3f82a57d3ad00be0752a56c6b71ab952ae191831f0e5d52a641786e6a94f0a2430454a58b761772a51c649282d528632485e0a93f083420053ad83a24eb40ea549d80b20ab2895c5bb2255526e13785e0a5574aac1b2549984ee525e1a586b5071d52562f893aea92713642ca5491805a2162a47c16f0761523601689830ace2652a43c4f309ea2ff2611c6210c2e310a60bcc17185a15bc6114c178aee15cc60b4c0fa90e303aa45c1eb03a152263108c04a90f159c2b08c0ca90b034406d822d262d520e06c858ea903159c55c547f83a20754083822ca8fb159c2b08c74a8f70c941fe52638292498c10854798ace36faa3bc6af247551d614b86d6a8e7159c6c654718d8e0a3c2dd860490a32144371546f8c121814a36c4df23f151ae428924698ef322c2b18c76a8d3058c1e69018a87f0c94a1f54678c9e1a229e5c573279551962b385611b354b6e0a1820325b537be6f785630ac236a26f7cdef0ace367aa31c29d0c0d368636385c70d55303e6078563184934562b38da09a27344c68a85631a49344e2b085671a25368e6d185631bd151862be8dcca8bf2c342b58c14a8bb018c22d545b8b82098c2ed54598ace2d9aa2bcb730ad636c2a2ad45516a2159c5b554558ad615a46d4545381fe501aa28d4510ace15a45a54b278ace15a459354519b4615ac5b24b5396a636ac2b58b6c96a7159c2b48b52a89f382c2b38db2a897512ca26cc0f0ad62c22a25c5670ad22c12a24cc110ad62c2aa23c51700ca51160308528a88719242235441879a0d04155543f84ae4682a1ec34b101a3ec2a1cc5311df950ce3fd87c4a85f15dc370542d86861a42a15cc3d0c26310a4a8c95106d14c269848690a8531b1c1db54038d8e500a91cd2392365508e1a180eca8431bac403535d86864d72403c6c5100d507612b941986960d92347c4450d1d50463758686a81b093ca0b53ff86964ffaa04c31d05e1500e1478608a803009494053ff849e0d929fcd33f106948e61a59238a7c747fc1b3834b18a54f6e103820315b1182e30586cca7ab186c30f8c069687186c30f8b429cdf026c01d81591cdd462e8c58b2ca79f03a41fb53cb8aee370a9e3c2031ed14f0e3d086af1d554ede1e083b0a7670f7c85453ab805a26c29d1c02d1359258e0168962a733081c7b4539583e20fd29c9c6ed0dbd4e3619c82f8a48f1aec3714247848e1d92223c447248d4dfe125823d0bb54cde90b86e2a63f07bc099819ca5c3045428452db8f16484a968c5bb25610b6615882d9055d4ac636186028c17182c40c52a18afa373a860d2132182100293ad1b9244549860819336a4831bc42da523581ce08b21ecc3d9048e4baa415c82b0d993f467e891b2a3d7079c07651d1805a23a28e0cb450c362d0a8d3c2690bb5462e1028a9ea2ab00b444d5139a5fe1b8a88bc0fd272543be35d9240873303cc1cc509b84d64c7a845c0f525411f2607987c8a10b03f49d942bb81ea0aea7c7d38d1f1d0e5607e83948b6707942d943d189960f422bdc0950af5029602480a49c97123c72549c38dba270a6c0c6111b011d4607b8750a0f30c3493a507783da4ac2235c0f708d51da60808768903b01bc40e4815807e20522d6c4bb0b5914d60f98534a0af07cc753486f808e21ba81fc6f32805409e0f4816ea04704cc9d0501d8632462a805c10b25c13ede3248ede9eeb0f1c82b44eb821613aa400c0f110013b46322901c8aa307cc2a848d187c6234274fc311238126de2b08567136d39ee02e82749cdf10e42944e6d9cce253a734c5f10df5399e047809107b1397e2708e5d862a03b272dc4dd0edd396612b82d69caf26ec29f89cc91df23ac32188ff11de))))) (q (q (q (ReplayFast.packedGroup 6 0x2eda986cbb50c3e2e8a76fc26d0b760df436e85da96d718645d14b2b82aa43b2589d30d0dc91f9e2c2818f24f61f9a455c10d044d17ce45585f296130a3c1fc48ab965619145b288ab16ce53145b586430c362da2455c60f0c862da2431c28f0d8e207e2e186048ff30fb4211479b87ba579a2f9cb2b2a6a206440f88170f121fe48dc8edf298a2d9c35b879b16ca16dc43185f31f4e2da22f9d4c516ce1bbc1a094410d1209dc32785f3167a119c5aa4863aa6a20643c4879b16ca53145b3860f16d20d0443183df11551e6e1e683c3118a2c4c351869f0f36176c9ff8b08abeb0f7413695e6abe7129c2ab4edf9dbe2caaaf8c28f05553b7e5b58edf16ca184430d8b6716d257be379834111193b7ea9a88190f123b7c127826d2be954d6a9a8edf16ca2cf4309861f16ce53145b55535aa6a57c4af98b692bde218e1a086f316ce093c57e83cd28422314348868916261a7c271864f16aa57dc5b2826d0bb22c2422594fb239e0d2c59e836508ce1e344318f530f960b3424c912900f246b415855f78d6e16dc45583dd163a2c241a692eb0f0e46e43c887050dd214b41c855f3abe22d9caf9860f16c957d658e92eb161157ce127826d161257cc4178fa6abe71e249758b1cabe35314af7553587be0cd4a9a8b65115657be9148b6a915722ac4ca94c5079a1bbc5b38425085a07ac3078b690d221a2418d95a0abdb53141e683c32bd746b415555e9877a48c2af3c3bd08c957960329552aa8f1aecaa34e3985fe38e2907c6bb241e488a94dc1e7012e045494d535b82064d6a00dc43300a2006a99ac0692669578e020811f034e03e4af0c18f2b0e01faaefc4ab08a54d86088807103f24d82aeec4c3086a11c2aedc11f03b6063a125c2c7049618e2209c413080e1b7a9f9c1e527e5576608895d78b4a54a2aeac10b099e4a0401284a8aba716f431d55d1ab821eaaae7c27505595736359923cab970f84ae14ff182f205f47f84f2d9e5a14a2ae4c34b2b8f058cae2c6b9241e4bb229cc11d0a2614e29efd01927be3af2954c4cb04664aa2ae1c6f3212557063cf95beab370d2cacd55bf869a0f52adec18325c556ee1f0819a932b00b44ca55b982ee0ffaadbd1030a624422adac07500e656ce353869f076d56c61a68704ab5f011489ed13d010156b61a7838eab57192c379833d0d1156a6355852307054efe36393beaa2b16ec03b80752a2942160bb9084aae3190cab854e987ba53a292cc6f524b115ee0fc857a814b03d405255a78256409a8dac03923694a4e0359292a43b076c90e46ff811e1bfa342c0070032130c247868508e14aa62f892a9039942160ee954e9013124c022807e88db05ec842848d23ea202400b800508d9569619c8265056542de1f190b6ab470f8c36f55a1822a4b72acfc6490bb556761a6959b828648eaaccc30f24b9565e31d8e9f0c1956563248f9b07ca09b42ed86a71e99564e04b809b0ab9564636d8690ab1f0ed414b83baab1b0d343c555898d421a8c09e556d866219943454f9b8c923e6ca9ac2691dbd510e2dd93d98d8e0a3ca3753ab8b7e115c2ec4f9b8c9247a4290949b1f3655b432486f10d2202c427f84fd0d12516c2de95330cca176ca219589049e4eaa7cdd49b2ada1924a2d8f9b0db61a24348952d0b7a54cc80593d9022a17648e495530a4e065c0e74f9b8c923e6ca429534a937192422c949aaa6b19242de85d90bb6115c22c824f04c6553428b93ab0076149ca9a558b8d4e1a7c1da556d86620d0c32485bd0bb2176c22c8189049e098caa695490a2e1294ac493aba3a200b49d5956d127556269c3955301da149ca83819703da073aac3d27b0e2935ee3578d7aab0b17f4355558387c208840eb558183f20fd27cdc3e11f3555fe3638608aafb47449d1802d2472244aabdc5170a360fca91ac0d7246955e60f383f2aad70d741f945df8b7a177a0a5c3e503ae074c0a5956aa7df0d548985337a66e4baa73ed3eb1cfa4fbc723557788ce379aabac2cb07f955ce22b85190a5155c6330863aaadf0b2c3b2556daa1e4b1497582b503061e1c31d85592372193c2b686e6aa9b5524aa69443047a5542ab5c0970075436e74f9562a1ab1b6c0eb4f359e6a436c16690d4aaa7026caa955698db61a22ab3cedb0ab55596350946eaac747bc3035507832e541aab0c309061e18eaaafc5bd0c92505c330955da49218eaaadc309058d52de06a94b6a1bb450c7a782d121b9556603285d8aaaf1924446475180961d42aaac1f107e5554e21c803aaaa303ac163554f823a05a2aa6c5bd0c9218ec31f86632887510c2544445888a12a22fac3b70bea0eca3c5c78b06c9537606a94dca9f31e7c406854b07a935ee6bd94f8a927524c2ae4193832607440f4813caa971aec82452ad8a624ab2aa4c5bd0c923b4431f823d2a655096a128e7caa8f506499e9048aa8b06542ac552d8d2254b434453398d5e4ce491455438d8e54ac355554185fa4a2aa9fc04100fd54f621b952eaa770edca9cc1370d5554de24584971d6d54d60cb93acaa6718fc33282c6aa63052c01d552f86ae0d6401d552b86b654aaa84c07501c65422a96c4d50a0554ae1ae803aaa53134c28151bb8d5e46ea7d1c6af1f4550d60369434aa4f0c6414955258dca4bfc1eb55239f6a0e0c1ab803aaa4305541c25139a2720f5a564cac915a2) (q (ReplayFast.packedGroup 6 0x6941018143044a3e5279ac48f14c93c762f485eb29c605ec80d4ed980d2026c04a808b0132025c87b904d1e76443c7fd910d219208d4078803f024a123c21a913c84ff1b0c13f4ecd8bd63b62718ce311d1f28c451e8e358c2e26ba718c0dd01a2025404c880728421b6436d9505068d020eb22808294cb3c747c348cd94ca158c4664a0194023a3c71882cb1c693a3e16682cf1d1d3b0e29086aa9d4b058c2be90209d2f025404c8f8a85eb210c17a4083946a020a73ac0dd01b60fba722c0dd01b622541f74e37813240ea584c6a31c8928d600f80d10fc928ae1658eee942b3ba42e88ef493f7508406f80dd0136026440386d9145527ae3078a31138b1b1c147827e924f2854518454981ba036c1fa425ba08a152479a40838106096c06f80dd013602644938a3112ef508433588070db218f2493c08304b627ac2f389270c2626bc1e1942101ba036c1fa80df0cd63b22493c0df01ba036c51283c307ea3b24a10866a8107096c4f58b090bd6020c2f5809b013219043529593138a158c4fd4083946a249c35d80dd00620a4c06f80db013602540458099012e193c335808309860fe4b1e897729c638dc73a8ea503b603cc181943096130374018829301b60fe474b48c181be037404d80991181096e06e80db04b62c2436383f8961309fc12d80dd01b62c2273bc1a904210eee019801f08b5096e4f5825b07764d0473b4ea381be036c2cb4e778bc6026c04b8ec31cea3a447308e771d8d3a4629f8e8d81be036c2ca4e778a6215349694a1d8d8659321ddc6c3078a287212dc0df01ba036c068825b0d8e0a3cabf86a722960eea12dceb30bc627ac42183cf01363b0c21a84c301323a9404a8e3712620d849a088811cc2058c23b87bf0f8a1d7492d87c11d2e0a5c14d8e911f1e012411a825a9c671b1c50e42f5812a026444a83df066a38cc36c82f49c670f7c7664a1d851e182435383b290870f044214a019c663a341688ea293d72874a078eb72ca6564c50080971cee27acb288ec0aca7037406d86a10d4a1824760839b07f1594606e80db12ba0fd40c389f9116d503e361940f2c9b1b5c36c8a04a81f53141e280dd01b6503a50eca1d2c9e59341e683c507e23b02b27ca25142b184c4d749eb948a037c06d8a150b2a3b5c2bb89eaac9b026404d80df01ba232c36b86d90dd628ae8a9863c943b28c450e80dd01b6268c30e8a2b28423adc1e6940eac9700e401b835eac930a3c19c864b055a1d2c17c86db1119591e325907cabff1574aff8556ac8b026404d818cac870f8c13282f0a9c7538c1ff56418d72058c1fe8f990f595746ae883feac7f04349e8563d9f022252a7ed4fd1872185461d51e18aa64782140c23305014d669ac95dc8be717cc5b6563b85260aa2b1cc11305f158de07e8808ac6b12b488b56339502095c5735631ab321a1a56bc10903ad2b265648ad715c1492e081924aac5f191cb16c5c30c7558ae0f3934ca81346bc1fe82b5281158a61d983b703ea54ec0b748838aba220c2ab53fd80464ff28cfc2690c9a467aaccc4e12b31589e1e782aa8427167c109561f81fa03e484f5571864e4c8234cc6b90d321b92931c11d03ba498a81dc5c32ae13ca6b0f903b1e51589602d80b0826304b4098855888cb0efc23256238cc2139ab10c099062a5682805c1cf20160742b0fc1b31e5158760d981a71e25586e8af85eb21fd2ede2f58bb69cd3132c734561981e20202b0bc4d10901585691291aeabe30f04af84f998f2a1f841c8853b8d3614ea7c3cef71f3206a47c34f299e52069c78c503b835a40eab09ca2511b2095c4825611808601fa845c03f2115583e01a8158ac1b04940b456098b7a1914b04560b8cd20b1431d5609aac24d8ab03c3e103a54bd697a82c6a8371364a0d560589b24e22993c43d08b50c9e9938326ac0700fc03f560181aa03a428255f9804257e2787c03700423c3aaffc1f303353db60fb81729c833db40bd8e409e2b02440478f14abfb49ec3ab55fb8baa2e5a925c301249557e601b845aabef116c01c803706be10ea97ec1dd2bce4bf40b355e782ee3bc2ae9c09105fa0b2c927553580b21f92597cb6714b208345975441968e2cf42b98b3aa61b51fc0f481d0a4070154901521b821a08b27cdc17302e203545dec0210fc92ee62f4939b0ed61ff43124bb79c9e11cc54dc0130032495a528c577153608341038a5095372a6c1028b28976b2ed469b8aa7040a2cd25dacbb516da080c5704bb5841a081c52f4b8f8c9241d25c5c6452ba52e06035806d07252dae94c87010a22553a57cc319082d20ae4158817236d29965b58b8117162eec5d186211772187c5da8f9b15f22ef43578a652b3a2e3a5d9c24f24712ec625d84f8972f019413a4b8b97622e2c29f8bb297172edc5cb83c517152e5e5328bb716d62e043608163079a2e5c1a5921b24412ede5b58b81177a2edc36b86c517162ec41a5853f14ca571c5d94bb7977a1b6437586ed17722ecc5d1861d0c2e2ed45db903317622ee45d1861d176a185c5db85bb0bb6093c5b58b810aee52fc5c5845727b12dae5b58bbb08de2ed498686eb28822ee2986cb6b177611bc5da83cb0dae1b0c5db8613174511be1e5826d261a0df436e86db08de176a986c6a30d4e1b5c36c85da96d72dac986826d29462ee43108ba2a88318745d14b6b96d6) (ReplayFast.packedGroup 6 0x221e1a191e690cb16540fc8ec090ab14842ae484f8c861bac3438663092e14fc2ca81f923191a16770848f2349100629f948c84b71ec41fe4083851e0ac2013c25b0106009a1ded1b3242246ba0a5c09501324d5a013c027012a00cc00f8031270e3eb41de814b1141020e342840104b6020c30c861f109e04fc9c388550ac62524ae689d490ab250cae689b4909f02540198097039e3c0445888af0b76528c127923927b22242200c08308021884342d387130e158c4c84401a70e27f42b189c884b7096c9c38083080227f431089908803096c0418563139218844c3425ba70e096c20089bd0ac226e2200c5630ace27d212dd38703fa020c42a825b063a25a420087ad1036213a1dec8f50ac623c212dc0db01a221541129645077a007c018825b04ea0f9c342425b90aa59141de938703fa219409f8099012a0bbc04d88cd110e158c4e088f104ae096a443c96f11ea4f4c4a448658132025417780db01a2215411286f1003e025c9d686dd0b5e1a4242acf81112a0d0400f83bd2c8a00c47c0827501a21f941e082b2909f213c2b191b71369213e8db89d4877b036c06883bd044a211e1f2815511c50ef645383dd2bd2036c06883bd02aa089a1dec8a70f360ef442795f5108d213e06d802f081e0a54a47484784424e1c06894ed051e3eb404188b10c2222ba34bd3f92445100e36d948487730b3c1668fa08107020c06f803323f10ae619c86888253191c50240838572020c09496450572593c518412981be037404d809912ed020e09488a70572020c03c8403077225f2201c2b901ba00c414981292682020c03c80db07f60fbc20183b912621afc44086971db23c745224697825209b4b2743b981ba00c414980d10771100e06e812907f60ae40188293010601e40688a3107730f2c15782b104ca0d1c37588cb0dad0ae609482b90796287217ac6a30d4e180a15cc0830252271404a809905720f8c132864705ed0ae69a0895d00d20374068809b012a026404b889511b239144be8e37147a0d1c192905d224645347a4914f20120ae415b84c3086a03c401f84028253020c03c80df01ba1a5c17a812912fa0ee442386c7051e215430383411ffd211e041869707720bd4094897d078201e400f8031108e0d0442782b2908f020c34b8e8e87730bd40418697025225f41e08079012a0cd47c0919f056228f4512828f0c1e28c2094c2f501061a5c4828079012a0264423812906721a1474b82ef07ce289449388b707f6037406d86c7051e2c2415883f52b1e0ee479d88808253211c04c903b01061a5c518964501061a5c46c8847120a026c00f809900622894b0982750c2616dc3218a450c7a193c4ae86b707f601a406e80db013602540458099012e0d341fa928321a23cc4871904721ca20bc15c80f1007e10d44068129227918a601f86292c321ff438e484787f60bd4041869700f203740688a3d108e0d1c42a8e351461215600f80310d8e0a3c9da95ce908f020c34b8a3d07f60bd442389eb1449211e32682691d2e505c7184685812a02649bb42f581061a5c4828931069601a403c80db01360254045802f003e22040ba8865116e05640a192130f0e1e4444382f5108e102c42a8f711f7a3bc47df81250d09211e04d8095012e4fac4238a651e4e3dbc7c7840923c607840bd95411f21221e00f802f02b2036c0ba80d1079e089473e486581061a5c44080db005e05d406e8865079e221c1f788dfa14605ec8074887879e25f448289311102036c01781751cea221c0e4900f113305e47dc488791c6257409f8939148921960d28083012a02641fd82f507c24c5c205840f10ca44a48a28f5305fa0b34845486581061a5c24789ae90ab01a404d80950116025c7ee90691e32419c0ae868582c610d4078803f091e1a1489e484780f221940bc817d1fb11a5e06d802f13f605d434b8f3501ba034400f809707de211c0ac822510aa3f7c9a881791079215604b8f84908f037479a80db13f60fbc42a802f02ea1a5c04a80971f0e073c09f93871d46211c49a89ef110e058c7ef485581b600bc4fd81750d2e3cd403c8095012e21547c381cf027e244242ac85511ce036c068802f003e025c0ac82251132050c432ce411ef5213eb2282748d2f3cd406e80db012a025c34b8f87262e073c36d813f100e0fbc9c38ea31222211c49a8909110e27bc4b0834f23fe212e36081632655211e42380db005e05d4427890d128e3a944a4484781b600bc0ba88df108e219c425886523fe15f493a878691bf23cc46f891f123a4f4c2be817b204123ce49c88f51d4a23ca49cc6bb23fe4f4c3c3817b0f224122488c8e710aa244449c8981069a47fc99e86bb0722058c4b64f879e6a036c068853f0459248e24789228d2f3cd406d80d1044a1a5a79ac0dd01b60f0c1fc82f48d2f007c017815901be037406d80d10d2e452c9c38095012e3a447c3883d1e6a21727c3c09b02f205f47f88fed1fd615347c34697803e00bc0ac809b012a025c34b8a6523c6123c42e8f8b091e259406e80950062080c7738f9301e200fc1e287430bc617ac1498f8c8d2f007c0178159107a3e2c34b4f8f8d7e0e3c1c885eb28753e2e06d802f07860f340ba93ea8d2f037406d802f1f1605d41f786969f170f142a48fb89f0f123c4c84697812a1a5c7ca8f7302f620f279dc0db01a2))) (q (ReplayFast.packedGroup 6 0x121c2188d9b1dfa132423987c524b61f0477686231de23bcc15282a703d63ba413e8eee8f0308dc1818ef51dd2285402882cb14621e0412e47fda71e178c3e087630eba3bc412e82a71455188e9c18eff1ef63bd477585e92c7e3ba450a8bb9273612443b58efb0ffa16bc3118f858d9615027bdc67117612ee67748a1517713a3e24a8829a6fa10dc77a473589be0434038906d1de509f618a8099021a01c4b108efb04fa03b2312c0270bd617a477b93bb1dfd0eae39a8732872b19cc9304017812217fc77b806f01de036406a80d701a2005c7148111021a3c0477d8ee71dde12f433a82fd05963a3c92640178bfe3bdc0778043091e020438992d5002e446c7774017822e3bec00b84bd09823bdc2ff8efe802f044c77381171df603bc06c80d50e761ef402185e30122189477b848d072a200c71880170e321d6c41480c9060a3bcc77f85f70bfa0eac771817b0a62059c77e838707e216541fd859904290eae1d581751edf04d4a9c482980d220a43f98ee303b63b9477983ab21f1189608b8efb01b2010c24b8e310bc6093c389871b24fa1fec7b78eeb0bfe3bfc24b866f0c4a1dbc50a4f6f846a0c0c9b64f53a4ca020223dc1171df63d4c077810f1c52044c773847b1dd6036406b8f7b1dee3dbc1498ef3074a0eb4a5c4f7b82263b9c0878e2902f607740488069022e3bec07780d901aa123423685312c223bf4389871d0fe61f741828ef31dfe3ac433693470b293dbe01c80d926f93d4e25d84bd1df2421c77b447b82f60c0c23d83871e933bc479dd21f1de5117e17e82cb08be55c279ac5311c6d05b60f281e303be3b8c772816d1dcd3cc63de89fb237e46b477b85e3091e11d2794c4bf23ad3c9e0fc86351f953c7688f8ef09e0f3bc414b8ee89e0726e47744741802e00640b4874126d93c06038810f01d93b6624685a51df53a9605f80cb097a12ec25f84c11dee3be477e8eff0136421cacc89b51ddd3a8e17f83031dde4d4c7764e9789aa507a748c43b22690e8677883a11dc5366e038810d270607b42d48ef524363a44aec8ef71df610c425e8485004e366c27080ed05f60c5418c8eed23523baa748d0f3298a1502747c1d903ba076c7718ee51ceb04cc0b7427d84660bfc25e810309c2136c77e8ef9012609f477381df0bd64eba13ec093097a01bc51e8e750f8a4acc92d872d04fa07940f183871dc605b47724e75886a17ac2394e4b821a3ff47148a3d1c8b010c7184e4180861d0a71bc1751dc538d68d19438938313244e08efc9c6303f40404d9ba7063bd42188eff07a219bc77782a314392ec67778b27854e3bc2533c1030cea13ea51ec48d090a38a49c18ef494630b2c1944a2587423bc250ec5e71dea285424390fd286618924fed4b91ded27ee1cd8ef093eb0244a1849ef9dda43ac77249eb803207324eac103060e123473449c985961ffa4e0c4c3097a3be477d809b26c125b633885e905fe26f4008896c937b0bfc0369257249a08c411b82c90a163bb24dcc2a51de114be77d83d11dee474c2978ef28e6b1e9c32e452f9df60f4477b843f00ee0764013852f1dca07840f18ee31dfa153c843816f02e600842e195428a5f154c77e81e51dc614bc77847299df6178c17f8735004e01e418e8729097a130425f8ef71dfe3bf403b89b50232468c77947358006004439a49b58bc607b426e80770bfe3bac17f80270cd2194c0768efb021a38a424b8987132347bc77c4987812612ec394496d8cba1f36893936c87a319cc1808103091612f41e887cd0faa25b24bbceef0602040c2468e691dd625dc4c0c2971de125de777848d0ce612f40818ee90086020438e87dd12db4d6c2b384fa92d307640b94961a05e56fa4aec3e70152075a4a4c3430d22044415949478aca366a4a1d28d039d222679488889273105c1594935a366328a498c0f92591249e533856114d1247e48f82cf05963c1a48fcf03059a3fd248ed4131d6924462208528921b24347e984af1df5243625a84ab1df1242607e936f11e123d621890fc91e703c499848f189562ec22c8c1e123ea4a1c3ad81690b22063a40fc661103d239e00b847091b3123c314486582223f5a370c6e109a614fca5b886490ab190cab086650d11213e26994b70b291b8629f864310aa213c37586870cc2193c2b6858d0a2e14a437088959aee159c6aa46e1827e221c370882f0f1222546a5856b167a0554466cc0123fe32f244ac13f0ad2159c59b815517fa47fc65c48878d7252b242ac6430dd61a1c33193090d221004748885503e6508a42ac53f0b1a221c20086430dd61a1c33193090d223a4492e884f0ada2154318854f0a4e219406a81f7112a22c673e88a19552159c55648958a4e190c83e831d0da61054355836b28420ce40c481cf114222549e688af98ce15ac58848a19a1e2ed45a38c7318162adc0a190c0912b2c9c68248878c861bac4488690909f1bac3218691110e213c448c10f2a69213e32186eb0d0e1984879884f091e122c44881f91d89224637586430d0e1a44748866326121004a1148878dd6190c343866121e6213c72586eb0c861a44343866121e6213c1538487091645b2432c53f0b29213e32186eb0d22213c08787e5054e01648b4849122e5213e013884f10ca14fc2c6486590ca190c37586910802162c44348658c861bac343866310c9) (q (ReplayFast.packedGroup 6 0x32408d8e371c823a8c714848f1e52058c0bd84751de23b9c3e382970e3a392c7744f29802e1cdc77e85950b5216947c381189d4709f414f829d02223b9c7778efb2bce19d42458ab29c83005c9f981671dfa16542d48f8f1dcd38de01782fb0052005c3b58eff006a0cec48682930cce03b42f187811dee033405e803700421d148fa87c70e32261c2458473001210d421880811df23bd4714862d08b60a64a0b49879df63ff40888ee71c5205ec2479322921b3f4c19d47b59dee0a4c14a85e328c63ba47208e288f030cec3c0876b1dfd1e0601b85ff271d1dae19d83011ef505ae0b591f72bb917de2fb958486773bac17f8eef002e00bc17d876b1de600a407683031dda00d4285833b1fa91dae0148eeb0ed63bec1818eed05fe3bbc77983071dfe02f417d811b002e138477e83f90b720fd41c3835d1dce0fec20486330b3e54ec1d792fd1dc51dae1838eff002e1354751459192d20e74779457983be3ca2274c5e9060e4db43b587dd0f4e15e2015c035002e38dc2f1802b05123baa015c4e904f608c4018802b002e0c1c2c8809101263bb477c8309047a135c7748f0101da38a40898ee726da05ec93e87132641164618384c104f608c492b44e9806200ac0f281dd1dfa3b9c77984dd20f1114e021842f852a3ba20c8c2ff04fa3b9c07f84df03ba01b40c885e326fa421c879842f086e3be477e8ef5254a40ac3da845283230bfc07f81dd04664db43b1925b0f6e064477e84bf263627d43c0419189be47bc72d91f91df23bd421795de80a30c3c96e4017832238a400b80511df603543f2805909223bd20c8c01700a2125c77d401780a23bec00b84bf1fd5005e2748e2900a23bec7d08ee71de607e477e859f04f606442c880171dd6076406a93d10fca3ba402c82331dea495c1838eff1f1624322c8c08f1dca07c477944e99f423b9c0288efb04f63efc77e8ef303ea07c44c38ee31dca45ec99187190356164213dc0fd020213a20c8c5e304f606447144f8b802e3bac18186351dd924360288efb1df224342198b2789ee1f5c50ac7cf093d06460c88ef701d203549be875d804a1f9213dc5e303223bdc0ec80e904f64df484384371df23bd4049875c84f7005c775827b1de6261c7f88f8a933702443c0c0931dda18d477c475d808a4cd20c8c1911fb111b62429146832306442988fea8323014477d8fa11dce040425e80171dd601b40ec8ef303e23b94047819108da1cb4959848b08e911b600b8eeb05fe3bbc0288efb1f423b9c25e810108da1d720c8c0170bd63baa028c0511dde06443aecb271c510146b0081911c5209f477380ff002e3bac17f806d03b2035433689b91dd2014411993710fca2854a50802513362abc3ae87830efe4b3c3f9936d1fda178c8e68ef68ebb3b9c07f80171dd60bfc1958ef3040607c40e78b3e80a319b40c88e2926e2285400b8eeb1dd208cc0c88e2904fa3b9c07f82ff01aa3bd43c08051090e3bb477b87e5004600948e685e326da1d8c3ae825d0592142c7794191832203e47d645338d0214220c8c1911dee123c77989870a663fc6933932283230644779898783d607d4773817b1dc506468f78ef90126005c7758fbf1dfa3fc40ec89871dfe0644934932100fa3bd47748007239e178c92b93af06063bbc7fad2491dd9064600b8eeb00da076407480d50e261c6439d937b254a1d6c18182ff1de63bbc0f581f503e23e2c3408ee71dc63b94284917b0a9a16640c8961504293fc67df8efd09923bdc26289909fdb13247f5cfbf1df9005e7d68f8d002e05ec7eccee303ea3bca71ac0ff01f613a6773827d1c51005e778829f1de613a439d8fd903b207d40f885331dc645ec77b8e3502d23bfc00b901c8a6707640fa81f103f23b8c8bd85331df913a63898f8d1ef603a407d84e926463bd42478fdd8ede3bda7ecc9811dd23dec3118e2900860e1c07d807d0e261cec7798f8b83d607d40f88ee71f163b8a7e9c9fb1de53efe0fc8ef29f5b3b9c7d0c1eb1de53e4e26584c713223bda7c8c53108e938d677981eb1dce38d47c7c17b1f1b188c7144f7b9f0e3bba71ac62303f23bf426681f11dca023c0ec80e91c5203e47bd8e349f174c147724f8785363bc271ad2ad1c6a3bda7bdc0e901aa039c0708e29017a0c141808eed1de63bbc121906d03ea07c40fc8ee71dc63b948bd8efd02f60a54774804300fa4d2438983870e760a4c39b8ef70bf21dbc77a85dd142a12545574e35811e4a8c022876f1de9261e03483070bd2495c3f9800727d1189603b802701da45f417d8317061a3bb47758eef046e18949b6876b0f4e1c922bcc3070972137426884d70cbe3bf477d8ef9092e03f44c3857909f511ee07e9334802f090c776823b1dd200c4015847b0bfe005c71a8ef688f7090c776823b1dd200e4018802b271e3bdc2988efd09c2468c0fc847b20ee3a5c08c4e53860a3bfc17e8eef002e11ea5dcc48f019a02f417d8075004e10d45dc85e3235a0a4c20b8eed006a3ba417e80431dde020438987bd08e2366c771853108f6468c77e4d9b83ea05d25dcc0bd0e86010c7834a31891e17ac7294a2b8226444a50ec4bb0866127a3fecef50862287239ac29d07a23bba13ec27d0c470a7c778427d821a3bac311938304fa3bdc39a91df27a23bb4012803d1dd2285411b87fc84fb3bac2f593831dea) (ReplayFast.packedGroup 6 0x38d400c8eff03163b8c0f0808f0cbe3bdc19d811b002e4b1c2988efd09c23ac474b86430b2a169c34848258a865372297c82500331e14775818b1dc6078432f8ef7067617c4265801915a63bca00cc01712d2006471a8eef039b3c7477940198cbe3bdc26587851dd617c40c58ee303c2023c035833b0e621ccc92d87c7144a39a4777852f039a38a400c800708ee058c9444e6983163b8c3c28eeb1de2197c77b84cb03c20cec047806b0e62496c2f882a127363ba2512c65f1dee132c0c58ee303c20cec04787851dd617c494a49698cbe3bdc26587851dd617c40c58ee303c2023c19d8387252a16ce32f8ef703163b8c08d8029005e005c077827b01da3bec26984cf1dfa16cc77c47858cbe3bdc0c58ee3023600a40178035002e1e144b480ef04f638d477d8eef06164d2c02893630526133c77f8efd070e3be42f385b292d3060c3c2896903163b8c0f0808f0cbe3bdc19d8a251dfe3bc414f8e290bce4cb2512c08f03163b8c0f0833b00d6060c3c289690e5e47d432f8ef7023600d418c8293070e4fcc77e84e11c8125a632f8ef7031600a40178035002e12e426584c91dfe3bf418c829301da0d7409e851f29b91e160c1818b0cbe25a43c28efb03063bcc18b8a2503163b8c32f8ef7023600a4017801709aa56840768ee7130e04443898e290e7605ec7944785851e3e1c77781831de60c5c512818b1dc60784047865f1dee01ac19d84bd0e621e1433a926d0655289632f818b0f0225a6ac482f50c061a9409e465f9de625a45128eeb051a197a512c18b1dc600dc51281e508fa3bf2512c33b144a25a42f18ef315a6197e32f83871c6f005c1fc4ad3861a0c4c7778eed1c6a27d2311c6231dd526f64de8ef2944b12e482f49eb805200bc8e58ef2937b102c9a14969806e11fa32fc03708fe417c26e8efd03163b8c25c81e509a23bec13d811b0676135c77c8093258e01ac39987dd0e621fb426f8eff01b200842f187e51c52125c33784fb0aee197a312c6251dfd24367c38eea8937044c773817b0029062e0c5849b104b3bfc3e9c31b1de5126e0c5849b1dde1ed61868ef28937062c24d8eeb0ed70c5c779452f9c6a17c4a038f0289373e4c0368e350936062c0998ee5011e0cec398925b1de603ac06b83131dda08dc0e682bf1ded126e0c580eb01ae04cc772833b005200bc05d80cb03c6076c77e8ee71de6468c13e9079062e3bfc7148eef1dd60afc77b8e6913aa3b64a948efa857f005c312418b805200bc00b87d301da062c77f82bf1df2126c773811514563bbc297802f0052005c3e980ed09363b9c7fe818b1dfe28ac7778673098203bc779876b1dd604cc772808f104a26f224dc49b1dee062c77f80370f6a13048e38efa904b126c77b82bf1df2178c84347b582663b940ed876b1dd6062c77f85e90ed63bac0998ee5011e0cec0178029002e1f4c07680ef12d23bca24dc18b1dfe00bc01480170fa603b40778ef30ed63bac0998ee5011e0cec2f884cb09363b9c0ed8968893703bc13e8ffd147a39a471442bf857e3bdc0c58eff098e126c0178029002e1f4c07680ef1de61dac77581331dca04dc19d803726fa178c4f58fcb1df90afe0c58eff0ed63bac2f88a24831700bc01480170fa603b40778ef30ed63bac03681331dca023c09b8135067600dc5698ef91c6e20943da86ab0c660fe47768387046e49443b192cf256e1f3c39682bf03162432412c017104a3bca71bc017026a04dc7798ad31df2178c7d48a251ded2b4e31888250d5528960178029002e1f4c07680ef1de61dac77581331dca0cec2618a2503b63b9c13e8ffd147a1bec7144a25811e4a541c393a493d7023c0f18969a68a4a52486c5c309424e3c21a8ef6904b0ebc1fc47d38fa63bcc3b58133026e005c13d87811df6134c267855f104a38a407d80f91dde3b9c20792a6904b3b9413d8efb099e3be42698efd0a9a134477f827d039e181c13e8ee71dd609ec77d84d11dee17c45af820115a51f4e77987d31de20e744b447d389721dac775806d02663b94047833b00421cc4396873324b64acc3e988251dfe243426b84cf1dee3bec2f889eb01b2200c3f28e28921b04cc772808f067612e43b58eeb00da1ccc3e988251df23bfc25c808f067601b439987d30e5a4acc39887ed1da224342a68efd09ba134c77b8efb0be210d432e847309e2127a486c4b9006e0084250843308b63bd2412c4b909be138426d8ef71dfa3be42a688248f6b1ed477e84c9271e3bda3dac017271e3bdc25e8efb0cd613fc2ca4781805200bc00b80ef04f603b426a8efa8ed728943b5470389961cd4714848d0bce1c0a3b5c137026a00d4149876b1dee17e62fc86010d551dae09b8135006a0a4c2fb8eff0bc604cc772833b08ba1dac3118e29121a1e040f18efd09b2134c77c8efb0f6a25da486c4cb04f63bec26784d31df23bf421a854d091e4b3423947818bee188c7148eff0996178c047932c8ed704dc09a8035052617dc77f8029005e005c076876b1c521cd40888efa8ed700bc014801701da03bc09b8135006a0a4c2fb8eff0996178c0998ee5011e0cec996802f0052005c07681e303b63bf47738ffd24ba25da19dc03505f60cec3b58eff121a0a4c3c08ee3026a04dc2fb4781805e0bec01480170ed63bfc01a833b121a0a4c33380ed0cc2178c3c08ef7019a)))) (q (q (ReplayFast.packedGroup 6 0x62e2dc8eff032238a400b830704664d3c776818b0f8249f438984e91dee132c32944e9832238a474781911c520204022882884670c1c01381911c52005c07584b90c46194c77b88111df619bc27482371dda49241198ee88ca7123c37d46238322062a2dcc027032238a400b8019061e3bec076827b09be136c77b8ef926761f1492d874300863ba414a8eeb0f823fd213ec3010e5906465d889b90b723bfc013807103223bec088801704fa13440768ee90c4638d411993f705963bb41898ef28b73009c03881911df6044400b827d09a2163a13ec1911df604440138071002e09f477f84d50b1f1f4c076427d9dee064477d867113724dc43fe41918c46002400b819102de3b8a0c8c2ff1c6a09f477381dd03223bdc25e848b176d064613e8ee703ba38d42c78ef31de225b41528eff03223ba22c7c4bb132114be25e8485278105b677f84db1df2138477e809300de09ec25c823b04863ba477682fd02da1cc498c911a82db0cec0b643959dde19d471a83950476090c77480851dd90e5626b8ef909ba3bf426f8eff1c6a0024149833b1f1a0c3624b830c867707941d0430d80d2024c18084b9072a4cd4815803d086e47ca141ce5b092e3bd484380451df23e1c7778675121107362718e350e51062e714813b81f23b9c71a8eef04f63bec00b8ef108364a9a05fc64705f101460ef92a48033045c02840139dce38a40bd80bf0196033400c807500263bac7778ef11de6487c1c380148033009c00b8019061e4d8a009c7d3002e01d40098eea80333bbc7798ee71c52006477580170fa627ec1fc40198fa6005c009c805070e0fe47794009806e197c77b80191dca002425c84c909863bf42c78ef88013004c77e800904f638d477d89eb1ddd002632f8ef703163b8c0048eeb00263bf4014802f027607747738ef304fa16a44018e291dfe07343298efb13aa3bbc92e840f2a2d0736075907682770024775865f1dee3bcc09d830d06260c6c7778eed1dfe024411b9494827707340048eeb02760e1c779865f1dee17ac0048eeb00323b940c58ee300d60cec01a89f524ae3bb4119850b21d63ba492482c907f6493c777413b8cbe3bdc0048eeb02763bfc4cd85eb0676002494a8eea827704ec0048eeb0cbe3bdc19d85f1252a07360098efd00323b94014802f002e024c77c84d90aa65374076413b80263bf400c8ee5002e03ac09d80931df205862a9859682770024775818b1dc601ac19d872d259e04ec77f831524a23bb209dc65f1dee0cec2f8828280131dac0098efd00323b9409d813903163b8c19d811b005200bc01a8017039a00240b08eff0bee266c270829301da0e1c96381dd1dce3bcc2ca822307e9058629785b91c52197c77b8f8712ed002629780131dfa073400c8ee50cbe3bdc0c58ee3067600240b087351dfe16e4714817b1dce16a43c28ef901261c0a39ac18b1dc600240b0816300263bf40e6865f1dee01ac19d811b1336138439791f51c81002629780131dfa073400c8ee5027604e40c58ee30676046c01a80091c5209f477381dd0b723bfc2fb899b05260e1c94945b98cbe1cd477b40098cbe3bdc0c58ee30a5e004c77e81cd0676046c01a8781001207747738ef310063bfc2dc89769007138483b478589b247823c0c0131dfa0064772803701263be42d9c4d90b1f154c254400980d64a4c39992a3070e1f1c00482930bc6200a297c0131dfa073400c8ee50cbe3bdc0c58ee300d60cec014802f002e3bec32984d31dce03b40ee85a50b1e154c77c80930fe61c4c4c341cd805200bc00b80ef04f603b42698efa8027073477580131c6a3dea009c0191dca3bcc0098387006a07347758317052604ec09c85f71cf23bb40488eff0bc6062c77181e50cbe3bdc298806b0676046c01491370e661c0c3e38efb1f2220742978ef92bce4a6c7734013839a3bac779831703163b8c0f2865f1dee14c400c8ee5027604e419d811b006a4fcc3a287c70b664b1c048809300263bb477c84770bc60a4c31b83ad0d5516ce32f8ef70f023bfc2f385b28a5f0a7c2478e28839b1e14777865f1dee26f477f85f10f6a005c29785b3070e0732297c65f1dee26f477f85f103163b8c0f28531067614ba4dec7851dde062c77181e50cbe3bdc298833b0236005c187878113364b1c4de83871dce479477949bd8f0a3bbc187878103163b8c0f2865f1dee14c419d811b226e05ecaf382a71c511e160c58ee303ca197c77b85310f0a38a413e8e4d1dcd25a62f8852e8f0b38d40c58ee303ca197c77b8531067614bc2f88eff1336062c771833b03ca3bc432f8ef70a62046c00b9137258e05ec1c389bd1dcd14be7278a9b08ed0066779802f00323bbc2978029002e38d451280ed0f0a3bac0c5865f1dee3b8c4b484bd13823ff47148ee7268a20124b4cef30a5e005c9a2808f0f0a3bac0c58ee303c200647778e3512d2178c19d92948033006477f818b1dc60784047865f1dee0cec08d8029005e005c1878781144a03b47808113022e38a47738efb02f612f47789293070e3cea512c0191dfe062c77181e1011e197c77b806b067612e426d84e109aa1ccc77c8efd1df61f1c21a8531091611c24b4c9691de60e1c2978e3692d33bbc29787851dd6197c77b818b1dc600a401780171de625a425c84bd138203b47fe8e29100a3b9a4b4ceef1de6) (q (ReplayFast.packedGroup 6 0x3bc004803d1dde0bf40078eed1de63bdc121848f2646005c38993971dc900f600a8eeb000e09ec771802b007a3bb4729842e807b3bcc00a8eeb04f63b8c0c88e2900263b9c0bd802b01de002412180171dca114c9a44017a50a257428540159de2001c77982ff1dde487c003827b1dc6064471480131dce05ec01580ef002a3ba4990871324fa3bcc06680d9070e0e7c1cb82811462178c4fe4015800e0bfc1508eee8027001c01581131dde3bcc17e8eed06023bfc17f8eeb019a09ec77181911c52003c77b80130e263cc429888031df9004e01581131dde003c77b800705fe3bac7258f06801f001c77982fd1dda0c0477f82ff1dd627ec8df40078056034c003800f1d4a3ff2007c007032200540158119001e3be400991ef1ded003e13d8ee30322131c262800e802b3d2400380cb04f63b8c01580ef032238a41c38fd31dd6126c00383871fa63bac00a84e30056034c0c88ea50231005613d8ee3005606447148efb1ffa045c77388051ddd004e13d8ee30056064425e84cb09923bec7fe800f9dfe004c77e4007800e3bac779827b1dc600ac06b81911c52005c007817b1de23b9c1cd8e3a801f09ec771801505e6005413d8ee303ca3bf477980071dd6003c0b6803d074a030477b802b1ffa0644714897710063bfa060c02b1ffa09ec77181e51dfa078477281911c520a0c20885f8807b00ac00a827b1dc607847728ef3000e3bac007816d1dde03bc06b81911c52002400b803d1dda117c783403da50a087487540159de6001c775800f02da3bbc13d8ee3005603bc0c88e2900d24a2401e8005008a010c9498ef51dd20e1c0b5400f84f63b8c01580ef01ae06447148009002e024404780c10006003c7768ee500fa090c94287130a161cec323816712ba104c7b540079de60644714827b1dc6001c778817b1dce102c0e640079de609ec771802b01de064471482bf07f6001c38c83110eb63b9c0ee89310ad20852003c02b01de0644714807d002a000c003431188163bc215fcef3039b00ac06b801707e90056015827b1dc607747738ffd03ca3bf407781911c5220249918ef5147a396c77b4007802a3bbc13d8ee3005603bc06c81911c5201a43f9872d251250d438992cf000e4c8c9b684670bc6120477b40159de609ec771802b01de064471481131dce077400a8ef1070e10240b68091011e27ba0b6c27b1dc600ac0898ee703ba045c77d80ef01b2064471480690fe64a24389804526463bd42468fdc82d708ec01580d701a603440c88e2900120a4c2f1803b2aa610dc77c928b1ded02162d48784805705ac77b802b010a13740b68efc810b05ac77b802b04f63b8c77981cd002e0784772809700ee079477e91a30c4900ae1888eed02d63bdc03b8017005645f4779402b832238a4034802b1c6a021477582ff02d63bdc26b8ef909ba3bf4952877f057e3bec26f8eff0ce60cac1fd83111dda005c7ea8ef286230afc77d81cd02d63bdc01580851dd60bfc0c88e291c6a01a400b809113ea1cb42f192cb061a3bd421b938f26fa3bfc075924b07f63f34779430d808a124c71842bf857e05ac77b807709a2005c013858e85e7077477342bf9dfe3bcc0b58ef709a20afc0e6c16b1dee01dc00b8f931dfe073477e84bf098a3bec77c87d3253907367c98eff04f63b8c065816b1dee00ac71a81911cb63bd40e68efb002626d492941cd832238a4065816b1dee00ac0428eeb0976124c77c81cd210d09ee004801702dd05ae004801704f6032c0b7816a84f70644714802b1c6a021477582ff0bd6194a119c4d320ed05ae0b58efb0056021477582ff032238a471a8ee31de208cc2f1827b1dfe009c32984c91dfa004c2d58ef32346102ca0a427b805602147758ee302d63bec17f8e35002e132c4b485311dba3bf2119cee30056021477582ff032238a471a806904663bfc2f884cb12d2254c92b92950fe6001c0b193e884673b8c0b58efb0056021477581911c5213542f5848f12a638e44168efd002616ac281416b8056021477582ff032238a471a848d097a17ac37d408582d60c4477683191dfe00ac71a867113020214774416b80ea005c0b58efb253a3be413d82331ded09ee0b58efb00ea005c268827a846705ac77d8075002e08cc77e84d304f7009c076423382d63bec03a802b032238a400b802701da135477f85e706024a2c0b6c27b1de105ae03a802b063a06447148017004e125c0768233072a3bdc1e88eff02da138426d82931dfa3be41c3833b074214c40b595dd000a1f1c38e818a84670644714802b1c6a002400b82f31dee17fc26e84d71dfe3bf477c828f051205d4119830c85e700ac1e886671dfd09ee2c8823383ca3b8a015c02b1ddd062e2468e3082771c4c3d9849e805724340158027002e17a42f58eff1dee0c3c179402b9e9200ac0c88e2900ee3bdc24780751dd604ec1c3818b1dd20a84778418b8502010c7a9402b8b723bfc013801700563bac11987b501d900ae0c585b91dfe009c0c88e29002e4d2c0158ef7052a3ba409d8474805712e418580270012005c40884791df609ec01e91f3052200aa13dc1911c520c2c013801710223bec24b866f04f638c438d871d0ff61f7431384fb0d9616642a0418b8316243223ac1911c52123c02184b90012005c3a180811df21c4c26c87bd1dfa11d47c883a11e69) (ReplayFast.packedGroup 6 0x45c2844e6f812202347a248b7877e43b215fc6a90a32146ca6b82be86bb1a8c353860484fb0f9c13e835d1ed614a21aec3e716a20f8c5868b2316b204fc8ff87870ac63e1c5b1427d87ce2d442b183e307ce0f7c5b18a5d161a2c8c1a68b3316b23e1c3c387a923fe0d941ae8b1727021e4c3cf827c86bb0f9c5b18517168a3d347c58b770d8e1aac45b835d2bfd22de1f38b630a2e2d147a68f8b16ee0a3c45988b70872550c0108e6e9f17184c8d38b729e9b16f42e18b730c262dda737c3e716c6145c21c83e3161a2c8c1a6878706ca093c5a288b3116e39bc22c8b730c262ddc363946e9cdf0f9c1f1952b1e9a39ba7c3d2c3237256fc0c189db16fa15b47bdc6b90dc93dae5a885171ea7158c5b14f4d85860932401c80307fd1e763ce92e2969315a42b0856716913d262b38b4c95472cc45fc814315453cee8e486388ae30d3c8d98f691e562064411817703be0474842879f0f624a648d792e307fa1d6404882fd034e47f407f8e990ae2084279ac4db09513cc615a962e9e5319a4273426784be099c01d435f848a17e4147835e9e3b2dcc30e8b7a9e2b050c77d442b88562bba786c5670ad62da2783d3d529dd3c0e10383fe9dff3bfc84f867121893bfe33a866f21413bf68b191430ce6459a77dc20327a53be69e195be9def4b8c97f922294b72b74551820714b53bd68d6829306322e2a1cbc39707e109f6adf83fd07fe076c13e4ef3834e0ffa778c1f104553bbe0c1902c96872d0c5b84d9b826a366a776c50f0afa14da775c6b50d5e3222774cc870d8232aa773d2f50c8111d627a84749dcb37a42278d989dc703a407580df2a560fba5dcc1db1771266e08a899a9dbb0834512478183b61e0276cc4c91f213ac635c942e9d4b13049ad454783c6151a718c6a51c613a8e26193d69c8b125c7224533822e14ca313c6f30c4d11b625e846c83230f8c0c8403d822e00f274bc1e9254d3a3e2e3960a84830904afd40fb81f6587a73bc0f12c0539a601f96189cbb133c8464e53834e576a311c1bb0c45393e32291e89c9b190cb114e4b811a3c520d1c1ef0345390601991b49c770d74a9d4e398c8654ca71bc64320f938d626094ce9c631474ab24e2d8d7248323a1c0fb0e8536861ad8da09c5310dc4884e1589a2247a700cd571ada15dc6b24de58c7218fc26f8e5c927324e41584dcb820e1d9a6e2c1071f5d36060309226977303cc73b4bb783c258325d8c23d0a152b4e02f843908b52a6e0f8917c91eb121c47a4a3d8d4238b2518c69f0d4e16e2517c153029a1712512c3ff25e648a24fec64b238927ee3ca838e93eb0f8419f821d085927be0b189de93d71b0ca0b82972769277e1a795c493ab0f9cb2349c1869e4e02424c6b907fa212437249bd827e531a4dcc28f276d26d636185bb282e51d4a37499b89aa03324c8c3190561261e1018f7686570f7c379832a91bf237c759453389aa14ca4c0c63f0c720c543354977ac621a424b6c09125ad247e2d79332813b027448f8f0492d3044c1164931ac963c32486c277063a0aaa484c163072522ae29f8ba70ace2e8a416d0891ff205ec74a4829862e0a4a40ec3f102c6403a404c53f174d20162b689da900748641c745df8c8a177a1b1c34f101909f61b183d5023e1d941ea827d22351ff625e84f88fa748a42e988230b3a4cfa3dac2570f0b4dcc914433386661bcc06040af9ec202ba39ac28f0bfa17dc122835e8cf7124439a440d863607e420683f88cf3187430d8d8a881b1f4c3da831b03f21e1433d83e103ae04b404b84e10aa20e8c37a86790dbe1b1c20686ab072e1fee19f842c8fa719ec0fc831b0fa60f0c1fc47d38ada00b49d185d3136119ee18d95808cf31644758440d8b8a103402a86790cf604623e2c1dd04211ed60fc831b2346025c3c2d60707e919fe33f867b0dbd1e060be95e285731bac15c477f80ee54f204ec09d123e3fcc16890008ed73c348fc474f81ae1d3a39ac4b50ba23532398c10701651ca665e820d19591c6e26784a88e0713148c946fb83a6016c0e8465f80c201740ea46538c8e4eca313c3df284d09ce1f182732a451896096819c8c4704b40f3819c8b733c3423f45918de2424a009c013145e164430f86191c29164651785911c3516ae2c595448b23173451794ea8b1f192c133938c89d3506490b9246867b1bcc325833d0d2113961f381d0898f1abc3598dca89370f8c132846488eb13c46cc445f96b615ac6cc4453806e00940ac442f8136136492a442b96f6050c62344298db21b742124411a02e3f040bc8eba881715bc6f243d19b8a15dc6f543a59bda530470043a183ce22aa1cfcaab0ac22ab21cdc3e103ad0e5637a83e120090cee21286f50a810cae19e84248623192c28242ff8c863b44993863885e70c0c4fa42bf87ca3d32141c0ff24990a068d792e3057a09f6215818e84f70d3c138c1632671090e3618540839b136483b419184e2055c1c1416d821602b20b5c6a70d3e0eca0b3c64d04d2505a066c31b24e1032e07f827c81830f84214403d861e1a041a3402b8202139200ac3dd2bd1004e4ef8d8113c2361a007c05f2aa5002633584db0c7d001e77980151dd63e1c0048387002a3bac0c88e29000e3bbc18082fd001e3bfc7768ef7235a2ee42fe93b11df1002600a8eeb04f63b8c0c88e2900263b9c0bd80070056))) (q (ReplayFast.packedGroup 6 0x20826f2c1f12915265619f89949b4f0424059401d803a3fb26c0c01d1fcd352600e8e5e984b00746124a9b803a3f8a51cc01d1b010afe00e82be84cf00741334a2f803a3b8a514c01d1bc9288600e8a2e933700744cd4a1f803a2a6a4bbc01d12ed286e00e935c815f00740574273803a09ca217c01d085d171600e85c48667007419949e7803a4a72007c01d001d272e00e8e90935b0074af24019803a0062066c01d0199269e00e9542932b00749af498b803a58224c1c01d253524b600e959892330074aa94915803a54ba489c01d2a55240600e94d691d3007472048d5803a4972459c01d20f1226e00e8e3c911f00747b1487d803a3a7243bc01d234503b600e80ec8077007401d4859803a46c241dc5631ac920de8f7860c8ab70f948494147828e156a410c01d01d258047c4470da8422e221fbd42118990e262e1959686a732fc30d8cc286a331bc30d8c708573192c15c42418ad615946a4420188b2454429440e5aac204241a340e3803a3f8caf9803a81c302b435540d38ace353a056c01d1ec101de00e94e680eb191c36f4073aaf2075a038c5311f59019e00e81512a6100b67b7816e803b523429f801c80531bbc1ee837d0d461b5a00ec0e100520f8406980670dea088436f801d005a05546d38384805b0074070802900ce08849d1802d01c623a200ec0e1078e474401683c112260d2c9d186b5135a00a41f080670dea1b7c110801d00e1019e01493a301c20f844d6801d00ce0f1c20d83c1082a00b48e889130d6a0d2c038d23b027e437c0eb4067a74626b4070834100ce21dc310885880cf00b44d680e501c20d047a68995134e01c42078067277901c69d1802900ea01cc03883b112261ad480790ff1d6622641c4817902aa48ec8e8406789e6260a014c0e100ce02b400e802902b201c44d68075066a01dc352852904820aba03bc0ad00ea03844d6801d0052019c0ac949127da01c403b841904021a8432290048403019c05680e1135a0074014815929224fb47968418815b20ec05680e1078224640168067122600b444d959b23a102b600e802900ce056406989ad01c20cd4056887d11aa22cc48081430402001a033c9ad01c20d0403b8075078e019c7ba903116120d444d680e1078e0f74033838500ea01dc8188b091435019e07083c7135a019cafa879b277e286c4d680e106820d4651c89151441019e00e80e1078e034c4d68335015a01cc033887d11aa22cc4f3892d02c63c24100c09f13950606218845080cf2464366881710421e44386888f00ce20ea0bfc4312551019e016813f01c20f1c0bf8067113505fe01681fd27ea05fa033c02d027e019c9e28527106e262c1fb938102c610c41a9835102fe060410095ae943709b407083411452287c50d8a298c22186c5144a1f81c20d041368a1e935b26b4070807500e20ab4158824f078255f2816c7891ef926c6379907a935b038403a8071078e0ac24d0c6f507c24ad24ccc6b10705057e0af8f2a92c70fe42144401824a1002238c4bd08e124ee25484018a86063a070c0e1005a258ca488401077e0f2c48989ad12764f1c8aa493b81c200b420083cb135a40b44d083e5127652343788957133124ee016902d13421004070802d077e244c1e589ad2366205c8dc89a71f4e26c2358c6a90a511006816802d13424744200802d135a1ac436688190f1224ec975824f1c8600b44cc502da05a10049d1502d805a40b44d8502f84da390a816c07500ee181c32791baa05744442f591909eef55d48d74a2d87ce0bc250dc615143524563078a2c90bf02ec03f483b90be15ac41d488f911e15ac48a481b83be084213fc6f1201103860708963005a4e8c13f844b1eee40748aa94910406206c7b489129eef47447bb80e12746038e071813f005a262cae6893a9eef03849d1896303fa3dda80ec15507ca406e29486a906fd206eada881a933318444cc481b805a01dc03a83ff0f5a206cabf86cd0d62268213fc96301c209fc0fe93a31eef00b47bb898a87ef01cc038891c84ff01cc03880e30a4e3ad4a09949081c701cc0388e7d29210386a8480e301c20fdc016827f00ee01d44cc9515203509fe03b807504fe00b44d386eb0dae1b0c80dd61b134109fe13f802d0c1e268213fc07700ea09fa804c64b2b45246635986b512314016158860920030d0400946938fc21a4a7fec6390c7e0c5497a4ffb8ace32e27fac34f069a2f727f9d1ef1da13fc60b195469fdb54642928d809fd700dc01488b7213611925b6c4ad10012d6e5ad8b550afa2db27c9ccfb0c3a3312612c09723d5305e60b8f9318492c9659281871a053c7e04680931e3d153e2a784d908893bae3598eea9fcf46c42944fe38a3e147401d4fdf898219cc27d4fdd8b7a3ca44c04efb95de10ac67d8d451df6311a7edd23f1c393f6611b830305793f4e72995871f0d3f3606c80d50b293f2e7e581db03c23f8a7e5d0351fb53efe32385cb058618ea7d7cfaf03c2077481e4faf9fbe076c7f34f0da35a18ea44cc8991d6522961f188a49b4f4d940eb4b4f9e1a2d3c2b48da69f5b11b43a4820a9cbf026472f4fa1811e4dd2283c0d50a0d3e4e61b857d18313e46a308e0a9f1f15cc2b78d629a9b35342b58b3e87730ee40034f8d97aa2f5c3078bd29f1707ac8b14f87808203e40be807c9ed7024417e872c9e9b) (q (ReplayFast.packedGroup 6 0x15f435385368f6b20ac30d86cb0f6a2d0c6b28f068f6b2694415861b1f0a2d0c1e0882b0c36187c36589a10cf20d4c19a87b51755269641589a50c36187c6af49a59056186c5a1882b0d963594783882b0c36187c3658679135226946858ab306a6173e51281ff236e208c3d88817237220643c486b3247a4bac91f83fd0b9e05140a082530b021b8c06585110e01173e97585cf2b6114de35786c72afe181422e864f0a6e4bc4a05482b995a3dcc365882b1b6a2dc27b9ccad1c3a3dcc6568dd915ca1b1c359882b16e2009c14783c119de567461d83550ff6056c7188df49ee732b45728d3b10562dc44c38dd89df3053c01d4cad8c2a32b44158b6f0d9636d62b58db49acf2d742b18b4a995b18846ad86b3195a1b1c310882b0d96009c14783c10cf22cfc1a98aaf2b3a300c1aa87fb1c62056c6b34e319c624fba0adc57d0a1e0edc0ad86989ddf456c975482b905639063658012915f060cae0482b9056359461d828f1bb246dc40b91b91c8237d471888ae9c8346e470e857d1fb522be70e8cef1fb63bbc77c482b851e188445786cb004e32b41f083c10dea0884213842d07d60fb419f80ed0cf2356c720882b1acd32b631086cb0cf232b46834f038ac636ca720ce31197316242528556915f32e44574daf852255fa6b2c6c707ca0d540138feb077e0a3c2fa4cb99972351e2b38dae9973514445b86cb1a8e32e41e086210d960a3c1a9867918060d34a3b87850ac204fc1278d67112238c42944d59a88e4f826a3c5671b6932e63108cb89a07159c68b4cb98d9619e46838edd155d32b691488230f6246ec592c67107f91fee1aa80150ff62c6e09583b6915f35bc3108e068ff724043cd479984461fea394c17724c50d461a8815d18e2057c3948b4520d233141a78d8b0d7635f43138ab5175a35840b1879918124caca0e479987ba1642394c72902bf05747b1815d1b16057c5a287991989057e1a8815d1b1635f4638815f18121bc455a89fd1c823fc46b0415f82ba362c662815f168a1e662b287991ad5057e0ae8d0d198a0fc47b990c882bb057c457815d2452206440b879f16362c949718f31030e2aac13d8d56964b32e458dcb1b149a09ec59c415d915e0d440ae815f168e35646638b47069e2adc6b193810f261e243cf8f7d25c6302c0c181871ada276c2d494e8915f057c457415d82be22bc6aa815d2452174c6568819102e208c3cf8f310f624b8ca2081871a063c0c6b2415d915e48a440c88170f3e351c79892e3164a48a440c879f25c6205c7988f6902ba080c0c38aaa9ab315a46bb4cad995a2c6c9cc8cbc9a8f32b458d93c7151d057e0af8729ab960d422a3c4a70c71057e84590fd0e52057c2a38d05245243bc40b85731e62340a466ce010ae615f46ac42bf908e0afa2a3c34f034a46cc51285471e5620640fe81771dba1e243cf88cd07aa0f940aa94c682bf422c39490fd02be2a6413d8d0082bf06940aec599069e46cc87791bb0a8e3cac40c815f099a09ec0ae879f07aa351c2b187e68e530d4484590fd195a443c54787291ed1443e3788a8f2366205c3c88cbb02c6552c2ad8be6a1fb331c55b834f1e56058c6b14547869e46cc87791bb144a3cac40c8823099a1e7c3d891af07aa0ff417e8546a1170d446398c6d18b6422c6358edd1509422e87b841f211543de378855aa1db058c1a790ed27011e666388d0d21ca080c55a435186a231c46c58cc50f3243dc6b54f31a3724b0c7989222a1ef0d3c55a8d612702058c876c793241e1e7c798c56d1e611e663cc8cc4a1d7058c2be920ea1cb1a5c3ce90d18ada060c4ed4f73956a055428b852907ca31c42d58e3d1ac205cc4e081630f2a3dcc73087ad02fa0ffa864ccc51b1635ac6388799956a3584716879913813cc6ade89da8dff193c3cf8f310ec9151e07f86fe86a30d4c2a383510cf243448e0861b2366432487750d18a8e35326aacb470ad63552864c8190ada1e7c9718183030e43222a3c353034a0d4400985470cf143264ed8d6886a30d4c1a88c6d1afe2abc13d8d5a8ec71bd411080c085e70d3c35791bb23663da440c8817104643bc0ef879f0f221ec426691af071e0ff407f82f284b70c9412d45478d760d3c2f186cd1e5643bc40c88170f3e1e4497183d3071e04943e0876324f6151a33ccd7f0cf23622862c6670cd203b2860c6672716135c2734837906e139a850d5f91b01427e2b58d52966f15ac6a3424184822cda84dca4d0ad62aa2846c5691559422e5ed8b89189a422c12b9372a11731c48db8c68a0f34c1c4e04b3b840620fa59bcb3b0ac62cda836c02d076141a62b48d74a0bf417c2b585691a95417e59e8567166d417658d8cb98ad632e2826c33701d9411e6a9856b1689411606c80e904493d5605686409ea341147aa84ad09563d427aad16b096a3d52822cf5722f212bc8b6503585fa43d2802c023058d01ce03981d49ff70fccb034fed9aa63f9e2b18d6a9fc731ac2b38c669f5b3fec65e4f898a7e3d327baccff0ace34127b7c20d275227026b9c913076d35466a885671ae5034e0698d709ec7354c2b38d749ec330042b38bfc9e9b52ec6b74e419c823022796c2af1dc60aaa448c2af11220aaa771c10f0fc93a76811930c86a70d4c66248b782aa22da748d64b0ed5397e18789909c83095c5d64e3da7061d2c0eb482181ce) (ReplayFast.packedGroup 6 0x3e3c6bb514d808200fc0035145856220a42124eb5852e51ba295c52b092e124475a513da27a18746ed8df70afa387a89ecde31bfe15f47134799a7a21f940ab838488171bd43cc43a588160e9289ac9a906fd44c640885b4874b3744708857d0749102ea60840b074944a607592c0a24f07e41d180eb07f1448e9fd917e8a573aec24a916c84e709cc2954dad8d860f2c36b4da588b2054c5194d9d9b5a36742b08da4a23f44c42e289a69de756fc77991fea223093c16b4c0da5d6313a582cb050ad630320b2c16507212cde59b8b38a21f0ad48d74b9b840a2e6a7efc203165d2cc65988b0e98ef51f463b430b86160a4a4a1c17321f24de406a81e912853ba653c856714ed295615f9328949f29542b38a4e98bb09dc448419382e205cc09a819296d34eac23f4b318ad63172597cb31041a2da2104cb2f08120822139c45708b2149c1394a5794ae4f6c8c58d2e8207040c7ef46b38d663ba2776c6b91dd9084e0808212833f07c40cf4f1f811e3c7a6cdc3a71b352dae0938b6a9f3301a489e4f2789c23c9a468c6c11f311f9e0f187e684e723441394b658d6a566a015c1df0055084e0ef82128037024c00d498bac8a262a28dc1710a3614a2596d60102e5295e5968a57041a2d92606c565181940c69bc817106b240c287ec28d065a0aa2877c88f03a121a63508868a1af1d2c17c50cf8d52146c28c8901070143262b58ab89a3b2cd42b58d1c9fc30f94a904fdb84d6018c1c2453b82c614ec9c04077878e0f74354851b0a3201da7e9c33505653e161109583025a581a63dcc970ace31ea6d1d4651b453be606a8ef89acf1b6436d82f085cb0b9486749479ace15ac4a34f49804e1a84a5388589dbb0d2c62b4071a2c6457c807915d1e9e01c48b24e5187e208a40fd4e31a3762d4a711c54d1fa5163e1f380ab0b1d0f461e88573254137ae1a082b30562105c18c83171c6136e60fc842682a3162c50d406782a209ac130806682a30f940c2838502a22452033c3e500ce24541bf433381ae035406c821d07f20cca68bcd170ad62cb26d9c56b28b136b62b185671bd50576365815c9b1353742da4d6f88ae0d5c4d449239b6615ac5ba444d924611326b4d5371d76123c8b94b079bf215bc6ee4b05960a158c5834d4d98f2158c6464d079a0e295a666cccd19c5346664a856718f1341e2b58abe9a072c542b58c7899eb1abc3714311862216d2676c0d7051a53b265fc5d51d8505ae0b5802c97a303641a3482b80ba01840eb45bf8b764ed421b946e82b7115c415411597a204540ad85bf197e330ea218cc18c8a4eaa2dfc26d0b7d32fe65f8615291132fe603861918812f465e886210c2a056c65f845728863614721824f0f0a330265fce4f02b52b062b58ac097a304540ad80270c8a390c72793ab28b6093c4158bd10c3236243c28cc297a3388c3c28cf497531bd48e14b6f9536155a581c64d21ad16fe2df86dd08c909be1378263007526c6a0b945b04de00ea4cfc0d726251f8e3f188330dc920ae2dd845917550eae1f2904e822b056ca85815b0c920eacaca81150b7e0fa42c847d38ad62c0a08ac6f1004e0f041a08b8f022a41ec18d899b07da20ac21645cf8cc64e222dfd45b004e0efc1aa826d0bb60e042df89a888132cbc101820715b50eae0ad959520be173c0ad95950c323d241d5433d8de61024a3391ba865756ac19e899b06551e0e1a089b08b9f056c3248e51294601942dd86c7004e4eac148d46f05222eaa104c56b1a31056e0ad8209133e107c3c18d690b9e267c45b8fdb0fa62dbc30c8c0317522d0465f4b6f97a230e46768b41a452208c3d888190f3e1e14ab783fc94171864601499f8b9e1e0c4cf86191a99267e5b7856b1b59173e6b48783141622dc30889530c3e36144cf8d091aba2ac460285cf1981282e30f86110f062d042b58d4e8fa734e430c8d068413082450586191ade0824a2787d31a0533362b38ccc9a0708246b48d02944b15a45854a0b84121e0c70c87831ad234e47028edd15c50eae7c28b66841318446b4878302b636e46988e0f15b61abc50589530cda28942e991bb0d9a07fc10484cd10461ec41fe8301075536e63c18fe10c2236e2845c56715813f863e98d690f0618442b38d189b73159c6dc4d938ace364a7c2c56b1b493d262b48f489ad3056c37980271f0a35a41f583ed07820d044158fe1044603b427e8fea90570d0401386dd195a41d426a882aa0d300849464d699f0a056c08ac02707820d047188d690846135408a821b01da0c64a764feb8c861a427edcd7f1f23186470c4f739f2237a277cc21707c2065437dc6fb251a581a720c039058d38c637984290d11092e125863c9b6b140c9998117084535a63798cad0849359628b88829ab30e741db4d0b87da109a656c6dd2b212eae42c89a696b7050c5ad4b718dba55a2474c02511d10e761aa839d02de04ac1bf4b43904648a24d4c1571df126962ca81f30ab9261e80b817b1d7520ae27f80ec903f13fc27e80ec8ff70194a4e47b58b2e16d23c1c15b0cf31b1c147881e8a6f145c6ac435389a21daa194c7830651056e720882b0c36187c6af8353051e1b1c415861b0c3e1b2c0138537078219e478387fb02b638c46b445378f6a20ac30d861f1a16261c55943538f6a20ac30d94ff0c3e1b2c559959d06a5056e28786c702b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ed605a837d0a7e055c1ab840b122a1a9c351801502be148c0a78d6f0f6a21b408b82b290db580428280eb058e3d523dac0151ad210fc23c82b31ffa286c36c87b4816b005405a80d10a921e64433d387268208a446f886d0ac2219a41ed341012a025c73e92fb10790cde1f8822911be3e3a196c0eb17a102d605a8265066e569419643378f321d2c08780be865b02d485b83590d520d5c4528157226a35bc0d0864704ca0054ad186f702e216347968e51065a435c159432d86ae0cb419b8db90525092e9be938f210e03ac1254aafa076393433090da924f457c2459162816b02d4321907d0a81128e3218e390c710bfe48c8e3905fd02d6251826104d644d442c85c904d609b400a8d6f016a0a642a089270d8636b430486d923de3ff2493c3f10b1a23a48b240b59ade00dc0b88229155e39f405a89269adf00dc5954aaf87e200dc0b885c904520dcc6ac86ab034216342a086c3155e2b2483990b314b6295c30781ab14b12abe361858d11d24f7a50dc0e701aa0d1a493c3f10452068497d8a4e8b270d1cb1d44a386fa0e142518d6f0bbd128e1be8385025e0d5c4d48d590342055c35386a30d5200542c986431ffa128c8e983ad26f216347288a1b124e035c33287990c763a7c154492785263cb22c9c37d070a04bc1ab89a91ab2055c00a83f10d52378406b80d501b20b1c0ba8593016a2abc56489271ebe44cc16790e8955f055c280801507e208a44d48d590b26149c557866b090237f47808efd1dcd2abe280801507e208a47968aaf23de37f414e8f7321c22334873848b21c53dce28083f104523dcc7c08a570c3a174446691889f03426433a90b09ee70fc4773c3a522c937f69ef8d691199378600a837d070a0d5c4d48d5907e237842c68ac922c937863cc837d070a04bc1ab89a91ab20684353801504524de42c693df1ca215044668db90a0235a46ecc4812aa240fa6dcd0c51b5a0d7436c91928817102c7964d59894e3592676cdbf0ad62df2474c8e907492f5e924915496e70b1c0044b2b894e57fa2b2cb510aca367a583c4d70c812ace52e856b1589272e2e4915123e619aa4d5d4930ab126766db856b16ed23a647483d10c1e4f2c58343d187a237f42b78de091d3232c3078f7291970f4470748a78aca37fa44cd215084520a644c900e8f372f4c30e8bd68d1b3e4c67845ff95562adc2b98aac88532dcc2b28df6805310a4014848909264632214d1871d7e12348c143dd90ee1a321e4d38913010f1eb1f8f80802b00541e383c9234a40721e3c01507ba0f1c2a0822113420e540aa8b2b263a0742205c30b056500561e38014875b19841c4433b95662aa42798aac80ef33bc70e8ae5193e09ec6ec40299d821214762401587ba00543cc833f021a102c8a78540802b0f74ae183dd00ee45ec03b826d07760f7403b8261005200541588fdb119644d42e4833b105233b48f6863f0db24b7c214433b8b9200dc1ee835511d2272c1d68423084a10a437a91fb130100a67ed809b087244d200ac26d005201dc197833f002a229c1ee82611fb644d421b803706a249246b496011ea9005603b8527002901de465802907ba393c03b879b240a0e1415982af114e1aa41ab835102ae0cbc19f913505262abc8f784a30a0a113203bc02907ba09ac13089ab05623564414801506aa17fc0a7809b015a01dc35583ad067520a61589145127220a437a919e8bff0ac472785ff0066034406f847f0a0a11344ce45ff802a053c1aa83dd00ee44d405684490d5617fc1d684290c7135664d582b104c209ac46583dd010633b44538077226a2abc8f784a3094e45dc2268240955f170c22486010bfe3b9a4d5c26104d6393c01483dd067e2abc04d91ef226a128c282844d06a22abc1ee826104d6026c89a84a31c9e47bc19f8505089a00a414a832f01da26ac01b801507da49241d891550a82569c9888d0b8db216d24d5c9ab06a12abe19f832f052a098413588cb00520f7455788a700ee44d42e484491a16556c81f4d0b8b9211241ee917d08f203b468586d90a82086c6dc85b49a17556c31f4aaf87ba00546ac814f2492455436c8aaf2b4e342c0b74aaf86aa0edc51e869f118240fc2249134919709947e9402987ba00a429f88c5139e11bc1e191a504d6098428086a10d3e232c818901b231644d40a791a923de129c226858d119a2abc9ef840f22c946a6224848121e647ec07191a9119a4f7c55751a98a0214aa8bdc52707092abe5598ab10c1e2aba561cac315ba13c455e503fa3de45ea195c32b207d46961ee88c50d46149c1bf515ba2b63a524d5c28f1ab126764ce89ab0c1e268a8d1caef0c3a2b9a8cfce01084544d648a9134958713bc27a8ac288eb0e9423a84f5299145de280840b0a0911ee23d933501e23d5a766d1ef28da1902750cea10bd217ac8bb4ea1a206179c8854e9b9d9a3a6c2f38ea0a327431414684e7094603b28c5c6ef078653148a24f558a0a13544f380df1ea945f6282960110221354303517ba4a619028add103091a441a004c0090c750c5618a82c6a2ab45448ea80090b9247ca8a8c63b0c7a026c056514f87ba0f24377842c9f034afc1c24029879200a22ffc5ff24a50cae7c0832a9d9b17a4766508da40e14127c7d08d1499380606b80e7044d35661ee83550d8e0ecc1f683550d8e3562466c8cd1c02) (q (ReplayFast.packedGroup 6 0x64478e830f04d60dfc214cd6f08b50dfe78e837f08510c3e2e1801507061b7436d8445055a181c187956123b6199c08485b525f653742a991530c6a556c01a95fe888b170c74f85f70c750f262e1833700520f2c00a83f102be11141e4837906de0ddc25191c723de00e428c88391f5217e432386412ab60ab2331c029079601dc1a845fd886e396c8fc90451a1643020c8c5c3086e4e7c8fc8ecd00460644aa844458b8628cc29486a10a3251bc14b828d13321b741f190c11d3e18ec222915280ef188430f80768b2f165c2c9c5930559165e2e182891d3e17f448c86408b2700f430344a38b86005422695a90a4647bc7d486011aca18e432082ad0db2191c184834723b63622221c17d1cc10e2658b856b18fd0e166f38af102c632aa19bc02907961502136c3e5070a017c039424ba4a6585c34340bfa10e092c01c84a280632834564402980621b7436d8029088602fc1c4859307c609b41dd93fd2bf20c2caad826b135a02ba136c26d29360cda2c9c689132224e2237d22b0d4214a2224d3d1054611221e4c3c91d7e123c8c143c9892a121c76040bf817e110c1c040bf8a4e02fa19bd45b12921f9418542459fae0c2a05fc03106f600a422186db0dba055c05f853f0d92252479687e50616148c12240bf80620f940ab86db00521b741bd8949029e110c00a8f2d0fca46b405f82b30616454405785330072198c843844d09520f2419b444989fe1a42221c03107c62abc014438980b24dc4a1687e487030e24294826104d607ea172c5cb05c90c3eab08346805300c4187837b00520f8c130826b06e609b436e8318861f110c014830f0a4e0e02187c03107c61b7400a86a706ae2dcc06b9561061e3c34155444380620e240a7815700520f8c36e80151e5a46b48a885970fca11221e4d0f91eda276a1c4c6b107010b762d788de805340bc01886dd140a0f8c16e90cf0a5200a413083712bf226b21bfc61f0c3a229a1b8c5c31e5247b431f402980620b7436e8a05219e14a4014801510ce057c2e183e307021a8c1ab83591ffa05c448c91ef00b20e24159866923b639f403842dd80621b741bd815707c60dc416e82891e590b762e18a0510b20b7431d8e9f058e556c06b94f285bb17dc796402980620f8c014826d04d609841bd86dd05ba0c641b9c1fb0a510c6622d95f9123217241bf42dd84da09ac130837b0dba28142e18d812bf2246431f8f2905b9066e7e28fc9091a3922014c03107c6150436d8dad07ca1b7401483810d521a9c1ab835916e6039c075819b13560f2429440298062005436e83e507c6150423786db1b5a0fc482f8501005200e49fe847f016900a60a7815705ca23046ec8b731352035c0758d590fca0f2401442e5815a164c04c9150857f2dec2b58dba80cf3e0c54d8558806300c4a61803106321a9c4608067004a211c41e835706b2038c18c86a7118200c4033802504ca0dcc15f82e50b52075a172c2e5251a4d9c22148479fc200c2187c30f2a4e0aaa41ec37304ca0e161ac8073275a4a3406a83f2863300c4a618031108e20f4714883d070a229415f8031002a2c2414a838516120a6417a8319004a00cc1ac83f10bc6199c44790ef03ae4a3406a83f3094e3acc7dc915f22864584020874290cf1bb46d64847908e019a41ec15500611ed607593ce8f3338342b38db68d0b46442478ec88c67545c83b462b8bd2179c886444381ae24e205ac0b5230612448c6437f930203ac5b942bf8a8211bc2218031203a3f6c22d8155057e10f4452837f0d461b5c36c8ffc8b2f035c06c866a8b2702b4319862b01ba272a251c5c909450c3e187834688f310f417f44499cbe19ac5e88938888700c404d80670872407221fc6bb0dc627ec418440b9b0a362c3088d7e87a30f4446543c7a7e21a121bec4a708910c46763918f091a4662185c2b306160aba139c5b12b4507ee35288c110b102fe1f88866816b122c243918680e309cc8d1403180621e643a5810f00e2099405f407180621e6405a8111002a035c06883c700e20df41bf826104da47b44d4814f0a4614fca7b814b0db2057c493843f088618fa038c0b50b2200c43cc80d1010e245405a853f00e20e14714957305322c24009407180621e643548111002a1d2c35180d1010e245435380b51f36043c1e3837301ae4bd4038414b8b6a2caca6e407181aa0364038843f1106165c2da86d90c7d01c629394f700e23564a6e4071a1ba01c2018c0b50a7e02d40fd801501b60344112938701be165c018814b0db20c42018c01503f60fc406d80d1044a20f429380dd0062102c13694a52942164a205c1fb0066037c00a80d123f2057c6dc85051ad109ce310861f15c907ee3da88a502ae42dc1ab8015016a099429f827302be102c0fd85b10c8e568a0fdc26521fa22949bc90b706ae26a41ac86a9002a0fc46b7864703421b7c41c85a71ad207ec159847920991ed605a80150a7e1ed41c2837f20360984136826b0d520d6448c815f02e257fc1f8894710522b523dac0b50a7e053c0ab85230a4e1ed42d785b1002a0fc436f874f015a424c32291db02be0acc1b989010d561b2443680288f6b1ed46dcc59101691ed629387b504da177a3dac14f0f6a240400a80b50a7e057c9bc85231ade36e456a89478c3e251a6dcc3f111bd21b6355843f0bf617e432092490561) (ReplayFast.packedGroup 6 0x96c4114479822a390c21444658c862232226c6a50ab111161e0828f1372544c98844298c3e0572205c02916091026365840b0c3e3e421f1c6610c8641d21cec1f507390eb632283ac86bf00a41af43cb8d8214ea1e4c0290e690f1e0149626877f01ac5b543bb820215e21d9c3fb08110e761ce93a481c73e0c07143ad81d63f721d5c6430d1105564fc8cb902a90e267888e2b0e624e740598a3306b10ab626682ac87074e1c28b89a687031334939437f92322dba1bec589094a28321bdc45908ae244c76143798b7a191431f85cf171501ce010815300e50c3e834830e86ef08841f086fa86e316fca5243598dea362219bc9492a590c3e1108f851ff50bfe0fb89da858b48540c4427389ea35dc2788daa84d70c0c8ac42618c860eb2126cb8b1da20b1c075938884830354a4141fb8b8620da0d8c65f2759057e15a83bc80e3081c3ce402980e200a4363835502be0a3c1d9942903ea3b7cb1485f50e2e171c01780212141053eabb8d8a8053057c0a788b7005106be9ca93e503a5061618d833682af36c42b38e08829f06bc0af826b029e055c9c3802904e606120d7c15f005206c413581fb0c8650840d7837b209e51520d7c15f0052119436d849b03f6508432180bf04d6055c00a814f061e02b40d782ff0a82098412682411fd60a742264261858a0abc95f87e529ba49020fdc26b02ae00540af8029029e0c3c056902f06aa0d6413081fb0d56057c01486c500250d66014849b08ca1b747968319850e0a2c5b9426b82be00a424d902f2462410436e826104d60e041ac831886930d2401d436f8aca15ac7a9436d9ef24f9a1b5c02305250cee31d863d0b9212a20c5cac30675010e021818a86bb0ee47cf435988b657e423c434995360df2162c865055d09363218e9f22a221941a44185a082053c0ab80ad06aa061400a85171ade26a4143824d058a0cdca4783b103ee10844ed435785160cda1a4c03d05650cde9ca95810ab102be01d84a7015d0c468a88099015a151c01d430f81b61524460816f2b1509ce1308a9b165624020d8c11500e106be1438f2c829708340a541ab89c226020afc3bf00e1052e1018afc80e340bc0af8071066e1bc40a5855b04e5052e19b807121ee00a41e5815f071206bc0d5802902be0cdc1e5814b03622d442b18b6321da2d620d8c34f0d76166410183ff0f3a1a5ca7188030f561eb490e8187099a1e7c3ca91af138216143f492cf0bd21f020d7c33700e243dc01483cb1566057e03883370de2402403883370c860eac0d58aaf02be06bc6518611194d06be0d781b1278e18445bc41b1a78e2dd20d7cae90c222bb20afc071002a2abc01483cb035e06c430f815e8363327430c815e835f01c419b81ab0c860eac55781af036209ec9e38b5704db184417941b19a0e06c43088a588363184456041af835e314c3088c54835f06bc0d88f690406184459041b1a78e2c7a0d7ca4b0ad62a420d5c33700e2190c1d581ab002a00a41e5826c83570cdc03880150c860eac68e8071066e09fc0388337002a190c1d58b31002a01c419b864307562abc187831104f62ca400a802900e20cdc3218aaf061e0eac9e192e307e206ac0d781b10b220ddc7ca8731000d0c4654f861115410c3e658861119650bd675587a0855b04943f3427380520f2c676426d9a3615ac5994071a05e01c2132c659249905562d580ec82972c8c2b58cce825338c4a2a407180520f2c0388012816b421c9ee863880ef46b4518903e80e30cdc0148071054a0a7c03b83e50e9605540eb838311c6086410f90c506b901de0148071053e0a9419b83cb002a01dc05a86a306ae2c240948059273d04a62e1946f006600946c040b587061b6c05a805926e21f9408685210b6a10a4a6e40b58b8621a4294407780aa4afc1b7837710ca1f94293815f29ee3ed429180b501b23ea48fc91ef09ce1b640a5407180e2099409483e5061e0e0c1ac83570d46005401483cb02be0cdc47182ad0c8e568c86082731072169c3b781d7078e02ac03b80e3227901c600a8029079604a419b83e5061e238c156815f04da09ac14b939f0c0e193c334866721de223c0c181d715a653ec038807706e21a3436c85b50ada0bd43d087a50f2a20d43738de7138232aa17ad2e319521874650426d802a00a41e5815f02520cdc1f2830f11c60ab41c18fb506921a8c1ab826d295e060c188877f01c60bd42b6864f00e201dc34683d50f421e943ca88350dce379c9c08caa8623170c471802500be51bc0eb828d1d3e223c766938a861f055409442ad94aa04a20c8d4d31bed04a601483c903221db4156826507c6191c09482f705f20b0414d811722f90ab61e48191066e198c01483cb208e211415686a906b20dac17a88390c5a57fc1bf42ad8792064419b8029055a21141e58663208e14842d2830f04c209ac1ba88391e1e0eec071837e861f00541c186dd088a164a156c5c3002a0de41b78157029e14949cf85970d55066e14482ac83230f242e183370cc600a41e58015032209941f186472b463ed41f8815f0a4e0e0c29085a70d4617f4301860906220a6c89e96430c6a57fa0c8c3c90b860cdc33180290796005482383f10a4e0644351835906da17f40b8860903360a6c74f80710f363c4404ec09d02f228020c8c3c900520cdc00a83cb0cc6411c293852107e2))) (q (ReplayFast.packedGroup 6 0x114c6b941ab8a820d24294805901c31f9406a876109bd02b600980730a821b141ad9421015a038413a8153029a17d435381190db20ac43e082ae82330f9c03a40e18d8a0d6c1a4852901c20f9c74e83b12b660edc6f28e3b28fe48bc980956b141a26b415440e1a84214dc13940ad802601cc2a0834901c250843628229035602b4293845304ea04641339209163504662c682a90a02088c6b488cd02324f7c8ea80e90e2d09d6362835b2842199c139c2a914364c0426f41ab8d8a0b641d883b71de248bc2ac40ad802601cc2a080ad01c3120407580e907ea137a056d421051501ce03994210a8101ce03985410d8a1b5c36c86db053a0a3c2a086c50a020b24143801304ea06940d585270a46054c0a6852b01c221b405640e18a02163411188cd01c23af48b7917f0752011407e808127be1c543ba872101423d620d5c28f0a821b1436b86db0a020a1c74e827310da28cc6b495f906ae0bfc159830f0356099a17fc6db1d3a09cc28b88b12a2e25a483b954484eb140400982750a4e0e2213ac50104ea21b417f42758a0209d4460828a84e714042c682230822448446683a5060609ca145c2290a021634111828b119a3af47e1817d21590a7614e829921ad09d6114858d04ea233475e8fc302fa0e7a145c58d04525094a1b8bb50516305c5648a5116b50a2e8918ebc80e70a3c2a086c5050e004c36b86db00e61d2c14582bf257e054c0a6852703a61f9406a80d9090202b41f9428b8a821b1414584532406015448983b50ec21f92145c2290e960a642a086c50a020a2c51985290b1a09d43548a570b720d6446690e11eb245bc33d917e86b3229c309861d07662a8a145c5410d8a1b5c36c80592bf2116c3f28919087a03644c04073851e150436286d70db60a2c143835900e6199c0a9814d0a4e148c1598a1b23b60d1c06c81090902074c056956b01c101ce36286d70db601cc33143598a020d64229945d071314ac82f4359851e150436286d70db20a1c1ac85290d4a211a1acc50129e20bfe6b4905e857f1b6c86a81d503ce486a13ac8e92159088e2c6850103162b248bf415589aa19aa009c115002622dc37a822302aa19242248fb682ab0f0400988b716060552111c3c10026088c45b8b0305620d040aac155057d088e08a8013078222dc5818155002622dc1118341057d088e00988b705160f0432082230c92413c40f8cac84470afc45b417f8c8a20f208cd10921c246048ba817f22dd021eb198a6e80c31a8417f4013878210941f68013051e0184043833f0fca0084012816f2b664f62043c061084a0f0400988b702320a3c1f68223285228f41e089a129da021c08883591ade244a111c6f5078242e4363835b02de008413a95f080c310941e080130d8e0d6c45b86f5023242e4285828f07da0fac1e18061067e1dfa030c3c10dea42e4363835b051e10b44d082a9049e09d473d802100c205bcadd8e7d111229745258a5f0f0a292208cc013051e109445b83c10446103ca764013884a22dc1e18407200204641e086f507da0fac37d842d00260f740888cac823340041e086f521720fb41f586fb1342004c1ee84ff07120462203c425080e22dc37a83c32126004a222c035004209d2212c8b70dea0f041e1842508460d0446586c7051e11144dc95130b6a58040b748e3a206132488448cb878240042114425916e0f0410d85af084a1b1c147816b137110961e1900108492306a78852a884b22dc37a83c1078610946568012916f0f0c2a048a79f823eec2428fbc88eb13742da4303874a13c423a4237846e0c0c4b648a5827e2572446c1e712d10f7607684fd07ba4902441c6c50dda1b5a436d0f3210e11fc220855690d31bb440342bf8dea201c15f8cc310d22d1430b8b7690d315ac6a986171b6d219e3228ba8908f2dcc18c9561056120f62de8008906f244c65f42cf859e4492410cbf5041a29ea3fcc6c50dae1b6481994170b760a3c9da8e3b086e09ba1abc6a505b2562c1ab95b28a6f1b141ad834904ea2e5ca2240738d8a14dc1ad82751cf601ca1bdc6c506f51f06ab08bd68357191c25381ab0b911e6e41a92ec8773001c1dc82d11f551dfe2e190c501da2c1c30647359c7600ea37dc6d90dba10b2334cd7b0dc9137ea8d948e86b3088c1ac430f82a6511c51980590565055637a89a1072a27d419783ed02aa0c3a1a4c6c505ff1a94354962885b3408c17f86b0815b28cc0a9814d015a0d220d7c6c52842201c36c86db051e170c30286692c521aa4abf84df0ede00a49ec91ef0a5200942298ffd22a63cb416c82df27a206bc06a906c82db311c3078c4280bb01740b646e784ae2f320a7c14f1c491ac628b89aa8d1b51e4709466780c209d2331c2af05660a2c1a391db15ad197e16185c88c83086c3fc435b806a0d6c14385f48c7b044c61245fda65e4c8a2fcc7890f3e15e20d5c1ab0c71173e9818e688b93541c07145978de627f22c9d26f084d1626abd85288af347fc4de95be82ab145c0aa430f86ee0c3c1f94565a25227e437a9259104242322a4c5cd0851151e37884651c9a198414a95628a7714a4292c06126aa0562251c34d1db911e69fe8b9684e300a408a84791c8609c46088b4b18f22d9455f4271805204542b58e4308f22c2c58a8b571246390c23c834b04e2341a24dc7290721057e0af903a84b7) (q (ReplayFast.packedGroup 6 0xeacacf907b0b8214fc0d7829287571bac3268c0b180a2f6c53a837502c60e34387883507551936375864d0c2630fc53d8bdf1836119c0b188d110620eae941864f075519365f08c4514fa30740b1838d0e1e20d4976853f186119063208c050c1e300a320c61d0c2e30e2203cc3b080e18743098c4082db05b461e463197ee29f41068c308beb30542b38c3487730a5c721435d80521b2c1ae8115079d0d7614b83c106ba1524721863086bb0a5c1e083cd0be9027604e83b906b917d60148c09184617d231ec0232c1d18c61e68029187a00a41e085490c6117d601485f50a92390c318ca0b187117d60148c47188630247db8613187915ee048911c8a6f15ec206449f895a127a27cc66f09f114be2a1858c8a570624519451fac8a142e014801289bf15343f344758052009c0094453803213842da44478de60eaa214c24f12190f762038d87022a0574721824f18de1ad436688190f1250641ee4247848e47fa1c7c6bb071e547491144258b761b0c75a44078a7e35421f6d3f925d90f760148c06876b465c6c14375880e0f7468083b51ab6358c1f6842516722e3c7db824f085231a4a0c878723724b0c3278375110e32ec97186e90306061c2b689db1aad10a61f69421022a3582212c3b51ab656541f6440faa9a3eda1f6c3dd1a020ed46ad8b3707da1bbc32291c287db357c6b083750c2a35721eecd6319760dd444383b51ab60d341ee93370dc6093c41788350f3e1ec40a883d307fa2ce415a831d05962e943268a2c87bb0ed46ad83751aba193c3288d5f0b7a2e2c15a950f049e567a1dac3751aba358c4438cbb076a18446b0860f1abe1bac1ee8257266e3bbc32783eb863a0eaa1eec3751aba183c6af8ba506ea35746b18cbb076a18446b094210c960ae4634864f09d2491c127882f106a1e7c3d8815128120f9c59c43b586ea357468083b50c2235821dac3751aba0ed43078d5e876b0ed412b83ea876b0ed465d834d25d61e1c3c883dc87d72e94195c3cd06550f761ba8d63110e0f341a09421296237ac634810d248653b21daccbb069a0dd46b188871aba16dc36e83df174a095c30792eb1abe1e1c8dc92c30e0a1434a10907518d2193c97186e90306152c2b685591aad0dd61f58375298a34021bac3eb07ba263c1ba8c6900520fa21bac3b51abe0f746b18d5b06ea193c2f1898d13120fb4203c02917fd0fb692388350f6220c43ca882f0f1213a41a592132a960ff41ff825304b2482c97781dd210a0474190873d0e821bf21f5c3dd076a357c6ad861b1ac10fa61e2888300e50f766618167174a0ed46af83dd1ac253146808c691c860c940148bff049e46821eecc690052390c5d98bfe876b19841bac3b51abe0dd40b38aae86eb0dd46b083891ab50ed61ba8d61076a186c6ad43b5a8e200a45ff8c6906960ed440c878906ca0ede1278e42876b0dd46b092291ac50eb62e18e4d06f347bc9584375852a356c36185c300522ffca6292b10c0a34048f7828f09ce393463486471abe50fc5d242e38dd61a2214acff325a106665ed8257171105463d8878f0f4a3bca094ceef198901c6324823b088e01c42548e4f1c86136c1bc92490d1501c611d807120f61bac34595950c9e01940944071aabe01c2098c11d1c7d02be8a6807e80e3390c14a815100ca14d411d809b0c920eb436d8ff709b618c4a0293dd054601c48e18415083210842938e7d1ad2426a038c2a30c921b6c98482e32492511c0c18263015e1724098819902660fa4076837502260ec473e8d6900e10eb61d68e42876715dc42441518c9216f42ed8649088e026c1d686db02a20eca1d6c67f0c920eb21d9c5590a3e09ba1d6c5bd2ab905461a085531c86192411d89570d0e18c4171809b280a10e40148977257a0fa4137814d039d019611d809b0c921bc483d86872612136c31894050bb64e2403281510aa618f4920415182a215641318a9a8477026c26785bd1c9e390c1d69389087208ec37884ff10aa276c4f3819904dd0dee92486888477393c72184cf27120eb42de809b0a2e276c1d983b504760dec1218ef486f70dec2a043b58b7a393c72184cf2712145c1d689db07660ed43628540876b393c21c84cf0b7a390c9c48517075a276c1d991f91d52140c08b8111035e1b24369893887671aac8f8813913590eb6721809b0b7a0eb41da86e12b2a19244c5856d234e06bc1d98b710c9e51547d18b52876b1bc442a887c8767424c33e91ed0c750eb62678e4f2712162ca5b43a580de024c261872c873f2cbc1028fdf1a650e262e6811508510d6675c8ebd0a9a39ca11ec23d0de20d6211ec23d058e035c07585032ad90d6611e82c7249219941d54287850e121c24a8e82831b06341d691ec86af095c96c43499d2247e2187c2ff29be16b2181c4b523b214ba07ac0f51ed50bfe25d84ab104d0ace24287fc855f1ecc2d642a98e761ef429884c911ce1cda14ec04500fe58dc07c908e85171dac1a98474850f42d42478e8084eb125c2458ec084e7545c99941d583ae22340ea42678d1e12a2111d51725c106be06b911483573e7474381791fdd01c65428aad15322a3c0388a4c81c3120423f80d90eb902b6229815912262c6a039c0130a8206bc0398541002602b40d5822300aa0382111c74b0a821b1415f86d6835702b42a086c500e6004c0d5920300aa) (ReplayFast.packedGroup 6 0xeec88184bd00de040c07780d9000a12b488284392c0a16cc2a1904b0a4e076c7d28e530b824a1c885872f0c6a40d2002c4f907463ce41dd9103020604348448805220e12f443e80ef01aa3f34a6e85990a8613dc3eb927b0f9e1c842a78ea310de00148828fa50aa6207c98a904b1f96063a27cc103074603641dd9103036e41dc84441b79e723a544029107097a21f407781fd0cae13e43ac87d9036e44042e784f7177212b4825941b2209173e40285a1220d153e07780d510de028c7518886836f06dc23543a3820621f408281071d2a422427c9325100a441c08183bb220612f443e80ef01b21c743ee854f09f616641d190fe8a9f042487d88050cea441a27cd0890ffa3a521ddc3bb09db13b479c43bb81b2040c72d910110fa201488380ef096a0eec87d8113021e3a542e784f92216153c843910511e219b48ea44f9898213e22a7d101100a441c25a810310fa03bc7d4854f220a12ec27b85991f99173e84487d90fae4b2c39088a70e810eee0818805220e036443e831d0cea43cc3b583dd0bf61a2a081c103057b201488391090b3e422408681130561067e43e85cf1001040e884819f220613b479c83bb2112043407a849f220903d60868e95007e040c4029107097e21f488b811321f6043474a808d00de201488384bf10fa03bc06a84b50c6a440487a82fd01ea4adc98c930b2636078c7fc8e75209503d616682fd00de0af488d8231218e26b445880f503c6079482581331ff10eee046806f100a441c25f887d01de077c38183bb0e5a195c74a810f0cea43ea381c103100a441c25f887d0efe3a5408790fb05fa43d444487d90fae4acc3e78635220a10d425695dd0e061274298904b0a86068c7fc477f900a441c25f887d01de195c3ec84b709ed195e03c81fd10fa035432b43038a4e4402081c805220e12fc43e80ef0206441421a84ad164d040e885810321f6043c74a8113211201bc43e8805220e03543f383030ed21f6432bd2cb0f810c0e08190fb022642240ef810f1d2a201488384bf10fa03bc06c86550cae0c0c880877f0fd2161c2a193888eff21f406a92b325963b6473b877f1ff11f9e844808d100a441c43e80d500561c4c3f34103811a01bc4029107097e21f4077830102061f543f98fa103ca21b2276c109020a0ac2021ce950086431a0cfd109111a067c88284ed1e72042442344eda21222340cf910509da3a540878847a1f60c0417e8847221513b60648805220e12fc43e80ef116e43ec089908911063e940be81b309da39da45bc87d11121f64458d2cb1cd1220e4029107097e21f407780d9114e1c743ee8882914f01e443e80d5116239da0cfc805220e12fc43e80d5114e1f643eb92cb0f9e1c840cf90fb0212044c0878f3921123a54256886f1cee3e94458c7171059067e402910705fa43fc4588f39033e22dc880419f8b5a1d442a1854d034a067c82548b781b21dba458d0f5100a441c0828e951c8a431c16f8bb0914f21f4402910701de13dc2568f390212299c87d488d900a441c88484bf001a3ce40828109020e43ec4448e9500d242244029107097e21f407787d5111a3e8441690232095223603487d90faa4b2c015800300fd222643e880514ce441a006c805220e442425f887d01de0364046800d1ff201ac0f287f3111100364029107221212fc43e80ef01b2035c068800d211204345158e9521f600fc040871d0fba299a24fce95007e201488384bf10fa58d2006c08d100a441c88484bf111a1ecc015800d23de127c882488d90fa201488380ef01b222263ea888389ee12d444148879f4a207c882487d900a441c06c887d0922220e3b7910090fb2014883848b220521b6825884ba0463fe2423c63521e920f62479102903f06940d4904b025a3a9a402c11702220ac23fec82d02fa4c547d247e79d2a42243e0ce770f3320b43bfc17d0e2e3e923a7c5271f491d064378fa48dfb422474a882d02fa49ac7d246e98d7e194442846c9876e48e212fc25f0b91197e32383e705f24ee4055865e8cff093c33dc325234104f6822874f184a444c09e439f873e296a221ccf708863892333c6d907ce02a4b1c895c87570c7415a83aa85e34b14adf824f0f3e0bc43d592328887199c22192eb258a1e1c0c191b90d91110e3a083610cf6350433f844317aa53d41928e172b2a3882221c67b1a821dfc3b2879f0f561bf43a083ff01fe07f43d0834523fe013409f824f034a0f9c0e88db70ac61ca46fd86e9032a065c5198fd502de2bac71e84428eff093c3a082b505961ba45ea47418cf635041fe87b10e811ba61b0867b1a8219fc1f386e90efe1ec43d283ff03fa15e23bfc67f07ce1d0418e93b88cff0d8433f4741906a19ec6a083fd0f561e7cadf81830d931b246db46fd8cf635049108aea8dd336dc621878723724b0cadf81830d93158c6fd868f900a19a233fc67b1a82310c5bb8f1515d519ee33d95030f3119ee4ce867b0ccd19f63ca93808cf719ec6ef8e1708ea32941a58bd515d6212ca0e467b90ce1e62333c0291885198e29f85008c9b03e49394641940a43122e0c1ad023e023c03784cb06021cbc943893a880f10cc257870329a2028a1dccc330c1e30ba1d5c64b14590d761ae802907563024611942b188e5654014945e87570a6c14b8029078a0eac1dc8641080d0eae13b80290dd6)))) (q (q (ReplayFast.packedGroup 6 0x5e47fc81e91cb605cc811806128da47bc6bc91092096157c88591050a9a045424b866f1ad648ac1ee400f800a003c880802b1ff200b42a7402b8056003484481e902e605bc02483af21fd012693b95128057003c880800d21124e0c158400f89223ce425a804b00920154007802b01364414219845080573a5425a804b001a4224015830d222e1c5439085690ea1003e0248e951e721eec007405580923a5487d8f39116212d439187d10fb2200475282cd221643d431a8a1d2209012679c8049003e015c02a90c71f4a174425a804b001a422400294ed005602b43dc8454815b12d407b800d21121c8c3ec875109ee06940d685990742412a053d0271ff1012600287e48057130425f910b125a4422006c00d1ff205dc0158fa4801b408c0068e95000a00ac02440a590ee43fa051c00500932ef498891091f4a00140169101009e412c0d381fd27a21d2c79c81cf01e6101c88290c7220217448f79103090e177c59f402d80b23cb415194ec8057003474a80051fad003603c81fd105a003403c81fd0f31005e2039104801f1c74734400d83ea43fa002c0d101aa0014351802d211200ac79c81051d2a005c0d2800d02fa1bf47d2835500b602b2006c02b1e72041474a8069021243ec0079109005a42240ef8805220e167c00684bf000a21f407780d5264a1c4c38c871d0eb61f7489f82150ed2412c1908fa0802f00ac00b8f388057003c884802d21122014883859f097e21f4077808d074613dc3eb87d50fb61c843ad80a50426028c0008049007e00ac8638e95054643ec18f80a6814b02947d2802d2112003406a81a50352040a052c805220e003c884802d2112167c25f887d01de011c0d980a5220203d497b80a281eb0034402910701b212b407a402d800a036406a80d71136044c79c90fb0cea00b439180d501ae036444d8f39021a3a540068805220e082c5b6910101eb4e24882402d805a3e9406a80d701b2226c79c810d1d2a001443e92cb1cee05e47fc8135204d00b6006800f2212188c82581e3000a00b411f80d501ae036444d8f39011a043474a803f022643ec4029107001e442425f887d1cd211ec38a830105fa1c8488590f5058e18d41648b6d220900b606a80d701b2226c79c808d021a3a5401f811321f62014883800f221212fc43e90c71cd211ec168871506020bf4390910b21ea2db431a9104801b003c00286a90a86156400681a5000a0354115400d801a003c15e400d805a422408680171e72003c884810f0192003424f910301ea4412087c0ef100a441c43e800f221212fc00b8f39005a42240868e95025e029488080050b0a043c0cf412f91621fa2016c0171e722014883800f221212fc002887d01de03542cf81df21fe00b47fc80a52202043c2c287e9253242143a7410f801e442406c85310ede440a052c4b525ee1d4200bc00501aa005c87f802d826a0e9c0ba4017900a441c0079109020e42242cf810501de3fe441687c50eb24b2c2e7400f800a21f440280ef014a42240db800f2202092474a802d053a1c4c38c937b0eb6043c8258017042216641208543031e43fc092812e802f005c276410f801e440443e8805014a09240168e95053a1c4c3d9810f000a441c06a8139033a415c3124017801e440443e8805014a09240168e95053a1c4c3d9810f2112001488380d50352005c8259105027206742a185ac8493043c0529089000a03540828f39049206a4115904a8493003c8808805220e041479c810f000a029484481b70ea21c7c9bd90ff1b363bc4a6e8ff90802412a087c1a5001e44044029107021e3a54016846b09d9043e0d2800f2202029443e8805220e043c08290fb1e7212d43a887270fba3a94885853721fd003e00280a5211206dc402910701de003c74a810f020a43ec79c808d1cb6440c03784bd04920acc2938fa5008e17ec050871f0fe643fc180840d22150ace0529089001e3a540828f390492001443e90ff1b363fe41dd8a4c849306cc3a741b783ba067e87f812f9b363fe200bc1b30565003e0529089025e3fe40ee8079005a01a40028805220e03bc72d9103097a06dc08490fb0b824b2c7b590f50492005c049808f220a412c09c800e802f001403c80a52112396c88181b7021243ec034812f1ff207744029107097a03bc01685c125963dac87a82490d52035487f80cb22163c9c09c92e7002d04be0028135262100b605280050d4e1a8c06a802d1059029600286a70d4603540868e95033e4404052802d09f23fe2052c19f2202034406c80d711aa43ec06a889b1e72043474a80050d461aa443e8805220e39dc38992d5014a12b488284390b66412c2fd8815035a3e940978063007628e412490c7223643d2052c87d1cee1c54390800501ae23cc05282c90cad067e06a80d701b2226c79c810d1d2a034446a90fb000a067c33ac2c905a2195e16690c721ea08fc163419f900a441c25a819e8c4b150c31245fb800a1a8c35480d705920b342fd46258b5a44122fdd2f521e9173e74a85c190fa4c921ddc54f021a0eec844454f9d2a13e60bc874e877705dc3a743a3900a12dc88342b3903e3e92081c625209500160818805220e03bc1dd910307463ce427c810f021a43ec8448005220212d4025867505661f5c3e78721104a153a002c4f9021a422408790fb07463ce40468805220e) (q (ReplayFast.packedGroup 6 0x412c17d808f03c21cb2053c02b1f4a046c08e80a6825f0214089c74b1e71021601580af1f4a021482581ad0087010c07a4085815e44040158fa5001a043c7fc811d010a44248f7910311c61cdc29887450f8e121c8a3410da3de440a07bc7370a621d143e39146815f00ac7d2800d021a3ce48f79103007e441c07a80f7036606b4844904b27063a548ad80af0e26043c7fc82a9010a4422087c133204d00fe8f7803e821b00140c4950b15a503d688380f700563e94023800d021a3a5407a9105230a465207ac10d1d2a441c0158fa5008e00348f7915b01e90436086802d800a00b2086d10700563e94023800d22021d443918739029200ac7d2811d023e21b207ac4b701e900fe267803f123e4222081c6eb143103ce00290252a5256da03cc02b1f4a421439e8721096221ba01fd103099e0014081803f1d2a57642828503221203cc79c8053251a107c067403f8206440c0158fa5001a01e407c81050e261c643de875b007e06940d98f392baa1db42a989d922120aa42108ff8807f0014087910111ea442c086803f13cd043e267800d000a10e42d985032212166440d410580563e1c7d24103a20607f40158fa5001a412c08f81a703b6040c74a804101f2043c3ac8757259649ec03f818f020a2762087c1fd2206040c74a80f900563e9482581db034e133c0068005042216642814103a096133c01580052bb2140c88481031e72014c8059280821b0c6c87f41058a864722079c59901e616bc84440f3811a1324037802b1f4a003400281df01e606cc939821105f61d644f3929903de3fe4298954e820700ac7d28047011a13240378599001a047c0f181ad0b5e42240798bb9073249cc3ab82c905f649ec0c792bb0a860adc38d8e4121e903c6298884a8193001404c8877221200ac7d2800d133613548448a1f01fe077c82581a70a9a0844afe8e52810300ac7d2800d03ee07b40f98ff92112412c0d387c480ab06940674045ac6e4cbc17f403f83e243fa015c303000a00ac7eb8e9502063ce401f80f1001a015488385af0b4a42248848045220a131421984af0192412c04081050fa102060969105010212742a181a0820b4b2c95c40c98352101a022d1ef0089015602280051fae3a5402a84bb0191040e0028081248901160028fd71d2a440c0229107097a01541814045860600ac2d790890b4a44240028fd71d2a03e4881800d0912011403f871305523fe439f90fe80ab02040158599001a0154b1b932f104d02060158599001a00140d281031e72071c0e090892096076c2939101020a441c08082110eb24b2cb1b8080820b149c88081031e72071c84481c12096076c01581a50b3200344328e9501f20412081c103060504260f0800d0e761fcc93f82fb070e0fbc87f4103820603dc078910710ca3a52081c02b000a04247fc8fd7034a16640068e9508d6441c2d7908902061f12084c02b034a1664006800502564c448848fd71d2a11ac88385af2112077c082c21102071d64965926881eb39dc07884688177040400685fc814b001406580a52215015600284b5248a3ce2015c02b220e015401591070a4e440405d800d000a3f5c74a80452c6e1c543db818108a2440c21980c9a3de441205dc005092602067eb8e9480ab149c259910080570034002852700564094a949109141a21944ec85fe805700142678502802f00342c68ac92211003e9ac8e76801b00348448005001e441c2d78017296e089a00bc1a5001a422400791070b5e015404081bb0392412c293910122ae00ac79c80551d2a00fc078800f220e00148ee85092212133c00b4081801a422400791070b5e015474a8fa502f23fe474b9333001a422402a8e951f4a05e47fc81e901be015e014801302e501560079107001a0126844937110ca010e2d785410b5e11bc280402b80860034844802b038e3e940e5800f220e00143a58e950082385488185030a02133c26a8683220a442c87d85e70e85010e0069089001e16bc883402b801e441c0069089000a4da40678e95001a42240f480491ff1003e02a800f001a4224398800500aa003484480f500ae089404080bb01921bd41fd800f019e00ac88182c904720bac17490fb064e010a02bc055001e033c00680572111020602a800f001a42243988005001a4224007805501ea086c0678e9501fa1bd41fd802b220612f403782eb0472431c17082e9010103d602a800d2112001411381eb21fd015e0f48ff9001e3a54024c17900910156007800d211200140e38fa500aa3a540bc8ff903d2015c11690ff03d2072c04a8173073a004a056c3fb1d2a03f4056841321fd02b602f800526ca431c0c490df05c2020687d95d321e9015e007800d2112015474a80fd037a412c0e5802b220612f403780050b5216c488486df03c6015c880805f26ca437c946804321f60b849658f6b21e9015e007800d211206f482581c71f4a015474a85a92212078c2cc81791ff207a4020802b09c6456c08f808f220610c407e84bd01024cd488b8f990e3a0bec255872b0fba226c88284fb09b6195488540558e96003a015c00f0e96003c0069089005601263ba8fa4805700348448e9502f23fe40f4802b00924402025c8b305610126811904b02e6018424991ef213a0dd488284dd2212157c2a68d6d0aee0c3a015c00f001a422421b87751f4a) (ReplayFast.packedGroup 6 0xb48839103003642240278f39009600fc882801b211200342d780f3091e003a027cff9005a441c00d90890eda072c9c185af22ae1402016c03f220a006c8448005095a12ac79c910100be372c0c48dc5034a412c01680fd00974e0c74a402d83c200ac7d2811d2206006c844803f220a00b439e929924f60e940c782fb0a9a44240f6889b09c2442c180830521f60b6c87a402d83c2138c0158fa5023a00fc8829103098601bc00d90890126003439b910903da4e0c74a915b008201fc05681090e25006e0068005005a077c00d9107017604042cf8f39009644043b381a504221d64027801b01763ce40259101000a017c946843708b6059ca78404f803602ec79c9103009e1d2c8ad404f807e441421a92cb2566006c883810100563e940068471010a54fc74a404b803602ec79c802d220e167c01f9105098a077c00684ab008a3a54248810109ee1f6c3ad80550421006e0158fa500a24404027802d007e4414006801b2096047c0d3854d00f2052200dc051220200b40ef803f220a00ac7d2800d011216640348f39003603e407f8e9521f6014c275883905ce025200dc00d00563e9401f9105005a077c0289101011216640348f3900963fe43a5801a80d312bc3e4401b8b32006c0158fa500a24404027803f220a00b426281df0ada024c0068e9500d2193439681a525964c7c03f855713b214748e3404b8112166400d802b1f4a0144880804f007e441401684c503be024c0068005023a1ca40259137034a3ce429891032802471a044d4b7011102560e2870681130144015858880f3204c729401b80f23a5400d8005010a440c3ae91c6810b00b401580f10a62028a03cc05122021254028802b220200b403c91031222471a03cc00d00563e9402780bd00fe1c4c17d803f220a131422e84830552178c7fc808521f63a84340815480370144880801b1d2a12541ba401b80f23fe40158fa50036046c08f93a12095006e03c8ff9010a43ec15190c7018e02f40289101005a077c01f910500563e940068005013243d4182823521fe442c00d80890a661d6c04b80950b325874108409980f23fe404290fb05f60144880803f220a00ac7d28099014a442c87f81f51022440c3a58f39095e21bc3a488f4814b00fc882802d098a00ac7d280190a6607bc2cc904b034e137a042c00505fa0c0487f90f5221602640444079818e00fc8828051220210cc0158fa5009e00b40ef8093001a047484290f1010a3a5403c8f39019243ec17e80a521ea0aac16f823c8193014c15190c7046a033a052c03f220a001417e830121fe43d488580c909aa16642844085a3ea1c64082405180a24dc474a848f01490146042810d2096025c08981ef01ea00fc882802d098a077c0158fa5001a0014034804101f201fc38987190f7a1ecc028875b05f6084407684d1220610d4aee856f0941044e016802b1f4a00347fc93711d2a010407c807f0e260aa4052410d805a00fc882802b1f4a15343c080f5a6e23a52052c845220502160158fa5034a06cc3b68f38809712bc176402da212012c881802d010a122c8834085815e4422016d109000a575c006802b1f4a44240168e95008203e403f871325960214025910301763ce402f80f51ff2077405281f921fd03d6884808501763ce402f809506ea012c881803f220a130c21a800d00563e940168e95008203e403f87130f7a11cc35e92cb00de024c00281f7014a076c0db904b21fe04cc87c8877075e442c21d85ed007608c437c81210246202c29c40a5812a00fc88284c300de024c00287f305f6029407690fb09c2442c2bd80cfa52e43d2016c02d010902ee0158fa5036603d2057c0052bad0216002808509a602ec2814085807e44140259103098610d488080bb010a1f5c057847300de024c883810111e2033c98581db03ba21b2067c66d0bc60bec32a910b09c219aa05dd101007e44140259103098600ac7d2800d0b32169488381010956011427b8e950fae1c844378112815f00fc882804b2206130c3df92b30fb202142cc85a5220e040425584f6810b00fc8828005010a54a488340858f9e14bc2d64081934a1632025c4dd23f211040158e5b0a5100fe0158fa5009642240408f39036600fc07a408180964224057910100563e940068005007e441c080808101d212e426b84d909b6440c8848085221612140ef859f042206940d380cf2502412c74a80212c6e120c05d819d0e261da42a1822f0ca2161a040c10d025e020474a80cf26ce0f9c0b085a700e905860408e9526ce033c097804b005614d42724081807e441c02590890b42003401f9107015e4404b1b87190eb612f4037812f00964224080809b00563e94002808101da0bec0ba8161209505d604781db034e1932097c04b211200fc883810100563e94006910903be167c7698085821a1d54042800d015e44043ac92cb2c6e3a54959910900964224015846d01e20aa4051c0a31ff102160579101090a0432025c04b099e247a025c09b220e04bc042910309ae012c87f4085801a02bc880812f1d2a58dc96580fd00d2021479c81751ff2409c08781e90042412c047818103c607348844181897a026c002872d05f603b426d910b0af60c0487a929721f505d625e80a7001a02bc880812f1d2a58dc389873b259603f403480050e6e44242d48535085e))) (q (ReplayFast.packedGroup 6 0xd840098517198a362c686810f027e47fc4b08787030646e42ac856d1ef60dd2087c517168a36944d783dd2ae6244c1ba912b0d72110c1da94e31f4e21440fe882f064a17e413e8bac821b565402a905e8213319c07e81091c86093c6398c710d5e3ec43c492eb189904262b3853f18d5040608a835081fb040407e8c6c820b27041ba4101870e05747c48d7c81fb03f408a8d7c81fb21a47a640cf88ea0d42029c0531c8502b606380ad1869031e06386530193031c0678c3101fa03cc06440fd82ce30ba079c0f3185e5654a2540f381e60e2461a40f3a896275406340cf81e6045461a9421019e0ee2079cc37014603cc5ee8ff5248e20c43ca802b2702306207bd247105e1e7c97181e3235e20c43ca88512b5a538c1c880ff1fb2049411b87710ee616042bf9299250e063c101816881e7028c7fa8bf317ba30dc35f80c711ee23e432886590cb617a41c782c92b5a200c3ca81df0f5a0a0c1fe40cfaa16031e03c8c33018e30c430b8c0080f301e45f980cf1802031c61880ad186a30dc375942117ba03cc07a831d1832119cb208a7881eb190c11d869081e7033c078d5491c8501e60568c350dd6033c2de88551c86190c06383c3082e0d041e687830562044403c40cf818e30c46008613185d031e0568c35019e0eb460080c7185e187461940cf818e30bc33080c99866187460040c7815a30d40638c3300a31bac02840c7815a30d472180c717e630dc2e18b8511f60c9406487f917ba1aec067864f10a1033e2e186c317163a7c30240c98d860a5c1e2860517ba193ca3540c7815a531461a402d8d861914860802c817b1b0c2df85dc815f0f143fc40ad815a0e2461740ada89a3004aca86211865029e2d7822280eb0f9c37b8074814b52641e340a38a8202944a580a701460f143fc80bc8147029c0148be9014a339c65e8c512a1a031c36194c502ce32bc5498b911996140419284f119a2028c0b180ad201a0a8414d8370814f029c052c02917d2338c0578ce9014a02bc6748ce3197a508430e8ce6814b031ca6280a4815f02bc67140c7817a029c6718ce50c2632f2053c0a7152502f66728ce70c2e32f205dd1b91f4d02be30f8cbc814b2a4c6288cd102c602ba051ca9301460292057ccaf18a233ac96d954b163a1c3c3ca88350f5a02bc92383fd0ce2339a057cc5119d6551c12b89d5172102b66688a9318a20b6467590eb19b1029e6688cbd0c921baca1093ab18a226d4672846700522fa4053878727fe3eda053ccd118a21e443ef83ca814b33446288163014a3db480740a599a231440b18ceb19a2029466c857d22c9029616c900e814754345498c5119a2058c4a593a527021e4c3c48f7d163a449c80c8ceb242a44a41f8857d0dde0f8466c851713b655140518a1f01da42fc2c98f7120060c5c80381bd028a001415d8f0881470f840ca81bb0b25026666a8a9702c6316204ac24f04e102262b38a90810b00a4015407d862a0932015cee90a7e2a04015807d14fd00ae0158a7680ff19841d6402b8ace29e402a8a7b005614fc540402b8c3629fc308802b14f901f63108a7480f34dc49e885e080d33a0c0bb8e6480cb00a46044061aab2176a02dc3f1008a0dd202bc6b710a101563788e43212601944e140538c860dec5c54051aabe555a027d3792966064a025c02917c501260fc83f8808b09d48c6848f1d89010e08a8be32366205c3c88a7f183e27045f6403f80b604b40e08158805b16ec2ec876f13d500ae33c8a7120760ad41de8a7280371a942ea8528802f15f4693400fa9fa05b2006d41d0f121eac35d834b0f0e1c143c8869d09d24684aa394bf24160ffc183832303ca14b4266859d29950016002800d23f2110400b802b0a51003600b9101001e3a54002803f220a003426884dd220e44242499637008a0dd4389856f055d005e002843723f213748848845220e51b40078e950036422401f9105001a005c811936b00c2412c2af854d092e2aaa00bc00509ba44240078e95108a441c07e910b097200ac7d28041007e4414049800d1ff2079400b90fb06024a8a00bc00509ba44247fc80e901d6006c844802b1f4a003400b87130e7604c487f838723c9005e0078e9501fa00ac7d28041001a01f2007c00f220e006c844803f001a4e0c3a591011ea21244554400f80360122002c0170036422400781e900560014813802f026e04d402b813c802f006c844800f03d200fc882802b1f4a00340d2802d1d2a010481380a7021e04dc82580170b5216bc884910722b6078c2a680fd2bc1005e4d58016805b006c844800f03d200145de816e801f440c00d9089000a3fe4016800f0a6244249c281a50e96006c84493830056010c79c400f801e00fc8829103086a130c0258a150e79012e01f910522063fe4007804b086a130c23b802b1f4a047400680050e6e2edc884904b21fe025c43b8ea0809700fc8828435098628543df402d9ff2440c01f910500563e940068e95008200b4025804f2bb9012e41e8e94805b3a540078ff92206006c8448531221207b42d4802d1db6456a016c02b1f4a010401f9105220610d4261800d015e441c07e813b00fd003e0158fa51ff2047401f91052206130c00d9089001a00b4883800f220212bc79c804b13b203dc1199108809f1f0c3e391f50e3a217caa7404b8036497c844400f9ff2) (q (ReplayFast.packedGroup 6 0x39c42e8817d10e100fe047808d012225c450b80a3119e44e41eb86b70f46254c3be807f05aa283a01cc091011e0f148284009807e00e40048f1f011a024c0488f471eba1d8450f403f80720024046809301d63c7c9ca8f5c801300fc004803900ce03ac07484d707ea0202033c03f001200e403386c50d860fc484380818156068c04040ab8072023c0468f1a80cf00fc004803923a612a4133803700ce068caaa8081811a3d7c7ad8f0b0a62275c4f6857313a5019e01c808f011a3c6c1cb8f18807f1634004c9d500720f9c045851700ce06540cb80810aae129c2528009045a52f401f40098a2e02042ab81190c8e0f9c033819701ae002429481d50cce07bc4d640098a2e155c253864713aa0f9c0a980e3027a0b0c17b80090d8628e201fc64707ce08b407681d702a600fc09e95608103191c1f38067032e065428b8fcd0a6a0204270822d1f7e075c0a9831080cf074c4ed81ed0d6100e64ea81eb0072019c0558223011e0244108905920e20b7c16d83132b02197a108c4f509e62612055ce5d0a0e559a054c56712cd019e01c80ab141e285c749808b011e024405183d70f4a20d47d38953094e170c0548067153615b44d39223124102a6323808f01220b0c74790532b02276a01cc1190db21bac01c81eb032a065c05480ab027a18e431f82c31a9217220f5c9b7042107863d2879a807300e429a80ab04be26dc08c803905be14d436c80ab1376285c124808f0122541c2aa85c922a2028c8f8864f0d5a44e201cce4301560784569808b038200e46c041e1811604647218ad30a6a1bac36c81c1015609346b381eb0b9207842e1837283d702a40f58fbf032a129432091d4849b06f405583e705860b6c31b803b237a04e435586c50d861b44af542498ac627ca120c61312a508fe45f823d8d76549211cc2d529aa20fa059c0b30a7e08e211dc56b1cad08e611c8215842a22d211cc2392a0602ca11cc8d7016602340488867144600a423a8903255624ba11bc563139908c6733821a816708c405989b6846302cc108c9f30ac626ea059c213005202cc108893d0c2e53144a942118462084406389211fea399c3d089d70cfa21aa108c23104220d342b389d110c226ccae3891684231bbc10842318116004a059c08b016628fc50789550462142c4944231811e02441a783db0f4a20d497689e2845f254c0468091045e3cdc79e86350bce3d02059c6ef0c86470c19583c3079a040c46280b312a602fc34f8855046e08ac2528230846f105c1a083368463254c321808f011a02441178f131e6e39e431a8db50d0d08be04685e90bd63d9c31a8e6e8457024c04692af1e7d02ce3988da7113202ca113c569044b159c44f42238ace271a109c2131425086e0148902842b15ac4e642138ace2732108c8ef2386081a105c3e70cbe20ac2e44149841611d41f1864306821bcc7f584471bd6052427f86650fca0dac155420b8a820f8c1a086f3284248ac3508feb1bd621949b88528840f15a444541a9835202b20fcc125181106ae6a38e0682b30db40d5403f82a6053401f81ef02b107de8a090951f6641647568e23227507be98782f883d7191c2e582c303c1078e1b2816083c318ec79a863e82b300eca428158839b085c06041cb990e1acc6f341c98056091c04441c782c600320dbd2bf0a5106b6307861307b906a68ff80a2834f00a405641a18a2e28cc569855c8297052c5238a61040e29a20a5c14b17362bda0bccfe91d0205e47cb419fa5d6028a029c6eb00a502260c6853f0111067601483ce831b2a5c0c68a950c3e00320c6ca971c86093c08a8a83005248e4015410f868a03de1db94188113022405140bb878a02160148072801b0034014802b024a00a400680fd1c86093c015818d24722ad2006c0bb001a2a6404283dd0c8641f41f0909a81770e2455a400d805202ec1c48ab5156e02141ee885b10ae00ac07b8a6300fe2ac42db800d021d03de05d8ab7059203dc547410fa8422a1207bc02b010a0f7442d8857069a3bbc975950f258a1e2c3c382b505fa076c07f91b920762ac4132928281770e2455a8ab7010a0f7442b80290056095c1298a6305725084547864f150a0d3435d94e301ee214407f929f2a3d021604280bb156a043c30d80fc821f0edc05d8ab5022a48e454240bb821e1bbc05d8807150902ee55b810f298a2ac400a802b0c1e03f4721824f283202ec3c3410f9532043c014802b033a03f40cf860f1561067e2f18a99005200ac0878ab7033a03f4a1f8a63033e1aec1a5838710ae2a3c0d084e901ee547c4e4838e83431b0c32390c10b86193c1a492b0833f191c35d86e910a20ff4558864f0f56170c31d879f221e2a3a0ced50b14c6064e33f8e42821f2a14014802b10ba043c1f4418d8a7e228205ec5bb0179060636186d316d235a20bac95106ad05b610683ec82d31ad482441658b8e36ba0b0c043188d057677d8b7a82ab18041af41498de211220a2cf8306fd04f62e182e4817f190c05f413b8d82059209bc0d1066504ceae3869b0fe904c6027900e825f1de45c582b5235504b61db91a0824b03f40878108824334341928bac821f044c087411b900e1b64a2d83c50d8a16f4b22950b1c86393c03087f90632063421c87348227201c36c86c5275616f4b228e431c9e018441b410f822a3fb4086909f135e) (ReplayFast.packedGroup 6 0x14e0488933235e1e840878a268073000c80a802380461e7c047809100523952011c79f1cce000c3c480232832045448540238f3e000c1b0824f1c860e2401140098006014c2a48009005200e447e88dd11c2241c00186cb02c2023404880810f461e943be88351f4e254c0b38e43222222ea01cc0530006152403380032452023c0488a270072257a004c053001201e45c787832a1619247218e4f0b7a0f8c57c80b529f6254c117822a80f3000c004854901fa186432195ef12a5019e004805300ce000c2a480792a0628242b389be8103023c0488e8480f3542c033c067117e20643cf8091235e230a033c0790052019a03cc8190ef2024404682d7049e1e7c73380030a92390c4a740678006152440c8779011a024447e91111c85014e08a8002804739b447e40098046002201cc0531c85008e40c879f005201e2004c0032366045448740038166000c01180668007000c01c8067010215a446740038102019c04580030ad221aa001c0810052000c004820701590026033820301020024047808d028606e43a983451efa15a450794211241022e0408067011a024416a877d0f5e15a459d886a80cf002429f800300cd01e64728e67126d00e601c80790ad6274203cc039000622e2033c227115100fe0148906807300e42b48003044a00e600180b30072000c01f8079112500fe323803f011e02441eb87a5106a3e9c4a985c30012000c11d88a30d7244e432783790c7100fe3238009007e022c0498067005203ca033c00904fe019c03f824111d5024ead188fe81170024045853f141d022e0048003011622a402a88ad00fe090444e408b9e2a21ac040c53f001101e62b5894080cf000c47f820711fa01540564053849e0f6201fc6eb0dda283a01cc897004715ac4b34009842a000e00487772586000c047809107ae256a004c0030046235c00480b312f6023404882d5147601545118e590435008e001895b000627a400180090462008c4ff8a43011e0244059897b0d7254942b6879f0f561e9441a81a504fa145c20e887f14760ffc1fe90ed1f4e07f418e892f12a636841054023800608da004c213000702cc29f8067007e0024011803907e2023c049808d0122000c46d893325c641bc7ae87a3038a1df416a8e37147d000e004802300720fc40478093011a02441eb87a30f4a41bc7ae877d106a07040de8fc7215e000c91186e500f21adc16a895300fe24a2001c08f01220f5c3d2883500062484976891a8007023c04883d70f421e540d286bb069e02dc001859d093500e6047893712fe25c448792e30f4a20d4976896a8047023c011856d0116019c01c89371dee243a01cc02900ce022c011856d011e024401c88e1047a237201cc009004615b4045806700f200e404080a31216014c34b4081811e0244a9283d90d6e1aec127825712a618bca0b892480f3023c048823f1185019e004808f0052020403388c3117601e4ae84081815225c2033c00900ce50840404067801202ac3d5942100ce2554192949f109902ae047808d01221de43cf82d507ae50844aa408b801200e40118535142e25fc46d895f0116023c046809107ae1e8c3be82d5284228fa045c95f11b625fc047808d01220fc449992e31e361e8c317877d05aa28fc3758875016240f201cc0230a6a023c048803907e2414a029c20d1099008e011809100a6022c1e2912c811702441f8913280f3233c463820d1081008e011803f8146159c4a040238046254c0298009007e40ec040403f811e02441eb879f0f5600fa033c08f01220f5c3cf87ab07fe0ff41068078807f16742b383ff12cd008e2f18053004600240468091210e022c01f80ab13da15bc5018555018a019c73740c58ade280c4bf8091037a03140c2859d212d031604890910163083444240ab811e02442bb86b722722512045c5e3210e014c04580910bce44ba045c0530046178c843808b038200243b081f1031215d4294408b811a024473785f11e6e4be47a140678a62408c78240538012014c31b86351d3e019c361860480cf3a7c843822e80a718bc0048023038a014c36f862f0c6e18d4a0880e51d3e019a03cc84110a60c9443c40678daa1d2c158402380ce18d40338009011e0234048862f0c6e008c791908300a641fca0880e520c619cc51f89552a4a1ae44f140538c6e397405886eb10aa4012011c0670c5e002474f808f011a014c03c955b0612045c011834700fe254c0588f130bd23c9203cc07905c6397203cc011018a030c047808d1e263c9478b87250bd21f32029c0670c6e18bc004808f011a01e4790908100a6504405580e50ce24182029c00901021bac029407980ce18bc00480cd01160204029c05300f1022e0458687015503363758081011602ae51f857713c5022e2cf84f31192259c046809104710206047808d01220332033c08f0122392c82d80670116416404080aa819b25c405188cf141e0f5c79782d481572e2c004859b00f1022e72e84cf0c860cec226863a80f3023c046809112e2028c4678a0907ae1e8c3be82d51cb2283c2ad80788103023c04886d520a1019e047809120b6392c00484db00ce1bac72e90590c9e392c045808f012200fc2cf9037020e033482940678c9e392c004808f012218b443a9037007e167c82c8e5d01624a44a7d962526ce526c82190551efe))))) (q (q (q (ReplayFast.packedGroup 6 0x22549c983e71aa90416082810d0052302c1c3801128420602082c10d18e62ebc08680291816343c008810501fa00f41ee800d064a0dd483c8cc6820b50743c38791001a0414663410d821a048401481c917b504360ea8121002204a401e83dd1f4e20c43ca810c82530d3c09081290d6e004407e81ad06ea00a45bf800d0572058c32783912a3a4a0a090c129002206640ea8121007a03f400683750b6e0d2c35b89c121d6058c3c9870f241e1e243cf8363106a160ca0c8f7d0eca144c9418253060a0a02090c121033107560948011115641747d680110dda04620ccc01103aa0f741fb812903aa0f740cc80110d6e508419582b9001a316c32794e325063c540fe882f16220f9c2fc41998e1a00420c0c1ad024904a60c0819907ba04a40eac60f02490606014819907ba194409486b717b606045f888ed0025072600888691ec106660948011005250845ed8199069a31320ccc011284200a4164803d01fa06645ed83650f0e46e429f837525da31aa094c1c9025203f40d68029070e1adc008814917e250741a5878723721e441ba95010a7e0e4c68285e91d61072609480fd005200340e49247105e20c43c48795283a04145f341c98052004409480fd0c1e0f7437586b70202193c2f48689063a0ff43d587ad0f121e54a0e95ad17cd060619288508253004401e812187ba048438788351f4d0486086800d06ea0d2c9c0410d80522f9c1ba89c10019040608480291ec2040432280fc8203191c0868baf0202343c0908c730c8650fc1ee41218db20482086c101021a33fc094864307b904a608686471746095c33d810d0db200444038c668243201c008410d8c8e004408683dd2842159c006837502122e9c63582571fe1043608685670db2004440386470022202419282571dde4684626410d8ace0404008853f1a09042629f801082030044a6281090c8a03f4080860f07b904266a785670a7e35c2080c149002103b629f8d76819f00a47b04065a3de28a42e18a3080230194080801080cb004408a810d005200441ee8065019e03b435a80f584b61b32076c02900ca033c1ee8e43049e09a45bf8baf09d219c48d040cf8b9a0422032c0290b9a042403288190f12033c721824f28323d82067c5cd0212390c127941917e22ff443387d280cb004401485cd23660422008c0651aa63f9c0e480fd019e34340c083dd00222eb409082570251004684f8b451aa6159c6ba80cf1a1a26bc66285170b5604641be8011056a0b04a87824701ea03b20e4c5cd1aa60d842b18d6b001a0dd46628d8b21da07e2067d0471ec6219c06741819fda01940c08bad039203f412b8cc525d61e1c8dc83511b164b140c186790d1d0726aca90468303192c82383e71aa6159c8278d7481eb093c09f866681e30ef47bb826b2b59030607f810680731b2c01c40618a925142021c3e10182109c4218994807300e4021403d8dc200f2028c62b205500f637580f11f6e0a8436b86a1007a50841a083f100e2155a022ced7205205ec85e403d8dd603c4324950b068201447db82a10dae1a7ca02803d0546092c022805522ea0604466403d807a3cea022c04501e20d04a1083f0808b542c324945b01e20184153833128420144149834306821b2c02a85cd0cda526c9468071141a117407a8045007a1a1431583d103a903d646681c880c303c437586d70d3e567c151864900c20d0ca8586cb0b9a19b494680f483ab123c76340f59d6623647a740f181e21bac07a40f1aa1603c20e4cf5f0c523b1a0e2c3f100e255220cfc19f015904260848bda81cb491c91184cd06961ec43c7870f07fa0ffca0c920b01fe077c07241c18a7e07020dec1c10a7e110c0de83891bad06f62218029037a30720e0cd931b9d05261e68148837b1b2408a8c8483730a7c05e41a39eee5062001c00324e5063600194528197000c065418580064a8a09ec0032995047600183be820f000c93c40f3800638d2075c00329550396001940681c7000c74c40cd80064c6a062c003226d030e0018732816f000c39640b580061c02059c003249902c673e8022802f005c69f40aba90e304a054d62d0885006600c8606814307843b2409394321b64a0b4091973252d45e2408f8052303a046d4191819022e18e82d2810335b40408e030052131c36688190f1230b40458df91c86093c9758ce08117020430f8e02810f140480b40818a7e34546f84079859a0b4486940538006077408e9085226e1cf494c87210eb2028418f820e807f1bbc85c8053007d019e34d869880a7014c19a963f2bda0bba029c74b007f0f0c4e786ef07be0cd449c9145050a0ac201cc4a303c5008e562802315ce191401c402395e22b14014802b0072191c5378023154a11d45468ad501123cc43c3941c8073008c552856b0ace29745d48ade80472b54578818d000600a4015887b069a008c5378ab3034a00e45779595010e3bbc96292eb2a1e1e2c18f83230f0e0ad40ed91b92076110c56286b72506159c1c086e4807329bc014802b064a3bbc1278e43010d008e559802911022b142b38adf0a2e16ac015837d00220ad416081c9111e229407640118232191c1f3851705e2060c2d385588013149c72740038006045401c895f007e02440048933235e1e841a280032c2a008c35a87932b5a02dc00880c300a6184430d941d2401) (q (ReplayFast.packedGroup 6 0x32e0068011010202342c6808f0aee184c06594c5191d032e04a83e1011e0294008804f28d10246008853f012102f66b4800c8123023c63a8cc91b322aec6c689ef0101023e00883c300ae00441e286c5245634ac04780a91a51023e02b896f0022023c0578d26811f015c008808f10d23492047c0110b9a00a4079809480af00a402b80110a7e303a02bc057011e032c0528091041a0204008834b0d7602d440195c7049e09dc05e8dc280af023c02b94d90121023e0528091041a023c12b80b528fa17341b0809500220fec04880f38b32201c1e2840300e5032e04780a50196024410682572b1a03cc05a8cdd0022508462740f38212032e0528091041a020400880cb06960ffcae387a9237206f47d380cc8197015c0088105191e02a630b800c812300440488057015214fc64540a9811e0244008808d1bd200f40c98dec812302340478257012237b41928eef0145024604780a50102095c1b08011012a0694051819f069a1e1c8dc8791258650840868c8a811f02341fd809501220f9ca42808f002202ec05440b586961e2a054c0a928e602a4052820d010215dc34b94d8815302340478081014a37a46e089f10152322c1a581632702551c90787930f2e1c3c3ca800d04a609642c085830f121f2c41a87ad2426491c1ff83fd0282032c772817d01e602d423084988153004404683fb012a02441f39485011e02ea048c08d01020fec5e2809107da2efa047c08d014a173404080a90696023cae394728153015c63b40a5957600442b3853f15a1023e5e2950b1bd1015e04680571b46003400880270c2e02bc6ce405780ae37d408d8010811b14fc0084057a842004604080a50022023c02b82c9081e023407e8df2811b0044047810100ae0b24052840f191a336c1a7903b056a4f0c1e94057811e015c66d950b021d015e087808f011a015ca8580a8811b023c046950b1a4d043e04780a5081e2f1a069c24f0755015e080808f00ae542c6464057811a0404069810f00220d3404780a50cda542c4fb8056821f023c5e4950b1be5034e1a6808f0022040405285e320760ad41e9950f0f4a1e7c12788350f56390c91f8cf507fa0ffc5e38c8d099a077c0c680d28203045400840f58c260032054c029184d02960088115011a02946958c91015237d4008808104da3372052c0110152023408a861b1a4e323435a80a501ea2f1a052c011022a02a430d8c8d0052309c046808106960b240528cda8153023400880a9020234aa054c011021e02a408a8c90821f02040088029021e1b24614410f80221ad4a858029021e04b45c1947b10a2390c3d5864f049e04ba087d50b00520c945c1810f106219c4923408d811a023c0908de9012a0884046808f19b600a4613801101021abc1f085f91f6104860469465011f0e24008408d812a0234433808e811b004428f80810d5e390c12792e5011902a6080801080fb113c0064011804601f46498cdf010202540548dc907ce00a4615834d1bde00443c987950bf21eb40fe822107fe34b203ec081001a01f4090844280fb01f43098df68243337c05481212372372435c86c7051e191c45e81fa824300340148c2b00fa37dc3c3861325d6110c12796490c3a37fa086c6bb2446004497186e3055a0e42054c00d00fa37dc30e86131bfe2abc221407daa1604846ff8d9f021a2f2c0908dff012a37bc4338d2d064a020438583250c8a19dc0548e4f26fe01f2090c0551bdd02a6327865101510436278800c812b0254529856b1576025604a800c820b323401e8c90812b04341b781050816050c26380950c150416090810d16c6041430f862116ba2d842a38e42824304345b1861916bd043629f81048213187400641059692117a080c621001903366e1803d1b8d030e1c385491a2e030c1c385491245030e38480fd236646ec2e98f69102e19c418081df099a03fc3c8865d0f4e1fb406180cd00da0e3207ec619001903b63c3878923721eac59286e2814b185435780a51a72034c3ff82f50ec9034ea4b843f0dfe1e4a052c615014a1ffca4b843f0f2a19c491b40a58eca58543d28671106a33d202bc0a500ae0ff42f480d2814b1abc365831d014a0bf4076843f10060e3c26680f981fe077c05940ed84ee17a41e3824f266d029636587652a1e1e8412787950149034e3d68795292d033e30b86210885031e07c818480231ae4407400d8212033c0768011018e003468489a30a15004600680d3018e00441e189650175034e08680c6801b03b4069800d0022031c086893f0175003606383870022003412783c5024a1734082828f1e5a007c05d400da5d61e243d580fd2442003207ec0c701da35c4080812101fa40cc2dd845908ae352c1c1883a8243265c06380110b9a02ea086c5cd00520e1c00880af024a23b2063c011020a53147ba889500223f8c0868121167a00a406392db001904867f18011021a00a4063834b024206944c9810502020dd409d878902525064a0680fc82771e4c3d5882f24164e0409d83fd2446491c18380ff0b02000a094cfe30022043401480c7024207f43c4879f283a2e9c1f38579014504860868fe300220ffc3d687950052031caa581c706e904367f1800d041a1a5c2bb8374820b03b406940e38a5a038a076c10d020a0044377810123862d1c2b480ec820b043408281010022) (ReplayFast.packedGroup 6 0x8dc79887871efa008a046c029019a03cc064820f0a2e08fc6d08175047608e406586b9270e08dc046813f1466056c0f7c00d0c3a010a079c0cb041e08e401190ed01e504ee3d5813b07fd05d61078517047e07bc0fc817500520334045c0550086095c37883690ef640ec0458464840700d431e8171016101e610180791e8a0b2c7a5407980f20b3a11fc1ef047a015411d80cf819e003211ec21501ea010a11dc17b0ad6063a11cc0f10ad6049211bc11b0ad603ca11ac27f0c4e07e42b581990322018408d4231850e0032117cdb3169908ae7eb8528844f0d341a5810c8407434c79982cd21b107e6101841c832f066412b81a0830313bc006412d8a8607e2069c1970021001e2b18011000e159c0964007834a0d2c0038567014643940fe85f90275028609281990302064408d8193035615dca5f83b301a60282112c1910ace07020e4c1930ace0722030cf150045001e00380608087001c0214009800e0022111c0071f1902c600380b08047001c01141cb800e072a10dc0070be902660038098842b001c221414f800e053a109c0070d19084600394e4841f001c1b7420b800e0e120aec00702b9081e0038f928407001c13e41fb800e10aa0fcc0071bdd07be003945483d7001c48241e5800e234a0f1c007146d0786003897c83bb001c52241d7800e378a0eac00719a907260038dd2838f001c61041c5800e32da0e0c0071a6906b60038d448357001c63f41a1800e2eea0ccc0071829064e0038d968323001c68d418f800e36ea0c0c0071b5105ee0038b7a82eb001c5804169800e2fea0afc00717dd055e0038be4828f001c6314145800e2e82097c00717b104b60038c9a8253001c7134125800e36fa090c00719f9047e0038de6823b001c655411b800e333a08ac0071729043e0038cfa821b001c62c4105800e312a080c007195103f60038b3281e7001c59140f1800e2df2072c007178503360038b0c8197001c5ac40c9800e2c5a061c559002102dea838010814b145c008409f9466004204ac5570021023e27a800c8103060c038c9db00210186035892b148228444f289df12b1010e0c894571c3e376c67886b9008634f40148c3d069a0184372882f106a1e7c3d883d507fe07f40384061805230f41a68043034a150c2c180810f121e7c1b3836507a60f5408f804d046a063c3a6875f04ba0b2403040818ada010c69e8029187a1eac1ff81fd21a2258409f8a3313b628345698080808700a40ab83fb0086540c0ab40439a7a023c61e8ca10696088437a80231df202541b3813f0a2e28ccac18cb9058a010a04acca106961e1c3c893811bb5024601a90a0811f11d469e4061a9b62f4c69e8e091b62158c00885171bb61ae40148c3d011a04fc51995f927fa01840c195d1258a021c0fe82cb0102549402f856d0289018628b90c300c102364b091ff03061e1c3888558810333c40c1839b03ae34f41f283e7187a2f4c0408e1b064a021e91295be8103075c1cd83e521aa387c61e8d3d19e2060cadf87a50f3e20d43d583fd063a119422192830c9e2dc2038ccf10f1247fc09f818300c306840e7405da2de45ac2a6906480af095c0ba404f809e344429f85671a3d013e6918007822a001a01cc6c11211005e81090b302f63b1a004cc2102862d62003c007001200a4127800d1dd6188497280388013390c00b4007802e542c00b8007038a390a003c0170c9241d43c184d506821bcc02a952d009e005c02a95950f0652dc014800716a6192483a864f067a3e8c2b080710ada051c00840079f6e093c3c1805d07f6015405685f300ae2b846d58bcf0286027c004800680af1e14051404fa42a36d200bc389009e015c6308cb11a4234fc8db85d3102e3cc400b40578052021c0308c3f0d6a015c91c8fd11032205c411804d0f3e1e443d880f119e50186043804f00520204046834b00ae3da47e88f2b102e208c0bb91b90f220182046c0c910423da2040c087009e030c0d280290102023c0468beb005609ec60d408d8b3246cc5a0894d0119023e5c38b9314d60d2c13d94770ae2174a046c34b1032205c411878923721e443d880e5248e488c0b483fd07fe196432d92ef03ca0c8c0014087805202046518b8d17be2d046294081809e02040618d028103003402b8817237202046518c8325da325420f8621193d020600686190052020402b82f3102e208c5f591b901c90206006862119e610240af8e1c80c33f4491c804d06961ad45c087b11ed246ec2e9933901ca0ff490584cd0602077c2f7827901fe02dc08e943c809f152402780111e06013c2a4922900c2004440b87df0ac636447168abe80c315246a6404f8a92013c02b8817289e15246668f311a31015e9148934809f013c02b85490dea145c00a806107c232e42d58221008648541bb8183010204fc29581d681034f8c4b0878f168633ca030c51704e211e429d4057aa0601842cb800d2a06152431081aa809f00540278549001a188461d404f802a1524027864317525122027c0ad2b962892008c011011a015c6894011812a0f8404780a5002202340278091001a02046458dc102c6021c27881491bd9021e0468011079a05240434081810202342c68091001a004427780cb019a15dc1e681490a0245fa066c011001a0334a6286170381032e00880cb298a05240e0860f1b8d))) (q (ReplayFast.packedGroup 6 0x580426780df011a142c2c986dd09cd015e29f8341001e0cfc37a829b0836210c02b80e9016214142da40b183e603240094057865e1bd44ca808d0c0e1374898400f801e14fc197833f066a0d04014886708ea1914727817f082a1064a9a82032ab5003e29f8335068200a402182150012088c00789e100ae01f40c7406780ce3eeca788fbd046a090472393711f81019e10d820f1f82585c7de404980ce483a00cc9f90a15002609f86f50012189c03c958304420f840e88019248253ec294957b0d0607c40e64019801204fc03c822100320f840e895830c4e154429483c1026e0622004c13f0a7e002400980198a7e560c11083e10e96074481180b08013027437a80490b6a0f0459686f5009216d429f813f004600a400c85290d421a9435480a506a603ec0fd800901e20a9414f85dd0c12278402140fb8a521aa437a85b50d420d4c352853f2b06540c948810b0a0a135430185dd047900ee2b181248033012429f86f5003216d2004c0090afa00ea078c04501e239ac0bb8e8881e304fc11f817d02f1012602483c11ed9017e02f90bb046a3a1a02fc241046e3a0a024c6f5027e14fc01185a5009214a435086a90516017c0ac80f102f208e41238e8281e305f40bb8e63048e399202fc13f009214a4352853f00520a943a5958303f617740f74049827e01e4ac1805f2a061bd48e190df251a1d8c06b83c1009101a611b824100d1027611080798a7e004a01dc105028603c2013d01702ee42aa010d17f0a9a41aa00ec027015e007401385210b761b0c22b8459001a53140b382291e2216fc144803b0d56546409a80210db2505c1f88425053239f40c591628043059c36185bf004e3a7c144803b026a04e42dd9519298a08a450c8425053e0a6c01091f923de51b472d84b9145e3ebc03c8a01013a08dc07d914d030a07dc182919a80f308a40a58eff25f62bfa010c229004201e457e8af515e62bec57b8f6f148d00760b385210b761b0c35581010b761b0c22b8027021e1b6436d94171362007409c81b0821f53143618457136a47e42df86dd2a2e4e9c0aa41018d86115c22c802725a24ed4a538f490076149c2fb8139295e1b7436d89b480f3280411a807880c73b1c11a918e801b003400c402594ae04241cf400d801a14fc03f8500804338bc11a8a6480330034012815d00421164031805f2c02010c42280290212075c0b08023003209dc147810102ca0d2cac1803902f640b43c94019804e00643fd4021804200342dd8457004e043c3638290821f0084006816729f6115c0ae802702b6045c088819b0076043c0b2419b84c6066a0adc025004200340b394fb08ae0574013850509a2135430382890076056c9b88233021e008c0ce82dc84670574a7d87b5021f3e1400940218086042400680272bf24e7c2e29403021e0574a818020821f0034012939f004e57e42e29403005205840218211020250643c387910046043c08089c103ad05960ae8021833a00820aec501004b004c00680250b1e2aba012c027001a0094146828f051221640b2815d006e10e41198341026e090c06492e90ec508ce1f8823300464dc40b8819d11bd08ce1198095025a13f44474165801a21140ae8661087a180a0aed59508b50096aca939f1d520036006823d004a140409dd595002504ce2bb8132801b0574375803d02ca0e1c01284e3089600a49b881f504be099c0068acd15d200ac54f8ad9069615dc1c794bf279a09dc9e4400d801a30fc0568c1b25da06540b188d11061003635f834b001a013c6e68ddd041a200c2f494e0801b06540068d3f1c163dbc679400d82c60d2cae48d2f140e4b6caa5813b11a21e5c3c487ad0f9606a41ff817d0019099e0de8e191c0a30e4ae48ae284bf03d40de825f1a862bb4132ce0f1ede33e212fc25f1a6202b456d92db02c62d9caa389fd0dcd097e2bb825f0412168c93a87ee84bf15dc4fe92ed105e20cc3c487f10b4618c41a595c7283a29b20b2c15d284205949b881f5879a37aa0b2c02502ca07d401e825f18c2328c641816d1511097e07a816483eb00f407a8c9482cb009463d8025284214020aec501004b14fc01240ed951203d4545409181da484a012c027042a08f4054805508b2115c014818f004a1694322945b0076158c05b815c804b02a402a8645031e2ea42b5817a804314fc29385af00464dc473e825f042a0244010802502e21b1c0fa40918a7e009c2d7852726e2008c73e825f042a21140b2815b0a42116c048843d02e2447c1d4957e82b701540ad8b2c84bf16bc29393710a7e008c73e9023108a02a407a804300aa11640eb8029201606540fd8fbc83eb16bc29393710a7e008c73e88450a42059412f802102de05c40fa8e3284bf009c01d81350d5616ec22d4165806a05940b841ed83da3aba12dc0a50129003624c800c849b1184006424988c60032123c48500190906245800c847f1224006423b891a003211cc493001901ee03d800c846f125c0064235891e003210dc4910019083e243800c83571254006419588ce00320bac54307e500462ae801081e7065400840cd894e0042065c58b00210236074808c8193540c1bb408d81be114a030c21b00c208d40b04061aa1607ba009c08d0ad600a40cc8237002601840c8401380520324107938700250326046856b0052066411c820f0356) (q (ReplayFast.packedGroup 6 0x17400a863d061642a43228524810f001c03e807920721a7c35094c5079a0f0c02e80150dde109c36e85290bb218f4292830a80fb001c81c86a1079a531402e853f23f6120403e934d0682141c0db80bc80fb001c02e853f1c0240e435094c5079a0f0c0db893880f3194c0034075a6f2146a02ec007079a0172037c1ab041e3b52030c23704360904765405d800e018437786d70d4214a40a983e10dbe017410b8427085a07c486f81d280bb001c37783e10786164c003806f00c21bbc36b86a10a5214fc95f810f0a5e0172037c00707c21bbc36f83c30a7e01bc34181af296e258a037c663000d017605e91ef037601740784061800e0f34003853f0786273c37789f52a6a37ac28094f100c2008e065802280c33adc00680ca80af307c624813317c50156003801d2065011656d8aed0aee06f200dc01b159e2b8200dc57d003500ee0de8c970aee329a011c23722e5008610781ab1d6d006e2b98aca8013028c0568f1516a9001e004950b000d004e0ca857d00890026014800900260644003813b002600242b580fd0ac602940d6800703c219142de82010036015c067401b8046002402781471286067440e40138026001c72180071982001c01d80a5004256540048055013e006c2eb8061006a034c05b801109b241dc0e79367251e035c06a876116e6015c011819d01390186003803b014a008413740558076029402a8021812e008202ac14d04de001a01dc03b0ac606842b1811b0ac6004c0038061025a064c02a80a080c3001c0e3857d2b2a21241928160800f001c2a04043a3de096a003c029000e01e4030815a800f001c0928563000e01e400981a5014a07e4021812e800f01e400981a5000e064c2b180a503f20394021c08b0479001e03e80790026069401480070d7201bc021857d0fc63bb2021c043010e07e40cb406f80fa01e4009806f0102008c33680070086158c20f808704ae079404c81832b7e1e7c03a40998d7201c40a0856d105e20c441a87890fc21ec48ff95b90a7901f603c8013005201bc021812103aa046c0af86b9083e158c08a80a504ae0da43d6883107fa1b8c18e864f16e2164203cc02900fa01e40b2407d9e0e010a03cc07900de01f404c8193034202860c783250101026602181ef03ae08442b18087a58a04e40c18831028101f6103804280f3010c009802302ca081c02180790212063a03cc06100de0f9c164856303de075c0f1808100ea1e7c2fc95bf030616a403840758d721eac41783ff0dc61b9407f81ff06021604059406f8026010c004806f00ea042420f81ac80eb0024112406f80120644021802902d201f400481c5069a051412b83650f1a1fdc1ab8154800f0024037810500f20d840098087000e028403a400780de084c0438099002604141f3800900f2159c00381c0810f021c33c8075801201bc00980750209026603781c8810f01bc09b821480df004c08283e700de021c00483f104160674098408780de04942b18013020a01bc0438099029e0a3c22e86c701f607742e1860d218a03cc058409980260414037811f03ba008c04c8079034a1174021813f23fe1e1c3c889c1023a07e4094860f042a2884a01408780de00ec052406f80de0264009810507ce01e40608087042a0024334882f106a17e43d881fd07fe065402740c18012072c1f8819d0dca459441785a90bf1021e03780990026041403c88630216193ca54406f820a004c01184c90132002403c81a500de010c04381f9018204240d640878ada16640d28009009e064c2b1807103f2060c0eb95d1010e03fc0ff8321027902660ea8099021a065410a40998026002408283e707e200240ce80990261043622e89c4820b01e422e8043020a095c0ab812103aa065410a810d0d8e0984103410d821a0264aa3415782ae05740b2c043021204a20aec157155e053a0abc0790086041412b92eb0f121eac3c391b902ae4b14a3d81830282075c0adcaaf0479055e0218009009e06540aac2150012042455781ac82831ae4372856d0afa01c2082c00900f2010c0a2811501ca04bc01180c181021ae40378249049a030437286e30ada15f42c1830100e2060c96295d112c2094c12c80ff0209020642480870ada15f404040c1905e20d43c4879f0f624bac8ff87652b7e0ffc129804d02820bf40ed80c080f300a40e381990ac6065410a80790332010c03e80230012071c1f88157033a45740b195f902e2403a004c0090a81043e05281bb043a01c4008810f085d052e297917e827302941b44137832a0722087c0e72459042e32383e70f3e17e43b2821f04320ad4320962e820b050408341018ac2027a07dc21f12b903c629181bb0032025202ec05d04720d62066c359047645d4833854d22e1032e11a82411d75032612382391d6d02c606580c2813b428c75988df02fa49ac7dc408da2da3aec11f917280f319e40b081eb00c207bc02bc0a51b421b1c2e1864504023ff40668baa8043026c0084019804245e2007d4b30185002603c800907c2164400789a1078215943b140098a7e00a4007856d00ae0f0400980090ec648540648183003204140ab8ef702bd006600c89610f0e048493a810c80af003c29f89a1002500661138366801f14fc0078057065e0cfc00980c9072a07cc00c83f8801f027402b800f067e0d0437a85b50a0a) (ReplayFast.packedGroup 6 0x2dc70c816d15c500160028103007a00540148f9b02e605c404580e7067224e2002c01502e2009c09a94b302421aac2e1801502e200d40b980e7004e04849d280e9026a07649b5937900460a4c33594b90009009e00a8171006e00d40b981d901d2039c9b593a526f2008c059811d052619ac9be8005800a459c7598fb922be428c2658307008205f406340239f36005200cc0190901008611b8ec6803303640748064802b005400c81450db200f403c80548033005400c8269007a01e40188043004e008c4cf8020804f005400c8269007a01dc24080270561008e06580110192008c0a640438062005400c8269007a035c06c8939090203c405e4031803203849e88111242a0044120915e80330054049803128b617841858019112100c600a80930db202cc34f85dd29e201e401e85010022062c29380fd00ce090404a402181e224e200cc29301ae54d200ac029002a00ac047807900322b3454480d515b215dc021401980520054015808f006201e407680f5017601140214015806201e4010812d0032120400a8067257e02f2033c01110524e0c10d915c802b01e400a402180620084070809d10ca4dc404a8067041e4292033c0310042038404e8865012a4dc4033820f2021019e010809d10ca00c40bb8066812b404c04a90a6813b00c401080e10022090410d901322d2429c293809582ee3ef2010ce7d0a4e2474010821b0021008673e8527123a00c4b0b8020811f0254047803100f201f4067820d01e6027407a8ca2810f01f42808087002103ce04a80f51bb9033e04a80f515d102760ca816320263f940968480812b02540188aec812b023c0188079194e09940de408f809e033c04e803100f2058c04c80910ac202940ca80952025010e1a594bf279a10a41c74031806201e40818501008600440c0808f029631f41a5814f2b8e3652078c11701e102ae0998130808700a428080ab002100c603c807d005202b40a9804302aa042401880f282ab01e40aa404380f2054c021815582123252021c0790206053c03c807d005202b4021852f1b1e058c03f901880871aec1a5813f013e010c0aa816302ee013c05a824f18ba200a0aad013001a0904008415380f2040c64c8add1ba2058c07e900e829f14040c58010829b45a4a9a8eb68033485400c4095a3de43cc04a414b810e01f203fc56f0afa01f2037c06f1d9e08d48ce400780fe001a01ec03d000d024e0498006802b00541394149802a48d2016c02d000d029e00a80a68207040c00341138226001a02dc01500b5051e14a8006828b286400340af815e001a0a1d22b000d04ee00a930082730ae400341378dc2001a099c01514a104c600a8bb4825f005490d412d802a545a095ce37000d04a63768006824b1b4c00341218d9e001a08fc6c5000d0476361800682371bac0034115802a2c3a087c0151669013e00a804e821b00544ba410b802a25ca082c01512f103f600a83f081f7005469d40f3802a34ba078c015068d03be00a822c81cb005411440d5802a2a7a069c0151539033e00a8aa6818300545fc40bb802a2a8205bc0151a7102ce36b8006816300545ce40a9802a2e7a050c01518bd027600a8c64813300546a14091802a34da046c6d5000d014e00a8b18808f005465a40318d760242013c0150659009600382a50371007600a8632803300541c5400f800e0f1487c8f6d001d004600380190a7e0234003801d004e45cc29f80191f82004406580310e960164a9a93831dc63d5c0778fcd2156452402381b322fe01c42648045204606540299016803b001c00a853f00321b0c08180990dae00c400e804322e6032c3a59383057e00948554099800e14fc00c808d813e00c6008801b029500660038011003214fc29391ef22da06ac75d874b1fae3d447e68ac7157a2ae42bb917e804f001c8f7853f002243cc018917e803345cc107852722d900460138099082200448f7852701190046003853f002a00648558099004e104411495170a4603c40dd81ed0021026600a8007003242ac0f480271d7605bc01b853f2a2e47e40114019804e3aec0be89871f8204ac05e931123de408c00c8070804f001c29f8099013a009c7e0852722da3f5c06c80d50b2a083c8b991f923de00dc12d81750031027600380152046027404c90ab0a7e28d43a58f9b0176073ca1080af073e02a4104409d8e2e03547eb4099800e14fc00a8f8b2435021e0478dbc8087396c021407d800e01f401e8e0b01ea01fc707407d9c2201f40848e0a80fb393c70880a9003a383a03cc53f000d01761e28006807f50840034015800e0f3400a401d800e00f400e401580f2017400a8f11007e001a00ac00700f200549b8853f0a02001ca108086802b001c1e18007298a01e4293805d002a14fc03e814900ce2d3ca258143015208ba045c035088a0c2a03ec00700ba01e429f807d23f64e0c83b80870316293c00380792706017429f8e01298a24e4b1580710112006c0c3907e810f001ca6281f480fb001c02e8079298a53c4293853f00fa52c41a08cac80fb062c527807d010e06548644087a1162b6a03ecfcf1eca06cc85d4079800e017400a83c3079a531481c86a10d3e01e403e80870df6108c2ec8529242a149431e8244810f001c81c86a1067e08ac00390390d4214a40038087080a0f0c03c83cd298a)))) (q (q (ReplayFast.packedGroup 5 0x1eb41ff81fd0b6a003cb0b803f0d29002e1c380038bc6193c08d86430d0e1a2412580310c5642fc03c94b6800303d42f480410006193c000865101f6035408d86430d1200c4019802f0d0e043400586590cb6178c2f385e5008609541288137009e0d2c35b85e3007200643c98e9b2232203403d85830a22144c08340439d1643348e781ab219501060018651007a193c5c582b501ee1e1c96191af008d000e02080f706961e1c1a2879124161adc32d8659000201b42f782790086552c3d6883107fe0ff4911832303be0d2c2ce800324261e1c382852d0a8a04f2001c177036a000a021c34b0f261c3c3ca8789101a20d43d694192426048c91183ff07fa09540ef832301d6041c3f585110a2a16742c2404180020d2c328864f0086482c3ca80410f5a33bc1fe811b07d5010e1a586590cb61adc2f780550f421e7c1a287950f56552c1ff92ef0085015635b865b0cb2000403685ef00aa017404491af00c20b2c9e6405d8d6e196c32c800100da17bc02a8277070e03f41648651004a488c02e80618ada0d2c9718f7703061eac40694f90a1a030a02ec5e319de02fc315405586960d9405a9547297e46843c381df06464b0c38281270a5a0314106813d0a964b8c669404386961e843d2879f068a1d1c41a87ab2426048c91183ff01c60ff2020c7930f2a1e243cf87ad03450006328864f0002010407d81390161010601e950b0151002e082803d021500061a586510cb61adc020806b0002002c05c8b812a8e1e5412e87ad0ebe0ca41fe40418ca20d2c32c865b0d6e01042f4920a80831c3c3ca88350f5a1b941ff80f907f900961a5882f106220d43c487950f620d9cadc954a800b0094002400f801e001201fc35d000900de14f8004806b04940024033854e0012018c29b000900be1508004805b0234002401180f20042013c0270436083c8c64027a30e09048c140238046086c0d58ec48047461c11b8ebe803f090411a8ee08023001400380a70b8604b40a4805d0052007c08e83490c063ffc14f80110a4257e41e4401f805a001200ac0ad258a028a009c05d00090046030806e800b01e40028011051e005404180130276007a009c0050052036c009401f800a047c0b583b0802b00440028029146a004e05780728023001401f85010022004c2e68005023e00a41ad802300e6009c04b801f005e00cc04d8a3527220332009c01302260012009c01310e602140024013800a047c0098143010d004e00a8005023e00a41ad8023004e01cc00f802f0066034406d80dd01be28d44ee9391229603bc0094027800a00a4038809700e5008e00280291d1a01ca00ac1bd1c0a) (q (ReplayFast.packedGroup 4 0x3f401680332a6a00dc06b80d91fd63ffc0288007233209048c74007837a16642bb8045007633e47b78098800703f429380268003000403c8002800300f40038001037a01e407a8dcc800700040278dd51902533401480ad005a3744005800300120094371864f028e04646e6943f1781002e6e88dd51902013c0de8fa7004a2b2a000c00100f2028c07e802900fa02b401a800d001604fc04f852f00fe4624107918f001f13441a4400b92c247fc0c1878723720502000c079001600a400e80010159002e03c81a700f2002c000d50d014603f403e86b9001e020400086b90a1e01fc58991990dca0904349883080030c7403e8361014601c40c180152ba256fc3d087a50f2a20d437186e50c9e133400081df0d160634ad686711931003e05080d321d64e0403888af0f25002e2b6950d00160244050920f02c6034a005c52f014a028c7e6950d0ada0d8407e807d0d720204372882f106a1e243d88151033e06a41ff804d027e03fc3948529241e3db472d9535150e01a480f400380f252045654001802600043288003001603d464f400b8002004c32880030096193c5c58e43056a093ca878c568007004c00140018052003c000865100160302007c001005200ac1c386510bc6193c0058057183e02b40b1819502520124468856d0afa) (ReplayFast.packedGroup 3 0x14c08789ef0229003e01a8029001e08c2005c029001d0026038809f038604ac2804005800600042cc884e800700042cc80030a5e3f3405280052a6a08aa002c0350006000400280fd00be16840054005805224c423e4003806a03f400186a50d52148428c8023006e51bc2dc80268007000c0048029006a000407e8015000a009c02c95f6801300d401480010b3203f48f7825b0692036407481730012149ca9a801902b2006c8cc40198b32006400d80208033005c11b859f1cfd00261158022800700d40148003126211fa001c00101fa000c2948009002b017c005859f003e463a005d18d046a3b12004c0350002))) (q (ReplayFast.packedGroup 2 0x4ac0a5918c8013018c8c79383041e4622002c0010b32000c096951103fa013c6448cd70f3a060c2b0807080070004001800526e221940804005800600340028003006a03f400780150012002c03140098002166400d800901550056001800f000a00042cc80fd041a08140278015001201d42b78016802b) (q (ReplayFast.packedGroup 1 0x54442408005001215dc2b9807104b6079c4c1812f00b5001600180010b32039409695110292004407e8481000a00242b7800700e2096c0ca81bf1306) (ReplayFast.packedGroup 0 0x4c07e80010b32000c008812d0292)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39397 : (runProg 6 (evenMask 217) (s39397,get4 s39397 0) p39397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h84 h93 h100 h102 h106 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s39397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7227,(R u1 Z3 1)⟩,⟨Z769,Z4644,Z769,Z769⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5356 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z5836 u127 127),Z2659,Z2659⟩⟩,⟨⟨(R Z164 u20 20),(R Z4044 u76 76),Z7391,(R Z164 u20 20)⟩,⟨(R Z941 u20 20),(R Z4797 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5474 u107 107),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2914,Z6785,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z343 7),Z4306,(R Z7589 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),Z4935,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5589 u100 100) u107 107),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z3321,Z6901,Z3321,Z3321⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4468 u127 127),(R Z7767 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1338 u122 122),(R Z5197 u102 102),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2418,(R Z5699 u100 100),Z2418,Z2418⟩,⟨Z3546,Z7057,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3863,(R Z7262 u31 31),(R u65 Z21 65)⟩,⟨Z800,Z4686,Z800,Z800⟩,⟨Z1652,(R Z5388 u107 107),Z1652,Z1652⟩,⟨(R u52 Z2683 52),Z5866,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z268,(R Z4080 u102 102),Z7443,Z268⟩,⟨(R u84 Z1007 84),(R Z4833 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1897 u53 53),Z5497,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2956 121),Z6817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4343,Z7631,(R u1 Z395 1)⟩,⟨Z1191,(R Z4974 u93 93),Z1191,Z1191⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5619 u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3373,Z6927,Z3373,Z3373⟩⟩,⟨⟨(R Z650 u93 93),(R Z4494 u100 100),Z7803,(R Z650 u93 93)⟩,⟨Z1375,Z5245,Z1375,Z1375⟩,⟨(R u46 Z2469 46),(R (R Z5731 u102 102) u127 127),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3593,Z7084,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3983 u76 76),Z7301,(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z4729 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z5409,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6732,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4196,Z7476,(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),(R (R Z4854 u76 76) u102 102),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),(R (R Z5527 u93 93) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),(R Z6849 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z443,(R (R Z4379 u93 93) u102 102),Z7679,Z443⟩,⟨(R u84 Z1226 84),(R Z4997 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),Z5645,(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨Z3427,Z6970,Z3427,Z3427⟩⟩,⟨⟨Z683,(R Z4532 u102 102),Z683,Z683⟩,⟨(R u84 Z1425 84),(R Z5278 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2542 121),(R Z5789 u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,(R Z7132 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4007 u76 76) u102 102),Z7348,(R u65 Z69 65)⟩,⟨(R u84 Z892 84),(R Z4771 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1767,Z5437,Z1767,Z1767⟩,⟨(R u117 Z2852 117),(R Z6755 u31 31),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4259 u93 93),(R Z7528 u28 28),(R u71 Z327 71)⟩,⟨Z1112,(R (R Z4888 u76 76) u127 127),Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R (R Z5565 u93 93) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6875,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4420 u93 93) u127 127),(R (R Z7735 u28 28) u31 31),Z500⟩,⟨Z1288,Z5033,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5678 u100 100) u107 107),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3498,Z7010,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z4610 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1542 126),Z5322,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5810 u107 107) u127 127),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3719,Z7182,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7239 u31 31),(R u1 Z7 1)⟩,⟨Z775,Z4651,Z775,Z775⟩,⟨Z1637,(R Z5361 u100 100),Z1637,Z1637⟩,⟨(R Z2663 u116 116),Z5841,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z4056,(R Z7413 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z947 84),(R Z4807 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,(R (R Z5480 u107 107) u127 127),Z1822,Z1822⟩,⟨(R Z2926 u116 116),Z6790,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4312 u127 127),(R Z7594 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1158 71),Z4945,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2081 u100 100),(R Z5593 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3333,(R Z6907 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z611,(R (R Z4477 u100 100) u107 107),(R Z7773 u31 31),Z611⟩,⟨Z1355,(R Z5210 u100 100),Z1355,Z1355⟩,⟨Z2429,(R (R Z5706 u100 100) u127 127),Z2429,Z2429⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3875,Z7275,(R u65 Z25 65)⟩,⟨(R Z807 u76 76),Z4698,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1656,Z5394,Z1656,Z1656⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6713,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨Z287,Z4095,(R Z7447 u28 28),Z287⟩,⟨(R u84 Z1017 84),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1919 u102 102),Z5506,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2963 121),Z6822,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4359,(R Z7645 u28 28),(R u1 Z405 1)⟩,⟨(R Z1205 u20 20),(R Z4982 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5627,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3382,(R Z6936 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z654,(R Z4503 u100 100),Z7836,Z654⟩,⟨Z1381,(R Z5252 u100 100),Z1381,Z1381⟩,⟨(R u108 Z2487 108),(R Z5736 u102 102),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3614,Z7101,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3990 u76 76),Z7314,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4735 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,(R Z5416 u127 127),Z1706,Z1706⟩,⟨(R u126 Z2809 126),(R Z6739 u31 31),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4211 u102 102),(R Z7492 u31 31),(R u7 Z314 7)⟩,⟨Z1076,(R (R Z4868 u76 76) u107 107),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R (R Z5534 u93 93) u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6855 u31 31),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4392 u93 93),(R Z7692 u28 28),(R Z462 u42 42)⟩,⟨Z1235,(R Z5004 u102 102),Z1235,Z1235⟩,⟨(R u46 Z2304 46),(R (R Z5655 u100 100) u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3441,(R Z6983 u31 31),Z3441,Z3441⟩⟩,⟨⟨Z690,(R Z4544 u102 102),Z690,Z690⟩,⟨Z1433,Z5287,Z1433,Z1433⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5794 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3652,(R Z7140 u31 31),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4022 u76 76),(R Z7356 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z4777 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1776,(R (R Z5445 u100 100) u107 107),Z1776,Z1776⟩,⟨(R u117 Z2864 117),Z6759,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4266 u100 100),(R Z7536 u31 31),(R u71 Z331 71)⟩,⟨Z1118,(R (R Z4893 u76 76) u127 127),Z1118,Z1118⟩,⟨Z2035,(R Z5570 u93 93),Z2035,Z2035⟩,⟨(R (R Z3237 u31 31) u61 61),Z6887,(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨Z515,(R Z4428 u102 102),(R Z7741 u28 28),Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5039,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5684 u100 100),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3505,Z7022,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z736 71),(R Z4615 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1547 u93 93),(R Z5333 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u52 Z2620 52),Z5817,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3753,Z7194,Z3753,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3840,(R Z7249 u28 28),(R u1 Z13 1)⟩,⟨Z780,Z4665,Z780,Z780⟩,⟨Z1641,(R Z5367 u102 102),Z1641,Z1641⟩,⟨(R u52 Z2668 52),(R Z5851 u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4064,(R Z7425 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,(R (R (R Z4815 u76 76) u93 93) u102 102),Z958,Z958⟩,⟨(R u52 Z1830 52),Z5485,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2930 u116 116),(R Z6797 u31 31),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4320,(R Z7604 u31 31),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),(R Z4954 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2097 57),(R (R Z5599 u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3341,Z6918,Z3341,Z3341⟩⟩,⟨⟨Z625,(R Z4484 u100 100),(R Z7781 u31 31),Z625⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5228 u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5719 u102 102) u107 107),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3572,Z7071,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3883,Z7282,(R u65 Z29 65)⟩,⟨Z811,Z4704,Z811,Z811⟩,⟨(R u1 Z1663 1),Z5398,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2757 117),Z6717,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z296 u102 102),Z4104,(R Z7456 u31 31),(R Z296 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4844 u76 76) u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u46 Z1933 46),(R Z5515 u93 93),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4364,(R Z7654 u31 31),(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),Z4988,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2207,Z5633,Z2207,Z2207⟩,⟨Z3388,(R Z6950 u31 31),Z3388,Z3388⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4510 u100 100) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1388,(R (R Z5259 u102 102) u107 107),Z1388,Z1388⟩,⟨(R u108 Z2499 108),(R Z5741 u102 102),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3619,Z7112,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3998 u76 76),(R Z7333 u28 28),(R u1 Z45 1)⟩,⟨Z869,(R (R Z4742 u76 76) u107 107),Z869,Z869⟩,⟨(R Z1734 u42 42),(R Z5424 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2830,Z6743,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z318 71),Z4228,(R Z7503 u31 31),(R u71 Z318 71)⟩,⟨Z1088,(R Z4876 u76 76),Z1088,Z1088⟩,⟨(R u71 Z2010 71),(R (R Z5552 u93 93) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3104,Z6860,Z3104,Z3104⟩⟩,⟨⟨Z483,(R Z4400 u93 93),Z7706,Z483⟩,⟨(R u57 Z1250 57),(R Z5010 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2334,(R (R Z5660 u100 100) u102 102),Z2334,Z2334⟩,⟨Z3447,(R Z6993 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4551 u102 102) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1464,Z5298,Z1464,Z1464⟩,⟨(R u52 Z2576 52),(R Z5799 u107 107),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3665,Z7155,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4027 u76 76),(R Z7365 u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z4784 u76 76),Z907,Z907⟩,⟨Z1787,(R Z5452 u100 100),Z1787,Z1787⟩,⟨(R u52 Z2885 52),Z6767,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4272 u102 102),Z7552,(R u7 Z335 7)⟩,⟨Z1124,(R (R Z4903 u76 76) u127 127),Z1124,Z1124⟩,⟨Z2042,(R Z5575 u93 93),Z2042,Z2042⟩,⟨(R u126 Z3304 126),(R Z6891 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4443,(R Z7748 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1320,Z5044,Z1320,Z1320⟩,⟨Z2403,(R Z5688 u100 100),Z2403,Z2403⟩,⟨Z3521,(R Z7043 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z745 71),Z4621,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5340 u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2632,(R Z5822 u127 127),Z2632,Z2632⟩,⟨Z3762,Z7199,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R Z7254 u28 28),(R u1 Z17 1)⟩,⟨Z788,(R Z4672 u127 127),Z788,Z788⟩,⟨Z1646,(R Z5383 u107 107),Z1646,Z1646⟩,⟨(R u52 Z2674 52),(R Z5856 u127 127),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4072,(R Z7435 u31 31),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z999 84),(R (R Z4826 u76 76) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1840 u44 44),Z5491,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u57 Z2946 57),Z6810,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z386,(R Z4334 u107 107),Z7615,Z386⟩,⟨(R u71 Z1174 71),(R Z4966 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5603 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3355,(R Z6922 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z638,(R Z4490 u100 100),(R Z7788 u31 31),Z638⟩,⟨Z1370,Z5239,Z1370,Z1370⟩,⟨Z2454,(R Z5725 u102 102),Z2454,Z2454⟩,⟨Z3578,Z7075,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3939 u107 107),Z7296,(R u65 Z33 65)⟩,⟨(R u1 Z827 1),Z4722,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),Z5403,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6723,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4119 u127 127),Z7468,(R u7 Z303 7)⟩,⟨Z1028,(R (R (R Z4850 u76 76) u102 102) u107 107),Z1028,Z1028⟩,⟨Z1977,(R (R (R Z5521 u93 93) u100 100) u102 102),Z1977,Z1977⟩,⟨(R u57 Z3030 57),(R Z6842 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4372 u93 93),Z7668,(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),(R (R Z4993 u100 100) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2212 u44 44),Z5638,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3415,(R Z6961 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),(R Z4524 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1392,(R Z5265 u102 102),Z1392,Z1392⟩,⟨(R u57 Z2515 57),(R (R Z5746 u102 102) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3635,(R (R Z7128 u28 28) u31 31),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4002 u76 76) u100 100),Z7338,(R u65 Z65 65)⟩,⟨Z884,(R Z4746 u76 76),Z884,Z884⟩,⟨(R u106 Z1758 106),(R Z5429 u93 93),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2842,Z6750,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),Z4248,Z7515,(R u71 Z322 71)⟩,⟨Z1103,(R Z4883 u76 76),Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z5559 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),Z6868,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4413 u93 93),Z7720,(R Z487 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5027 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5673 u100 100) u107 107),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3471,(R Z6998 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z705,(R Z4596 u107 107),Z705,Z705⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5312 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5804 u107 107),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3691,Z7173,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R Z4039 u76 76),Z7383,Z141⟩,⟨Z932,(R Z4792 u76 76),Z932,Z932⟩,⟨Z1803,(R Z5458 u102 102),Z1803,Z1803⟩,⟨Z2907,Z6773,Z2907,Z2907⟩⟩,⟨⟨(R u7 Z339 7),Z4287,Z7572,(R u7 Z339 7)⟩,⟨Z1128,(R Z4926 u102 102),Z1128,Z1128⟩,⟨Z2053,(R (R Z5580 u93 93) u127 127),Z2053,Z2053⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨Z548,Z4457,(R Z7754 u28 28),Z548⟩,⟨Z1328,(R Z5050 u127 127),Z1328,Z1328⟩,⟨Z2411,(R Z5693 u100 100),Z2411,Z2411⟩,⟨Z3528,Z7048,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z751 71),Z4628,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5349,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2655,(R Z5827 u127 127),Z2655,Z2655⟩,⟨Z3789,(R Z7217 u28 28),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R Z7228 u28 28),(R u1 Z4 1)⟩,⟨Z770,(R Z4647 u127 127),Z770,Z770⟩,⟨Z1633,(R Z5357 u100 100),Z1633,Z1633⟩,⟨(R Z2660 u116 116),(R Z5837 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4046 u76 76) u127 127),Z7396,(R Z165 u20 20)⟩,⟨(R Z942 u20 20),(R (R Z4799 u76 76) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1817 u107 107),(R Z5475 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2920,Z6786,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z344 7),Z4307,(R Z7590 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R Z4940 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5590 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z3322,Z6903,Z3322,Z3322⟩⟩,⟨⟨Z599,(R (R Z4470 u100 100) u102 102),(R Z7769 u31 31),Z599⟩,⟨(R Z1339 u122 122),Z5200,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2420,(R Z5700 u100 100),Z2420,Z2420⟩,⟨Z3547,(R Z7058 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3864,Z7265,(R u65 Z22 65)⟩,⟨Z804,Z4687,Z804,Z804⟩,⟨Z1653,(R (R Z5389 u107 107) u127 127),Z1653,Z1653⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z5867 u127 127),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨Z269,(R Z4087 u107 107),(R (R Z7444 u28 28) u31 31),Z269⟩,⟨(R u84 Z1008 84),(R Z4835 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1909 117),(R Z5498 u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2957 121),Z6818,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4344,(R Z7634 u31 31),(R u1 Z396 1)⟩,⟨Z1196,(R Z4977 u93 93),Z1196,Z1196⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5623 u107 107),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3375,Z6929,Z3375,Z3375⟩⟩,⟨⟨(R Z651 u93 93),(R Z4496 u100 100),Z7818,(R Z651 u93 93)⟩,⟨Z1377,(R (R Z5247 u100 100) u102 102),Z1377,Z1377⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5732 u102 102),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3594,Z7089,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u76 76),Z7308,(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R Z4731 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5410,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6733,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4199 u93 93),Z7478,(R u7 Z309 7)⟩,⟨(R u117 Z1056 117),(R (R Z4856 u76 76) u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6850 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z452,(R (R Z4380 u93 93) u102 102),(R (R Z7688 u28 28) u31 31),Z452⟩,⟨(R u84 Z1227 84),(R Z4999 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2295,(R Z5646 u127 127),Z2295,Z2295⟩,⟨Z3428,(R Z6973 u31 31),Z3428,Z3428⟩⟩,⟨⟨Z684,(R Z4535 u102 102),Z684,Z684⟩,⟨Z1427,(R Z5283 u107 107),Z1427,Z1427⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5790 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3647,(R Z7134 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4014 u76 76) u107 107),Z7350,(R u65 Z70 65)⟩,⟨(R u84 Z894 84),(R (R Z4772 u76 76) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1770,Z5441,Z1770,Z1770⟩,⟨(R u117 Z2854 117),Z6756,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4260 u93 93),(R Z7532 u31 31),(R u71 Z328 71)⟩,⟨Z1113,(R Z4889 u76 76),Z1113,Z1113⟩,⟨Z2030,(R Z5566 u93 93),Z2030,Z2030⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6884,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z503,(R Z4422 u100 100),(R (R Z7736 u28 28) u31 31),Z503⟩,⟨Z1296,Z5034,Z1296,Z1296⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R (R Z5679 u100 100) u107 107) u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3500,Z7016,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),(R Z4611 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),Z5324,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2613,(R Z5814 u107 107),Z2613,Z2613⟩,⟨Z3722,Z7189,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3833,Z7242,(R u1 Z10 1)⟩,⟨Z776,Z4653,Z776,Z776⟩,⟨Z1638,(R (R Z5362 u100 100) u127 127),Z1638,Z1638⟩,⟨(R Z2664 u116 116),(R Z5842 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z194,Z4059,Z7416,Z194⟩,⟨(R u84 Z948 84),(R Z4808 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u52 Z1824 52),Z5481,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2927 u116 116),Z6793,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4315 u93 93),(R Z7596 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1161 71),Z4946,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5595 u100 100),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨Z3335,(R Z6908 u31 31),Z3335,Z3335⟩⟩,⟨⟨Z615,(R (R Z4478 u100 100) u107 107),(R Z7776 u31 31),Z615⟩,⟨Z1361,(R Z5211 u102 102),Z1361,Z1361⟩,⟨Z2431,(R (R Z5707 u100 100) u127 127),Z2431,Z2431⟩,⟨Z3566,Z7068,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3880,Z7277,(R u65 Z26 65)⟩,⟨Z808,Z4700,Z808,Z808⟩,⟨Z1657,Z5395,Z1657,Z1657⟩,⟨(R u117 Z2746 117),Z6714,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z290,Z4096,(R Z7448 u28 28),Z290⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4841 u76 76) u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1925,(R Z5508 u127 127),Z1925,Z1925⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6823,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4361,(R Z7646 u28 28),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),Z4984,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2200,Z5629,Z2200,Z2200⟩,⟨Z3384,(R Z6937 u31 31),Z3384,Z3384⟩⟩,⟨⟨(R u46 Z656 46),(R Z4504 u100 100),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1384,(R Z5255 u100 100),Z1384,Z1384⟩,⟨Z2489,(R (R Z5737 u102 102) u127 127),Z2489,Z2489⟩,⟨Z3615,Z7107,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3992 u76 76),(R Z7322 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z4737 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,(R Z5417 u127 127),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6740,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4220 u107 107),Z7493,(R u7 Z315 7)⟩,⟨Z1077,(R (R Z4869 u76 76) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R (R Z5535 u93 93) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨Z472,(R Z4396 u93 93),(R Z7694 u28 28),Z472⟩,⟨(R u57 Z1239 57),(R Z5006 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2308,(R (R Z5656 u100 100) u102 102),Z2308,Z2308⟩,⟨Z3443,Z6985,Z3443,Z3443⟩⟩,⟨⟨Z692,(R Z4546 u102 102),Z692,Z692⟩,⟨(R u84 Z1435 84),Z5290,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5795 u107 107) u127 127),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3656,Z7146,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4023 u76 76),(R Z7357 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z4778 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1777,(R Z5447 u100 100),Z1777,Z1777⟩,⟨(R Z2876 u127 127),Z6761,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4267 u100 100),Z7540,(R u71 Z332 71)⟩,⟨Z1119,(R Z4896 u76 76),Z1119,Z1119⟩,⟨Z2036,(R (R Z5571 u93 93) u127 127),Z2036,Z2036⟩,⟨(R u126 Z3301 126),Z6888,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z519,(R Z4435 u107 107),(R Z7742 u28 28),Z519⟩,⟨Z1315,Z5040,Z1315,Z1315⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5685 u100 100),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3506,Z7024,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z739 71),(R Z4616 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1584,(R Z5334 u93 93),Z1584,Z1584⟩,⟨(R u52 Z2623 52),Z5818,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3754,Z7195,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R Z7250 u28 28),(R u1 Z14 1)⟩,⟨Z782,Z4667,Z782,Z782⟩,⟨Z1642,(R Z5370 u102 102),Z1642,Z1642⟩,⟨(R u52 Z2669 52),(R Z5852 u127 127),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4067 u93 93),Z7428,(R u7 (R u1 Z207 1) 7)⟩,⟨Z969,(R (R Z4819 u76 76) u93 93),Z969,Z969⟩,⟨Z1831,Z5486,Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z6800,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4322 u100 100),Z7606,(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),Z4959,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),(R Z5600 u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3351,Z6919,Z3351,Z3351⟩⟩,⟨⟨Z626,(R Z4485 u100 100),(R Z7782 u31 31),Z626⟩,⟨(R Z1365 u28 28),(R Z5229 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2451 u127 127),(R (R Z5720 u102 102) u107 107),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3574,(R Z7072 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,Z7293,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4707 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),Z5400,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u117 Z2758 117),Z6719,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z297 u102 102),Z4114,(R Z7458 u31 31),(R Z297 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4846 u76 76) u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u46 Z1935 46),(R Z5516 u93 93),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3021 57),(R (R Z6839 u28 28) u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4367 u127 127),(R Z7657 u31 31),(R u65 Z424 65)⟩,⟨Z1217,Z4989,Z1217,Z1217⟩,⟨Z2208,Z5635,Z2208,Z2208⟩,⟨Z3390,Z6952,Z3390,Z3390⟩⟩,⟨⟨Z663,(R (R Z4519 u102 102) u107 107),Z663,Z663⟩,⟨Z1389,(R Z5261 u102 102),Z1389,Z1389⟩,⟨Z2500,(R (R Z5742 u102 102) u127 127),Z2500,Z2500⟩,⟨Z3620,Z7113,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3999 u76 76),(R Z7334 u31 31),(R u65 Z62 65)⟩,⟨Z873,(R Z4743 u76 76),Z873,Z873⟩,⟨Z1735,(R Z5425 u93 93),Z1735,Z1735⟩,⟨Z2831,Z6745,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z319 71),Z4245,Z7505,(R u71 Z319 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4878 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2012 71),(R (R Z5553 u93 93) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3107 108),Z6863,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4403 u93 93),Z7712,(R u106 Z484 106)⟩,⟨(R u57 Z1251 57),(R (R Z5011 u102 102) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2336,(R (R Z5661 u100 100) u102 102),Z2336,Z2336⟩,⟨Z3454,(R Z6994 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R Z702 u110 110),(R Z4591 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5301,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5800 u107 107),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3670,Z7158,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4028 u76 76),(R Z7367 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R (R Z4785 u76 76) u93 93),Z908,Z908⟩,⟨Z1788,(R (R Z5453 u100 100) u127 127),Z1788,Z1788⟩,⟨Z2888,(R Z6769 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z336 7),(R Z4280 u107 107),Z7554,(R u7 Z336 7)⟩,⟨Z1125,Z4922,Z1125,Z1125⟩,⟨Z2044,(R (R Z5576 u93 93) u127 127),Z2044,Z2044⟩,⟨(R u126 Z3305 126),(R Z6892 u31 31),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4445,(R Z7749 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1322,Z5045,Z1322,Z1322⟩,⟨Z2404,(R Z5690 u100 100),Z2404,Z2404⟩,⟨Z3522,(R Z7044 u31 31),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z746 71),Z4623,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5345,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2639,Z5823,Z2639,Z2639⟩,⟨Z3763,Z7203,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R Z7258 u31 31),(R u1 Z18 1)⟩,⟨Z794,Z4674,Z794,Z794⟩,⟨Z1649,(R Z5384 u107 107),Z1649,Z1649⟩,⟨(R u52 Z2677 52),Z5860,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4074 u100 100),Z7437,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1001 84),(R (R Z4829 u76 76) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z387,(R Z4335 u107 107),Z7618,Z387⟩,⟨(R u71 Z1175 71),(R (R Z4967 u93 93) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5606 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3357,(R Z6923 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R Z646 u93 93),(R Z4491 u100 100),(R Z7790 u31 31),(R Z646 u93 93)⟩,⟨Z1372,Z5240,Z1372,Z1372⟩,⟨(R u46 Z2456 46),(R Z5726 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3579,Z7076,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3974 u76 76),(R Z7297 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),Z4723,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5405,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6724,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4191,Z7469,(R u7 Z304 7)⟩,⟨Z1044,(R (R Z4851 u76 76) u102 102),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R (R (R Z5523 u93 93) u100 100) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3031 57),(R Z6843 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4374 u93 93) u100 100),Z7673,(R u65 Z431 65)⟩,⟨Z1222,(R Z4994 u100 100),Z1222,Z1222⟩,⟨(R Z2213 u44 44),Z5640,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,(R Z6962 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z679,(R Z4527 u102 102),Z679,Z679⟩,⟨Z1393,(R Z5266 u102 102),Z1393,Z1393⟩,⟨(R u121 Z2535 121),(R Z5750 u102 102),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3641,(R Z7129 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4003 u76 76) u100 100),Z7340,(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z4748 u76 76),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5431 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2843,Z6751,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z324 71),(R Z4251 u127 127),Z7516,(R u71 Z324 71)⟩,⟨Z1105,(R Z4884 u76 76),Z1105,Z1105⟩,⟨(R u71 Z2019 71),(R Z5560 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),Z6869,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z493,(R Z4415 u93 93),Z7722,Z493⟩,⟨(R u121 Z1276 121),Z5029,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5674 u100 100) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3472,(R Z7002 u31 31),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4598 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5315 u100 100),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5805 u107 107),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3692,Z7175,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z159,(R Z4041 u76 76),Z7385,Z159⟩,⟨Z935,(R Z4793 u76 76),Z935,Z935⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5459 u102 102),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2908,Z6780,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z340 7),Z4288,(R Z7578 u28 28),(R u7 Z340 7)⟩,⟨Z1129,(R Z4928 u107 107),Z1129,Z1129⟩,⟨Z2055,(R Z5584 u93 93),Z2055,Z2055⟩,⟨Z3318,Z6896,Z3318,Z3318⟩⟩,⟨⟨Z551,Z4463,(R Z7756 u28 28),Z551⟩,⟨Z1331,Z5054,Z1331,Z1331⟩,⟨Z2412,(R Z5695 u100 100),Z2412,Z2412⟩,⟨Z3530,Z7053,Z3530,Z3530⟩⟩,⟨⟨Z754,Z4632,Z754,Z754⟩,⟨Z1606,Z5350,Z1606,Z1606⟩,⟨Z2656,Z5830,Z2656,Z2656⟩,⟨Z3799,(R Z7218 u31 31),Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,Z7232,(R u1 Z5 1)⟩,⟨Z771,(R Z4648 u127 127),Z771,Z771⟩,⟨Z1634,(R Z5358 u100 100),Z1634,Z1634⟩,⟨(R Z2661 u116 116),Z5838,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4047 u76 76) u127 127),Z7404,(R Z166 u20 20)⟩,⟨(R u84 Z944 84),(R (R Z4801 u76 76) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1819,(R Z5476 u107 107),Z1819,Z1819⟩,⟨Z2924,Z6787,Z2924,Z2924⟩⟩,⟨⟨(R u71 Z361 71),Z4308,(R Z7591 u28 28),(R u71 Z361 71)⟩,⟨(R u7 Z1145 7),(R Z4941 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5591 u100 100),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3323,Z6905,Z3323,Z3323⟩⟩,⟨⟨Z602,(R (R Z4471 u100 100) u102 102),(R Z7770 u31 31),Z602⟩,⟨(R Z1340 u122 122),Z5201,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2423,(R (R Z5701 u100 100) u127 127),Z2423,Z2423⟩,⟨Z3550,(R Z7059 u31 31),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,Z7266,(R u65 Z23 65)⟩,⟨(R Z805 u76 76),Z4688,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1654,Z5390,Z1654,Z1654⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z5868 u127 127),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z270,(R Z4088 u107 107),(R Z7445 u28 28),Z270⟩,⟨(R u84 Z1010 84),(R Z4836 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u117 Z1911 117),Z5501,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2961 121),(R Z6820 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4347,Z7636,(R u1 Z398 1)⟩,⟨Z1197,(R Z4979 u100 100),Z1197,Z1197⟩,⟨(R u106 Z2171 106),Z5625,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3378,Z6931,Z3378,Z3378⟩⟩,⟨⟨Z652,(R Z4501 u100 100),Z7824,Z652⟩,⟨Z1378,(R (R Z5249 u100 100) u107 107),Z1378,Z1378⟩,⟨(R u108 Z2485 108),(R Z5733 u102 102),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3596,(R Z7097 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3986 u76 76),Z7309,(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z4732 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R Z5411 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6735,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4200 u93 93),Z7482,(R u7 Z310 7)⟩,⟨(R u117 Z1062 117),(R (R Z4857 u76 76) u102 102),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1992 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6851 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z454,(R (R Z4387 u93 93) u107 107),(R Z7690 u28 28),Z454⟩,⟨Z1228,(R Z5000 u100 100),Z1228,Z1228⟩,⟨(R u46 Z2296 46),Z5650,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3430,Z6975,Z3430,Z3430⟩⟩,⟨⟨Z686,(R Z4536 u102 102),Z686,Z686⟩,⟨(R u84 Z1429 84),Z5285,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2547 121),(R Z5791 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z7138 u31 31),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4016 u76 76) u107 107),(R Z7354 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R Z4773 u76 76) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1771,(R Z5442 u127 127),Z1771,Z1771⟩,⟨(R u117 Z2855 117),Z6757,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4263,(R Z7533 u31 31),(R u71 Z329 71)⟩,⟨Z1114,(R Z4891 u76 76),Z1114,Z1114⟩,⟨Z2032,(R Z5567 u93 93),Z2032,Z2032⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6885,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z512,(R Z4424 u100 100),(R (R Z7738 u28 28) u31 31),Z512⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5036,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5680 u100 100),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3501,Z7017,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z723 7),(R Z4613 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1545 126),Z5325,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2614 52),(R (R Z5815 u107 107) u127 127),(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3750,(R Z7192 u28 28),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,Z7243,(R u1 Z11 1)⟩,⟨Z777,Z4655,Z777,Z777⟩,⟨Z1639,(R Z5365 u102 102),Z1639,Z1639⟩,⟨Z2665,Z5845,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4060,Z7417,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),(R Z4811 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1825,Z5482,Z1825,Z1825⟩,⟨Z2928,Z6794,Z2928,Z2928⟩⟩,⟨⟨(R u71 Z365 71),(R Z4316 u93 93),(R Z7598 u31 31),(R u71 Z365 71)⟩,⟨(R u71 Z1163 71),Z4950,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z5596 u100 100),Z2083,Z2083⟩,⟨Z3337,Z6911,Z3337,Z3337⟩⟩,⟨⟨Z620,(R (R Z4479 u100 100) u107 107),(R Z7777 u31 31),Z620⟩,⟨(R (R Z1362 u28 28) u31 31),Z5216,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z5717 u102 102) u107 107),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3568,Z7069,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,Z7278,(R u65 Z27 65)⟩,⟨(R Z809 u76 76),Z4702,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1658,(R Z5396 u127 127),Z1658,Z1658⟩,⟨(R u117 Z2748 117),Z6715,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z294,Z4099,(R Z7450 u28 28),Z294⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4842 u76 76) u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1928,(R (R Z5509 u93 93) u100 100),Z1928,Z1928⟩,⟨Z3018,Z6824,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z418 65),Z4362,(R Z7649 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),Z4985,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2202,Z5630,Z2202,Z2202⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩,⟨⟨Z657,(R Z4506 u100 100),Z657,Z657⟩,⟨Z1385,(R Z5256 u100 100),Z1385,Z1385⟩,⟨(R u108 Z2497 108),(R Z5738 u102 102),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3616,(R Z7109 u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3995 u76 76) u93 93),(R Z7323 u31 31),(R u1 Z43 1)⟩,⟨Z859,(R (R Z4739 u76 76) u100 100),Z859,Z859⟩,⟨Z1713,(R (R Z5419 u93 93) u100 100),Z1713,Z1713⟩,⟨(R u126 Z2816 126),Z6741,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4224,Z7494,(R u7 Z316 7)⟩,⟨Z1079,(R (R Z4870 u76 76) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R (R Z5536 u93 93) u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6857,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4397 u93 93),(R Z7698 u31 31),(R u106 Z473 106)⟩,⟨(R u57 Z1242 57),(R Z5007 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,(R (R Z5657 u100 100) u102 102),Z2310,Z2310⟩,⟨Z3445,Z6986,Z3445,Z3445⟩⟩,⟨⟨Z695,(R Z4547 u102 102),Z695,Z695⟩,⟨(R u84 Z1438 84),Z5293,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,(R Z5796 u107 107),Z2560,Z2560⟩,⟨Z3661,Z7152,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4024 u76 76),(R Z7359 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R Z4779 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,(R Z5448 u100 100),Z1779,Z1779⟩,⟨Z2878,Z6763,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R Z4268 u100 100),Z7546,(R u71 Z333 71)⟩,⟨Z1121,(R (R Z4897 u76 76) u127 127),Z1121,Z1121⟩,⟨Z2038,(R Z5572 u93 93),Z2038,Z2038⟩,⟨(R u126 Z3302 126),Z6889,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4436 u107 107),(R Z7743 u28 28),(R Z540 u76 76)⟩,⟨Z1316,(R Z5041 u127 127),Z1316,Z1316⟩,⟨Z2401,(R (R Z5686 u100 100) u127 127),Z2401,Z2401⟩,⟨Z3517,Z7037,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4619 u107 107) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1585,(R Z5337 u93 93),Z1585,Z1585⟩,⟨Z2625,Z5820,Z2625,Z2625⟩,⟨Z3756,Z7196,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R Z7251 u28 28),(R u1 Z15 1)⟩,⟨Z783,Z4668,Z783,Z783⟩,⟨Z1643,(R Z5371 u102 102),Z1643,Z1643⟩,⟨(R u52 Z2671 52),Z5854,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4068 u93 93),Z7429,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z997 84),(R (R Z4820 u76 76) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1834 52),Z5488,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2941 57),(R Z6808 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4326 u102 102),Z7612,(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),Z4960,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R Z5601 u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3352,Z6920,Z3352,Z3352⟩⟩,⟨⟨Z629,(R Z4486 u100 100),(R Z7784 u31 31),Z629⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5233 u93 93),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5722 u102 102) u107 107),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3575,(R Z7073 u31 31),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,Z7294,(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4708 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5401,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2761 117),Z6720,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z298 u102 102),Z4115,Z7461,(R Z298 u102 102)⟩,⟨Z1023,(R (R Z4847 u76 76) u100 100),Z1023,Z1023⟩,⟨Z1937,(R Z5518 u93 93),Z1937,Z1937⟩,⟨(R u57 Z3022 57),(R Z6840 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4368 u127 127),Z7661,(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R Z4990 u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2209,Z5636,Z2209,Z2209⟩,⟨Z3412,Z6953,Z3412,Z3412⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4520 u102 102) u107 107),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1390,(R Z5262 u102 102),Z1390,Z1390⟩,⟨(R Z2504 u110 110),(R Z5744 u102 102),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3632,(R Z7119 u31 31),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4000 u76 76),Z7335,(R u65 Z63 65)⟩,⟨Z881,(R Z4744 u76 76),Z881,Z881⟩,⟨(R Z1738 u42 42),(R Z5426 u93 93),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2832,Z6748,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z320 71),Z4246,Z7506,(R u71 Z320 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4881 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2013 71),(R (R Z5557 u93 93) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u108 Z3116 108),Z6864,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4411 u93 93),Z7713,(R u106 Z485 106)⟩,⟨(R u121 Z1265 121),(R Z5022 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2339,(R (R (R Z5662 u100 100) u102 102) u127 127),Z2339,Z2339⟩,⟨Z3469,(R Z6995 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z703 u110 110),(R Z4592 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5305,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2596,(R (R Z5801 u107 107) u127 127),Z2596,Z2596⟩,⟨Z3689,Z7160,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4030 u76 76),Z7377,(R u71 (R u65 Z126 65) 71)⟩,⟨Z915,(R (R Z4787 u76 76) u100 100),Z915,Z915⟩,⟨Z1790,(R Z5456 u102 102),Z1790,Z1790⟩,⟨(R u52 Z2897 52),(R Z6770 u31 31),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4284,(R Z7568 u28 28),(R u7 Z337 7)⟩,⟨Z1126,(R Z4923 u93 93),Z1126,Z1126⟩,⟨Z2047,(R Z5578 u93 93),Z2047,Z2047⟩,⟨(R u126 Z3306 126),Z6893,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4448,(R Z7751 u28 28),(R Z545 u107 107)⟩,⟨Z1325,(R Z5046 u127 127),Z1325,Z1325⟩,⟨Z2406,(R Z5691 u100 100),Z2406,Z2406⟩,⟨Z3524,Z7046,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z748 71),Z4624,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5346,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2651,Z5825,Z2651,Z2651⟩,⟨Z3778,Z7204,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R Z7259 u31 31),(R u65 Z19 65)⟩,⟨Z798,Z4676,Z798,Z798⟩,⟨Z1650,(R Z5385 u107 107),Z1650,Z1650⟩,⟨(R u52 Z2678 52),(R Z5861 u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z247,(R Z4075 u100 100),Z7438,Z247⟩,⟨(R u84 Z1002 84),(R Z4831 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1893,Z5494,Z1893,Z1893⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6812,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4336 u107 107),Z7620,(R u1 Z389 1)⟩,⟨Z1182,(R Z4972 u93 93),Z1182,Z1182⟩,⟨(R u121 Z2126 121),(R (R Z5607 u102 102) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3359,Z6925,Z3359,Z3359⟩⟩,⟨⟨Z647,(R Z4492 u100 100),Z7798,Z647⟩,⟨Z1373,Z5241,Z1373,Z1373⟩,⟨(R u46 Z2458 46),(R Z5727 u102 102),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3589,Z7077,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R Z7298 u31 31),Z35⟩,⟨(R u65 Z843 65),Z4724,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z5406,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6725,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4192,Z7471,(R u7 Z305 7)⟩,⟨(R Z1046 u53 53),(R (R Z4852 u76 76) u102 102),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),(R (R Z5525 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),(R Z6845 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R (R Z4375 u93 93) u100 100),Z7675,Z436⟩,⟨Z1223,(R Z4995 u100 100),Z1223,Z1223⟩,⟨(R Z2214 u44 44),Z5641,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,Z6964,Z3424,Z3424⟩⟩,⟨⟨Z680,(R Z4528 u102 102),Z680,Z680⟩,⟨Z1421,(R (R Z5267 u102 102) u127 127),Z1421,Z1421⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z5751 u102 102) u127 127),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3642,(R Z7130 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4004 u76 76) u100 100),(R Z7344 u31 31),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z4749 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,(R Z5432 u102 102),Z1765,Z1765⟩,⟨(R Z2848 u53 53),Z6753,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z325 71),Z4255,(R (R Z7522 u28 28) u31 31),(R u71 Z325 71)⟩,⟨Z1107,(R Z4886 u76 76),Z1107,Z1107⟩,⟨(R u71 Z2021 71),(R Z5563 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3208 126),Z6871,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z496,(R Z4416 u93 93),(R (R Z7733 u28 28) u31 31),Z496⟩,⟨(R u121 Z1277 121),Z5030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5675 u100 100) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3489,(R Z7003 u31 31),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z710 7),(R Z4600 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),Z5320,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z5806 u107 107) u127 127),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3696,(R Z7178 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4042 u76 76),Z7387,(R Z162 u20 20)⟩,⟨(R Z938 u20 20),(R Z4794 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1814 u100 100),(R Z5461 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2912,(R Z6783 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u7 Z341 7),Z4291,Z7582,(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z4930,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R (R Z5586 u93 93) u127 127),Z2064,Z2064⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨Z557,Z4464,(R Z7758 u28 28),Z557⟩,⟨(R Z1336 u122 122),(R Z5056 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2413,(R Z5696 u100 100),Z2413,Z2413⟩,⟨Z3531,Z7054,Z3531,Z3531⟩⟩,⟨⟨Z758,Z4640,Z758,Z758⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5352 u100 100) u102 102),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2657,(R Z5831 u127 127),Z2657,Z2657⟩,⟨Z3800,Z7220,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R Z7238 u28 28),(R u1 Z6 1)⟩,⟨Z774,Z4649,Z774,Z774⟩,⟨Z1635,(R Z5360 u100 100),Z1635,Z1635⟩,⟨(R Z2662 u116 116),Z5840,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4048 u76 76) u127 127),Z7405,(R u84 Z179 84)⟩,⟨(R u84 Z945 84),(R Z4806 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u52 Z1821 52),(R Z5479 u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2925 u116 116),Z6788,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4311 u127 127),(R Z7592 u28 28),(R u71 Z362 71)⟩,⟨(R u7 Z1148 7),Z4944,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2080 u102 102),(R Z5592 u100 100),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3326,Z6906,Z3326,Z3326⟩⟩,⟨⟨Z609,(R (R Z4472 u100 100) u102 102),(R Z7771 u31 31),Z609⟩,⟨Z1341,Z5202,Z1341,Z1341⟩,⟨Z2425,(R Z5705 u100 100),Z2425,Z2425⟩,⟨Z3563,Z7061,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,Z7273,(R u65 Z24 65)⟩,⟨(R Z806 u76 76),(R Z4691 u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1655,Z5391,Z1655,Z1655⟩,⟨(R u52 (R Z2691 u20 20) 52),(R Z5872 u127 127),(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z271,Z4092,(R Z7446 u28 28),Z271⟩,⟨(R u84 Z1013 84),(R (R Z4837 u76 76) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u117 Z1914 117),(R Z5502 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2962 121),Z6821,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4352,Z7637,(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R Z4980 u102 102),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5626,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩,⟨⟨Z653,(R Z4502 u100 100),Z7831,Z653⟩,⟨Z1379,(R Z5251 u100 100),Z1379,Z1379⟩,⟨(R u108 Z2486 108),(R Z5735 u102 102),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3613,Z7100,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3988 u76 76),(R Z7311 u31 31),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4734 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z5415,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6738 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u7 Z312 7),Z4203,(R Z7491 u28 28),(R u7 Z312 7)⟩,⟨(R Z1070 u93 93),(R (R (R Z4858 u76 76) u102 102) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z6853 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z461,(R (R Z4388 u93 93) u107 107),(R Z7691 u28 28),Z461⟩,⟨Z1232,(R (R Z5001 u100 100) u127 127),Z1232,Z1232⟩,⟨(R u46 Z2299 46),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩,⟨⟨Z689,(R Z4543 u102 102),Z689,Z689⟩,⟨(R u84 Z1431 84),Z5286,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2548 121),(R Z5793 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7139 u31 31),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z88,(R Z4020 u76 76),(R Z7355 u28 28),Z88⟩,⟨(R u84 Z902 84),(R Z4776 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1773,(R (R Z5443 u100 100) u102 102),Z1773,Z1773⟩,⟨(R u117 Z2863 117),Z6758,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4264,(R Z7534 u31 31),(R u71 Z330 71)⟩,⟨Z1116,(R Z4892 u76 76),Z1116,Z1116⟩,⟨Z2033,(R Z5569 u93 93),Z2033,Z2033⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6886,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z514,(R Z4427 u102 102),(R (R Z7740 u28 28) u31 31),Z514⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5037,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5681 u100 100),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3503,Z7021,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z733 71),(R Z4614 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1546 126),(R (R Z5328 u93 93) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u52 Z2619 52),(R (R Z5816 u107 107) u127 127),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3752,(R Z7193 u31 31),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R (R Z7248 u28 28) u31 31),(R u1 Z12 1)⟩,⟨Z779,Z4663,Z779,Z779⟩,⟨Z1640,(R Z5366 u102 102),Z1640,Z1640⟩,⟨(R u52 Z2667 52),(R Z5846 u127 127),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4062,Z7418,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u52 Z1828 52),Z5483,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2929 u116 116),Z6795,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4319,(R Z7599 u31 31),(R u71 Z366 71)⟩,⟨(R u71 Z1165 71),Z4953,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),(R (R Z5597 u100 100) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3339,Z6917,Z3339,Z3339⟩⟩,⟨⟨Z621,(R (R Z4480 u100 100) u107 107),(R Z7779 u31 31),Z621⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5224 u93 93) u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2449 u107 107),(R (R Z5718 u102 102) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3570,Z7070,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3882,Z7280,(R u65 Z28 65)⟩,⟨(R Z810 u76 76),Z4703,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1659,Z5397,Z1659,Z1659⟩,⟨(R u117 Z2755 117),Z6716,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R Z295 u102 102),Z4100,(R Z7455 u31 31),(R Z295 u102 102)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4843 u76 76) u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1931,(R Z5514 u93 93),Z1931,Z1931⟩,⟨(R u57 Z3019 57),Z6832,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4363,(R Z7653 u31 31),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),Z4986,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2206,Z5632,Z2206,Z2206⟩,⟨Z3386,Z6940,Z3386,Z3386⟩⟩,⟨⟨(R u46 Z659 46),(R Z4508 u100 100),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1386,(R (R Z5257 u100 100) u127 127),Z1386,Z1386⟩,⟨(R u108 Z2498 108),(R Z5740 u102 102),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3617,Z7111,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3996 u76 76) u93 93),Z7326,(R u1 Z44 1)⟩,⟨Z864,(R (R Z4740 u76 76) u102 102),Z864,Z864⟩,⟨Z1724,(R Z5423 u93 93),Z1724,Z1724⟩,⟨Z2825,Z6742,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z4227,Z7495,(R u7 Z317 7)⟩,⟨Z1082,(R (R (R Z4875 u76 76) u107 107) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R (R Z5540 u93 93) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3103 108),Z6858,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4399 u93 93),(R Z7699 u31 31),(R u106 Z476 106)⟩,⟨(R u57 Z1248 57),(R Z5009 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R (R Z5658 u100 100) u102 102),Z2332,Z2332⟩,⟨Z3446,(R (R Z6992 u28 28) u31 31),Z3446,Z3446⟩⟩,⟨⟨(R Z700 u110 110),(R Z4548 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1443 u76 76),(R Z5297 u127 127),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u52 Z2564 52),(R Z5797 u107 107),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3663,Z7153,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4026 u76 76),(R Z7364 u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R Z4782 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,(R Z5451 u100 100),Z1782,Z1782⟩,⟨(R u52 Z2884 52),Z6764,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z334,(R Z4271 u102 102),Z7547,Z334⟩,⟨Z1123,(R Z4901 u76 76),Z1123,Z1123⟩,⟨Z2041,(R Z5574 u93 93),Z2041,Z2041⟩,⟨(R u126 Z3303 126),Z6890,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4440,(R Z7745 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1317,Z5042,Z1317,Z1317⟩,⟨Z2402,(R Z5687 u100 100),Z2402,Z2402⟩,⟨Z3519,Z7038,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4620 u107 107) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u93 93),(R Z5338 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2626,Z5821,Z2626,Z2626⟩,⟨Z3758,Z7197,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7252 u28 28),(R u1 Z16 1)⟩,⟨Z787,(R Z4671 u127 127),Z787,Z787⟩,⟨Z1644,(R Z5382 u107 107),Z1644,Z1644⟩,⟨(R u52 Z2672 52),Z5855,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,Z7433,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z998 84),(R (R Z4824 u76 76) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u52 Z1837 52),Z5489,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u57 Z2945 57),(R Z6809 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4327 u102 102),Z7613,(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),Z4964,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5602 u102 102),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩,⟨⟨Z632,(R Z4488 u100 100),(R Z7786 u31 31),Z632⟩,⟨Z1368,(R Z5236 u102 102),Z1368,Z1368⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5723 u102 102) u107 107),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3577,Z7074,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3927 u100 100),Z7295,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4721,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5402 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2764 117),(R Z6722 u31 31),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z302 7),Z4116,Z7462,(R u7 Z302 7)⟩,⟨Z1025,(R (R (R Z4848 u76 76) u100 100) u127 127),Z1025,Z1025⟩,⟨(R u46 Z1939 46),(R Z5519 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u57 Z3029 57),(R Z6841 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4371 u93 93),Z7667,(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R (R Z4991 u100 100) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2210 u44 44),(R Z5637 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3413,Z6959,Z3413,Z3413⟩⟩,⟨⟨(R u46 Z667 46),(R Z4523 u102 102),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1391,(R Z5263 u102 102),Z1391,Z1391⟩,⟨(R u57 Z2509 57),(R Z5745 u102 102),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z7122,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4001 u76 76) u100 100),Z7337,(R u65 Z64 65)⟩,⟨Z882,(R Z4745 u76 76),Z882,Z882⟩,⟨(R u106 Z1746 106),(R Z5428 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2834,Z6749,Z2834,Z2834⟩⟩,⟨⟨(R u71 Z321 71),Z4247,(R Z7513 u31 31),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4882 u76 76) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6866,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4412 u93 93),Z7718,(R u106 Z486 106)⟩,⟨(R u121 Z1270 121),(R Z5023 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z5672 u100 100) u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3470,(R Z6996 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z704 u110 110),(R Z4595 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5310,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2605,(R Z5802 u107 107),Z2605,Z2605⟩,⟨Z3690,Z7162,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4038 u76 76),Z7378,(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R (R Z4788 u76 76) u102 102),Z917,Z917⟩,⟨Z1791,(R Z5457 u102 102),Z1791,Z1791⟩,⟨(R (R Z2902 u54 54) u64 64),Z6772,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4285,(R Z7569 u31 31),(R u7 Z338 7)⟩,⟨Z1127,Z4924,Z1127,Z1127⟩,⟨Z2052,(R Z5579 u93 93),Z2052,Z2052⟩,⟨(R Z3315 u127 127),Z6894,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z547,Z4452,(R Z7753 u28 28),Z547⟩,⟨Z1326,Z5049,Z1326,Z1326⟩,⟨Z2407,(R (R Z5692 u100 100) u127 127),Z2407,Z2407⟩,⟨Z3527,Z7047,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z749 71),Z4625,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),Z5347,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2652,Z5826,Z2652,Z2652⟩,⟨Z3780,Z7209,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R Z7260 u31 31),(R u65 Z20 65)⟩,⟨Z799,Z4682,Z799,Z799⟩,⟨Z1651,(R Z5387 u107 107),Z1651,Z1651⟩,⟨(R u52 Z2680 52),(R Z5862 u127 127),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z267,(R Z4079 u102 102),Z7439,Z267⟩,⟨(R u84 Z1004 84),(R Z4832 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1894 u53 53),Z5496,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2955 121),Z6813,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4340,Z7622,(R u1 Z392 1)⟩,⟨Z1184,(R Z4973 u93 93),Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R Z5618 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z6926,Z3372,Z3372⟩⟩,⟨⟨(R Z649 u93 93),(R Z4493 u100 100),Z7800,(R Z649 u93 93)⟩,⟨Z1374,Z5244,Z1374,Z1374⟩,⟨Z2463,(R Z5730 u102 102),Z2463,Z2463⟩,⟨Z3591,Z7083,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3982 u76 76),Z7300,(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R Z4727 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R Z5407 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6731,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4195,Z7474,(R u7 Z306 7)⟩,⟨(R Z1049 u53 53),(R (R Z4853 u76 76) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),(R (R Z5526 u93 93) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z6848 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R (R Z4376 u93 93) u100 100),Z7677,Z440⟩,⟨(R u84 Z1225 84),(R Z4996 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5642 u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3425,Z6965,Z3425,Z3425⟩⟩,⟨⟨Z681,(R Z4531 u102 102),Z681,Z681⟩,⟨(R u84 Z1422 84),(R Z5277 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2541 121),(R (R Z5752 u102 102) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,(R Z7131 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4006 u76 76) u102 102),Z7347,(R u65 Z68 65)⟩,⟨(R u84 Z891 84),(R (R Z4750 u76 76) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1766,Z5436,Z1766,Z1766⟩,⟨Z2850,(R Z6754 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z326 71),Z4256,(R Z7525 u28 28),(R u71 Z326 71)⟩,⟨Z1108,(R Z4887 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R Z5564 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z6873,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z499,(R (R Z4419 u93 93) u127 127),(R (R Z7734 u28 28) u31 31),Z499⟩,⟨(R Z1282 u93 93),Z5031,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2347 u125 125),(R (R Z5677 u100 100) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3491,(R Z7006 u31 31),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z714 7),(R Z4602 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1541 126),Z5321,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u122 122),(R Z5809 u107 107),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3716,(R Z7179 u31 31),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R Z4043 u76 76),Z7389,Z163⟩,⟨(R Z940 u20 20),(R Z4796 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5462 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2913,(R Z6784 u31 31),Z2913,Z2913⟩⟩,⟨⟨(R u7 Z342 7),Z4303,(R (R Z7588 u28 28) u31 31),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z4934,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R (R Z5587 u100 100) u102 102),Z2076,Z2076⟩,⟨Z3320,Z6900,Z3320,Z3320⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4467 u127 127),(R Z7760 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1337 u122 122),(R Z5196 u100 100),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2415,(R (R Z5697 u100 100) u127 127),Z2415,Z2415⟩,⟨Z3545,Z7056,Z3545,Z3545⟩⟩,⟨⟨Z764,Z4643,Z764,Z764⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z5354 u100 100) u107 107),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2658,Z5835,Z2658,Z2658⟩,⟨Z3818,Z7221,Z3818,Z3818⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39397 ok39397)
