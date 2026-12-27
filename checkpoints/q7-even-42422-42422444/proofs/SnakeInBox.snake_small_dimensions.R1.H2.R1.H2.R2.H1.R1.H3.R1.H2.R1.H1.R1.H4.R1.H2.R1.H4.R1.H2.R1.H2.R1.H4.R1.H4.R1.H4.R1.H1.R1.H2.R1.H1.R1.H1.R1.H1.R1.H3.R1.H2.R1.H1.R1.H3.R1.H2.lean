import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s12830 : Store4 := (node (node (node (node (node (lf 155653) (lf 129207314768067) (lf 3244337) (lf 1053968764695822438)) (node (lf 10256632915856606773254) (lf 135804653068487) (lf 9060679780) (lf 7453367393773962166294)) (node (lf 11342766217) (lf 1053968771877191842) (lf 1053934679835361320) (lf 1044943978355015748)) (node (lf 4362575901) (lf 132507057856721) (lf 123158993305676) (lf 4362575901))) (node (node (lf 1630343) (lf 5436465227) (lf 3490133) (lf 6272586614173472079880)) (node (lf 119857371897994) (lf 6510288981) (lf 864791188308672540) (lf 7969930273233320935450)) (node (lf 11611234445) (lf 9076870068535266394278) (lf 963864884968865836) (lf 1044953874094030918)) (node (lf 1597507) (lf 991349) (lf 14362001492) (lf 1597507))) (node (node (lf 112159850864778) (lf 1712209) (lf 3342703) (lf 7674737322161552801800)) (node (lf 12953329823) (lf 15101305051) (lf 117655797940252) (lf 7674737338654227218470)) (node (lf 35737416605737) (lf 1071986469458690250) (lf 12214632502) (lf 35737416605737)) (node (lf 55531042086981) (lf 1941725) (lf 981902374564741206) (lf 55531042086981))) (node (node (lf 7600842271574581133446) (lf 6107603027) (lf 3539325) (lf 7969876222341210996748)) (node (lf 88859811084653856798556166) (lf 1585320401054597152) (lf 8633995053186144632872) (lf 127556502716464)) (node (lf 104465886920854) (lf 132507192090831) (lf 117660629778496) (lf 104465886920854)) (node (lf 5973352519) (lf 3227927) (lf 131956025983066) (lf 5973352519)))) (node (node (node (lf 1597603) (lf 44535388921925) (lf 3277113) (lf 15704457322)) (node (lf 14429905047) (lf 8191327264458147414166) (lf 819747494782369820) (lf 7969885235038023893014)) (node (lf 1400875) (lf 1892455) (lf 7084369473998944649260) (lf 7969930296323065118788)) (node (lf 12953575583) (lf 132506990739664) (lf 8634112166567665778764) (lf 12953575583))) (node (node (lf 92368641532038) (lf 5302214727) (lf 3440993) (lf 7969741112153366380552)) (node (lf 6375596055) (lf 15101272279) (lf 105558753935388) (lf 1044942876427452448)) (node (lf 3288719403) (lf 9076870067985174806694) (lf 11543707692) (lf 8781587038866296668234)) (node (lf 14161584323) (lf 8121147495) (lf 1080987063388209236) (lf 14161584323))) (node (node (lf 81605370723245044590002182) (lf 132505178595533) (lf 3252619) (lf 7969930263337716285448)) (node (lf 15101075617) (lf 53332690034775) (lf 128650914381852) (lf 855777391849898026)) (node (lf 62125695672337) (lf 1071985919098699946) (lf 8486421113790339317824) (lf 62125695672337)) (node (lf 1630279) (lf 3482023) (lf 1008923972329013334) (lf 1630279))) (node (node (lf 3288473613) (lf 14698569923) (lf 92368037249064) (lf 7969930265536739541004)) (node (lf 127005338443943) (lf 123709890896033) (lf 92365688307752) (lf 972888576092618800)) (node (lf 4362526761) (lf 131407411994831) (lf 12885721152) (lf 4362526761)) (node (lf 5436383241) (lf 3522845) (lf 126458870415456) (lf 5436383241)))) (node (node (node (lf 4630618117) (lf 121510062301387) (lf 3342663) (lf 127556503167044)) (node (lf 1777815) (lf 9076798001593970114710) (lf 11274616860) (lf 8781587010278994346006)) (node (lf 15772016811) (lf 131407277777063) (lf 864785693166534700) (lf 8781623064364780814404)) (node (lf 1581121) (lf 974931) (lf 1080976068808933452) (lf 1581121))) (node (node (lf 614411) (lf 14027448519) (lf 3424613) (lf 936823494652854280)) (node (lf 10671579287) (lf 121510733373595) (lf 12885426204) (lf 1044953871543894048)) (node (lf 3154468903) (lf 15638249640) (lf 8486421108292781178934) (lf 1044953874765119568)) (node (lf 15235342531) (lf 16577781975) (lf 819284) (lf 15235342531))) (node (node (lf 1433745) (lf 132506252353681) (lf 3506553) (lf 8781623031379431981064)) (node (lf 1400995) (lf 122610245099727) (lf 8633850937998068514856) (lf 8781541985277836836906)) (node (lf 91882494649641645491191824) (lf 16175177933) (lf 1008911876090396736) (lf 91882494649641645491191824)) (node (lf 127008023044291) (lf 3293449) (lf 126458199326806) (lf 127008023044291))) (node (node (lf 9731940489) (lf 1531287650685304900) (lf 117656804573268) (lf 765694403246637078)) (node (lf 8486285992611741450374) (lf 1013430876934635680) (lf 8265105207707556298792) (lf 1071975465952673840)) (node (lf 171528109342760) (lf 1080995317913600174) (lf 1080969471739166784) (lf 171528109342760)) (node (lf 58829979623499) (lf 3227943) (lf 131956428636256) (lf 58829979623499)))) (node (node (node (lf 581639) (lf 8117504253868195217548) (lf 3375445) (lf 7231799291609604079624)) (node (lf 1777801) (lf 66526426882133) (lf 94564711235612) (lf 972862187813339162)) (node (lf 33538393350187) (lf 127008828350631) (lf 963864884029325356) (lf 7969930297422576746566)) (node (lf 12953567392) (lf 2023651) (lf 117654455763028) (lf 12953567392))) (node (node (lf 1663115) (lf 16040714443) (lf 3359083) (lf 7305793433487435923464)) (node (lf 14966841503) (lf 999920078253867210) (lf 8053751836) (lf 7969849215037097885734)) (node (lf 12819226795) (lf 61030076604459) (lf 12214501430) (lf 12819226795)) (node (lf 1613893) (lf 1693419988264583256) (lf 15704342612) (lf 1613893))) (node (node (lf 1695879) (lf 1080987069898670224) (lf 3416479) (lf 7674521151578461880332)) (node (lf 1417379) (lf 1008928926440472734) (lf 105564391079976) (lf 972881979022753840)) (node (lf 4228309015) (lf 1957999) (lf 105561170018368) (lf 4228309015)) (node (lf 1035945575865442438) (lf 3244303) (lf 131955757547606) (lf 1035945575865442438))) (node (node (lf 14026940553) (lf 103367511405016791359471638) (lf 14362402902) (lf 972859988790083606)) (node (lf 3288670247) (lf 15504007363) (lf 123156577386536) (lf 1044953873557159998)) (node (lf 1556650) (lf 62129856716849) (lf 112158239785036) (lf 1556650)) (node (lf 129206375243971) (lf 3195179) (lf 15704342628) (lf 129206375243971))))) (node (node (node (node (lf 548875) (lf 8043708269824413548682) (lf 3309873) (lf 131956831289446)) (node (lf 10256777044239291965446) (lf 135804653068439) (lf 1106040) (lf 7674728322658879438870)) (node (lf 15637749927) (lf 1603345245797105732) (lf 128654135607336) (lf 8781541999571487998020)) (node (lf 4094009373) (lf 132507124990184) (lf 1035940071327170636) (lf 4094009373))) (node (node (lf 1122313) (lf 5436465223) (lf 3359063) (lf 7231871349203642138632)) (node (lf 1279055281669775386) (lf 66526963769429) (lf 963870381587218460) (lf 7305793446681575456800)) (node (lf 15906218155) (lf 8781695141208057757862) (lf 1053936877919043628) (lf 8781623065464292442182)) (node (lf 5033746499) (lf 958565) (lf 119854821228628) (lf 5033746499))) (node (node (lf 112161729912970) (lf 7583965261) (lf 3408241) (lf 7969885227341442498568)) (node (lf 15100813471) (lf 14832853197) (lf 123153356161052) (lf 7969885243834116915238)) (node (lf 26941055115281) (lf 1071986469458690218) (lf 126456051843126) (lf 26941055115281)) (node (lf 13691822274) (lf 1933532) (lf 119861129461846) (lf 13691822274))) (node (node (lf 1187857) (lf 6107619411) (lf 3383707) (lf 7674737324360576057356)) (node (lf 88859811120685952419553286) (lf 123710025179345) (lf 918826691014000680) (lf 936857579513495600)) (node (lf 135252682399910) (lf 132507192090799) (lf 981890279936835648) (lf 135252682399910)) (node (lf 5436399625) (lf 3277079) (lf 14630715482) (lf 5436399625)))) (node (node (node (lf 106663500660870) (lf 44535388921869) (lf 3309881) (lf 16107110512)) (node (lf 963870386419851398) (lf 9076798002144061571222) (lf 864783491727163420) (lf 8781541974282720559126)) (node (lf 90068884478223274941366282) (lf 61029808136231) (lf 7896026213243641315372) (lf 1044949475913236548)) (node (lf 12819292335) (lf 974965) (lf 1035940072535146572) (lf 12819292335))) (node (node (lf 106507) (lf 7449731147) (lf 3514795) (lf 1044926382142177288)) (node (lf 10805829787) (lf 15034163414) (lf 105559827677212) (lf 7674737335355692335136)) (node (lf 3288719399) (lf 132506789404841) (lf 105565330604086) (lf 8191327257303536304202)) (node (lf 15235326147) (lf 8121147479) (lf 123153356161108) (lf 15235326147))) (node (node (lf 1187979) (lf 132506252353743) (lf 3408249) (lf 1044949471886704648)) (node (lf 1008911880453079184) (lf 123710025195735) (lf 131949449314332) (lf 891806189405732906)) (node (lf 62126769446953) (lf 16175177963) (lf 918839885153534016) (lf 62126769446953)) (node (lf 98531217821735768159698950) (lf 3514795) (lf 117655798054998) (lf 98531217821735768159698950))) (node (node (lf 5435957261) (lf 119861130453186) (lf 92368037412904) (lf 1044953870201716748)) (node (lf 127005875314855) (lf 1013431976714764496) (lf 1053934678895657000) (lf 972891874627551280)) (node (lf 8120705079) (lf 131407411994799) (lf 1035933475465379904) (lf 8120705079)) (node (lf 5973254153) (lf 3178785) (lf 1053965466160939104) (lf 5973254153)))) (node (node (node (lf 73735) (lf 121510062301381) (lf 3490121) (lf 127557845344344)) (node (lf 14563860617) (lf 1777753) (lf 819749693805658140) (lf 1044953870872805398)) (node (lf 15771984035) (lf 135805324288199) (lf 8855301941074556616748) (lf 1071984267817238596)) (node (lf 4362592305) (lf 1007715) (lf 13691191372) (lf 4362592305))) (node (node (lf 1155211) (lf 14966989007) (lf 3457381) (lf 972852292208689160)) (node (lf 12819095707) (lf 122610245066907) (lf 117653516222492) (lf 1071984265401319456)) (node (lf 7449468971) (lf 131957033582760) (lf 100062269702198) (lf 8781623070961850581072)) (node (lf 14161633475) (lf 16577781943) (lf 1053968763756265556) (lf 14161633475))) (node (node (lf 1695889) (lf 1080987069898670284) (lf 3187075) (lf 1071984263790706696)) (node (lf 1859747) (lf 1008928926708973774) (lf 774711502937882664) (lf 7674755355251759988778)) (node (lf 91882494649641645491159056) (lf 16175177901) (lf 105559827841088) (lf 91882494649641645491159056)) (node (lf 127008023109831) (lf 3178765) (lf 1053959968602800214) (lf 127008023109831))) (node (node (lf 10805715085) (lf 1531287650886656068) (lf 126452897726548) (lf 8781415873493153955862)) (node (lf 8486322021408760414342) (lf 6913040483) (lf 117659019165736) (lf 130857453862960)) (node (lf 171531867439144) (lf 1080995317645164718) (lf 12885884992) (lf 171531867439144)) (node (lf 99740291179273090748661770) (lf 3260711) (lf 15033368672) (lf 99740291179273090748661770)))) (node (node (node (lf 1122439) (lf 8707800064226900869260) (lf 3391829) (lf 7305586267904576503816)) (node (lf 118757994446984) (lf 6510288983) (lf 1080958476085461020) (lf 7969876230037792391194)) (node (lf 1351112876781576234) (lf 135805726941383) (lf 94564711563308) (lf 1044949476047454278)) (node (lf 1581246) (lf 2023635) (lf 1053959967663112276) (lf 1581246))) (node (node (lf 42334217805837) (lf 14966972615) (lf 3441003) (lf 7674728314962298044424)) (node (lf 1318945) (lf 999920078253801626) (lf 688156) (lf 7305793449980110340134)) (node (lf 16040452267) (lf 13355992209000575549482) (lf 117659958689846) (lf 16040452267)) (node (lf 5704884293) (lf 1007723) (lf 131949449314388) (lf 5704884293))) (node (node (lf 1433759) (lf 1080987069898653840) (lf 3441021) (lf 7231889365801174908940)) (node (lf 1417385) (lf 1004422578034032798) (lf 918826688598081576) (lf 891820483057057840)) (node (lf 3691307031) (lf 62129856929895) (lf 12885590080) (lf 3691307031)) (node (lf 5436399685) (lf 3260687) (lf 14362280022) (lf 5436399685))) (node (node (lf 14027071633) (lf 119311441748167) (lf 119855828107354) (lf 1071939182068629526)) (node (lf 26940786663433) (lf 15504007331) (lf 1053934678895788072) (lf 8781623061066245931070)) (node (lf 1556634) (lf 202317723713616) (lf 13690896460) (lf 1556634)) (node (lf 129207314784459) (lf 3326251) (lf 131949449314404) (lf 129207314784459))))) (node (node (node (node (lf 1597575) (lf 8634058124478159274122) (lf 3178809) (lf 15436021862)) (node (lf 12282224791) (lf 135804116066455) (lf 1138808) (lf 7969876227838769135638)) (node (lf 15637749897) (lf 195720855199842) (lf 1080956277599633448) (lf 7969903274725300846660)) (node (lf 12953575607) (lf 132507124990160) (lf 112158239916108) (lf 12953575607))) (node (node (lf 9740061023700435124228) (lf 6376005711) (lf 3318163) (lf 7305658325498614562824)) (node (lf 2214846487) (lf 8120901717) (lf 100063611633692) (lf 7674728328156437577760)) (node (lf 129753983303820) (lf 9076843046387410583718) (lf 94566053871660) (lf 8781650087062056714310)) (node (lf 13356277955) (lf 958549) (lf 14630469716) (lf 13356277955))) (node (node (lf 385055) (lf 7584096337) (lf 3457393) (lf 1044943974328483848)) (node (lf 12953329809) (lf 15101305037) (lf 15033171996) (lf 1044953871946547238)) (node (lf 62125695672361) (lf 1071986469458493610) (lf 128655075131446) (lf 62125695672361)) (node (lf 1614018) (lf 3318163) (lf 8634085150467459645526) (lf 1614018))) (node (node (lf 1140957193) (lf 14698602707) (lf 92368037117992) (lf 7969885229540465754124)) (node (lf 100616656707747) (lf 123710025113761) (lf 963862685006069800) (lf 972886377069330480)) (node (lf 135252682399894) (lf 132507192058063) (lf 123158187999296) (lf 135252682399894)) (node (lf 5973270537) (lf 3293463) (lf 123153356193888) (lf 5973270537)))) (node (node (node (lf 872488965) (lf 42336231399437) (lf 3350935) (lf 15570264112)) (node (lf 1319063) (lf 9076770979996205891734) (lf 1053934678895296540) (lf 7674755344256643710998)) (node (lf 11745468587) (lf 128108608643239) (lf 7527136367765052981292) (lf 8781587035567761784900)) (node (lf 12819292319) (lf 1007735) (lf 1053954471044661324) (lf 12819292319))) (node (node (lf 221195) (lf 7449731143) (lf 3375461) (lf 7969759126551875895304)) (node (lf 12819112095) (lf 52232909840411) (lf 1080969471201902620) (lf 7969885240535582031904)) (node (lf 4228259887) (lf 16108036326) (lf 918834385179476022) (lf 1044953874362466378)) (node (lf 13624729795) (lf 8121147447) (lf 15033172052) (lf 13624729795))) (node (node (lf 1187975) (lf 123709085556881) (lf 3424633) (lf 8191327221019652587528)) (node (lf 2886000675) (lf 123710025195727) (lf 983068) (lf 972870983906361386)) (node (lf 62125695639569) (lf 15906726093) (lf 112163071557696) (lf 62125695639569)) (node (lf 118211393151171) (lf 3227913) (lf 8634112172065223917654) (lf 118211393151171))) (node (node (lf 3288473609) (lf 12544308436063486623812) (lf 12214919222) (lf 7969741119849947774998)) (node (lf 127005875298467) (lf 1013431976714698912) (lf 92367030485032) (lf 999917870841004080)) (node (lf 8120623145) (lf 1080995317913796814) (lf 1053947873974894656) (lf 8120623145)) (node (lf 5973352457) (lf 3244321) (lf 128657893703776) (lf 5973352457)))) (node (node (node (lf 188423) (lf 121510062301325) (lf 3244363) (lf 7969624018563054534664)) (node (lf 1319049) (lf 53332287348821) (lf 918828887084204060) (lf 8781623039076013375510)) (node (lf 8633859947400709554314) (lf 131407143526599) (lf 864785694508711980) (lf 7674755370644922777670)) (node (lf 4362575921) (lf 1007699) (lf 981902372551442516) (lf 4362575921))) (node (node (lf 1269899) (lf 16040730831) (lf 3506533) (lf 127552476020744)) (node (lf 14966579355) (lf 122610245001371) (lf 6711574556) (lf 972868784883105830)) (node (lf 7449600047) (lf 16108036264) (lf 1035927976699134006) (lf 1044957173836922968)) (node (lf 15235375299) (lf 16577650871) (lf 126451891093588) (lf 15235375299))) (node (node (lf 1302667) (lf 1008921229322190992) (lf 3219847) (lf 7231799293808627335180)) (node (lf 11476983971) (lf 1008928926708973726) (lf 100066832859176) (lf 1044953872214982698)) (node (lf 1499191) (lf 15906480301) (lf 1035933474257272896) (lf 1499191)) (node (lf 963883583311200390) (lf 3162383) (lf 128657222615126) (lf 963883583311200390))) (node (node (lf 14026940557) (lf 48934106488855) (lf 9060679764) (lf 891795194289455126)) (node (lf 8486322024707295297670) (lf 7181475939) (lf 8634085125178692206632) (lf 7969876249829001691198)) (node (lf 171531867521064) (lf 1076488969238724782) (lf 1035940071327039564) (lf 171531867521064)) (node (lf 120410416455883) (lf 3309863) (lf 15435874404) (lf 120410416455883)))) (node (node (node (lf 1237127) (lf 8707854109071898132620) (lf 3424597) (lf 7674521149379438624776)) (node (lf 1269787) (lf 66526963769431) (lf 94566053412892) (lf 7674737332057157451802)) (node (lf 1351112876580225036) (lf 135805189808295) (lf 1053936877918912556) (lf 8781587036667273412678)) (node (lf 12953567392) (lf 1859795) (lf 1080981565829988436) (lf 12953567392))) (node (node (lf 81000834017446539126980612) (lf 16040714439) (lf 3285391) (lf 7969876220142187741192)) (node (lf 53330676293661) (lf 990912328639266970) (lf 117654455762972) (lf 7674728331454972461094)) (node (lf 12819226791) (lf 131407546245323) (lf 1035927976699265078) (lf 12819226791)) (node (lf 6778626117) (lf 1007707) (lf 16107044948) (lf 6778626117))) (node (node (lf 1695903) (lf 1728595) (lf 3473789) (lf 7674611223571009454092)) (node (lf 11544101026) (lf 53332689952801) (lf 7896125290236420390952) (lf 936856480001851440)) (node (lf 105015642742935) (lf 110620845065368920025317422) (lf 8265105220901695832128) (lf 105015642742935)) (node (lf 5973270597) (lf 3293455) (lf 126458467762266) (lf 5973270597))) (node (node (lf 936836693155217544) (lf 135804653084887) (lf 15033491552) (lf 7969849206241004863510)) (node (lf 2751782921) (lf 15772442819) (lf 92367030616104) (lf 7674737355146901635140)) (node (lf 1392794) (lf 202317723713584) (lf 8043744298613848326220) (lf 1392794)) (node (lf 120410416439491) (lf 3457325) (lf 16107044964) (lf 120410416439491))))) (node (node (node (node (lf 1335435) (lf 1679437) (lf 3227961) (lf 1080992561483350122)) (node (lf 14429708439) (lf 9076798002144061571270) (lf 774711497837576220) (lf 7674737329858134196246)) (node (lf 127554691580040) (lf 195720855199812) (lf 11275272232) (lf 1044946177378304068)) (node (lf 12953575599) (lf 132507124957392) (lf 13691027532) (lf 12953575599))) (node (node (lf 11342585993) (lf 7449747535) (lf 3408225) (lf 7674593206973476683784)) (node (lf 2080595991) (lf 8120967257) (lf 918839882200645660) (lf 7969876233336327274528)) (node (lf 1433647) (lf 9076870068535266164902) (lf 1080958476622889004) (lf 1071984267951456326)) (node (lf 13624713411) (lf 2023543) (lf 1053965465221333076) (lf 13624713411))) (node (node (lf 647215) (lf 123709085573325) (lf 3482023) (lf 7969903241739952013320)) (node (lf 15100813457) (lf 123160135155916) (lf 128649974808604) (lf 1071984265803972646)) (node (lf 62126769446957) (lf 1062978719843958954) (lf 12214796342) (lf 62126769446957)) (node (lf 1671365) (lf 3416479) (lf 8855446079352376918102) (lf 1671365))) (node (node (lf 2214731789) (lf 14430134467) (lf 981877086803935272) (lf 7969903243938975268876)) (node (lf 100617059377319) (lf 123709890961617) (lf 1008898681950863400) (lf 1071965570347876400)) (node (lf 135252212498582) (lf 132507192058031) (lf 105561170149440) (lf 135252212498582)) (node (lf 5973352517) (lf 3326231) (lf 1035951067651424352) (lf 5973352517)))) (node (node (node (lf 4630585349) (lf 44535388872717) (lf 3547567) (lf 972885279906660420)) (node (lf 1237129) (lf 9076798002144061472918) (lf 92367030124572) (lf 7969930271034297679894)) (node (lf 15772000427) (lf 131407277777095) (lf 864785692092792876) (lf 1044953873959813188)) (node (lf 864796144030826654) (lf 974947) (lf 128656551526476) (lf 864796144030826654))) (node (node (lf 352267) (lf 14027448523) (lf 3391845) (lf 882780298319101960)) (node (lf 14966595743) (lf 122610379350171) (lf 105561169854492) (lf 7969930276531855818784)) (node (lf 7449485359) (lf 131957033582760) (lf 918834386253217846) (lf 8191327260602071187536)) (node (lf 14161600707) (lf 7986798679) (lf 8053882964) (lf 14161600707))) (node (node (lf 1302673) (lf 132505178579089) (lf 3449251) (lf 1044953869933281288)) (node (lf 1368227) (lf 123710025162911) (lf 7084324435803647606824) (lf 7969876238833885413418)) (node (lf 91880723694654925561987088) (lf 15906726061) (lf 963875879145603136) (lf 91880723694654925561987088)) (node (lf 127007486173379) (lf 3260681) (lf 1035945570093285462) (lf 127007486173379))) (node (node (lf 5436088337) (lf 1531287650886656082) (lf 12886007872) (lf 1044926383081701398)) (node (lf 6715398561535624495238) (lf 1013431976446263456) (lf 11274977320) (lf 127557845057584)) (node (lf 8120705065) (lf 1080995317913796782) (lf 128655746220096) (lf 8120705065)) (node (lf 1477229061658427400) (lf 3211559) (lf 1080987063925211232) (lf 1477229061658427400)))) (node (node (node (lf 319495) (lf 8707854109071898132676) (lf 3293515) (lf 6272568599774962565128)) (node (lf 1777825) (lf 5973401685) (lf 94563637493788) (lf 1071984264730230806)) (node (lf 1417261) (lf 131407143526567) (lf 105564659515436) (lf 8781560015069509140550)) (node (lf 4362477601) (lf 811091) (lf 1008923970718318676) (lf 4362477601))) (node (node (lf 1400971) (lf 13893198023) (lf 3539301) (lf 7969849198544423469064)) (node (lf 12819095703) (lf 120410684874907) (lf 128649974677532) (lf 127554489286694)) (node (lf 11745452199) (lf 1925227) (lf 100063611879478) (lf 1071984269159415896)) (node (lf 8338874188302428700867) (lf 135805122822326) (lf 128650914381908) (lf 8338874188302428700867))) (node (node (lf 1695883) (lf 1080978823360118928) (lf 3391869) (lf 7453160222693544607756)) (node (lf 1384611) (lf 1008928926708908190) (lf 864783495485456424) (lf 8781623050071129653290)) (node (lf 4228309031) (lf 1080994218401956012) (lf 1053947873035190336) (lf 4228309031)) (node (lf 1035941177349128326) (lf 3211535) (lf 1080981566367072342) (lf 1035941177349128326))) (node (node (lf 10805715081) (lf 52232641372183) (lf 1106004) (lf 936831191234248726)) (node (lf 1384489) (lf 15772475619) (lf 1008898683561574440) (lf 7969930293024530235454)) (node (lf 12819194011) (lf 1974385) (lf 1053954470104957004) (lf 12819194011)) (node (lf 120410282221763) (lf 3326247) (lf 128650914381924) (lf 120410282221763)))) (node (node (node (lf 1368199) (lf 8707854107422429315212) (lf 3473749) (lf 7969669054559328321544)) (node (lf 14698143899) (lf 8120901719) (lf 11543085084) (lf 8781541976481743814682)) (node (lf 1351112876781576204) (lf 9076870068535266394310) (lf 11543412780) (lf 8191327255104513048646)) (node (lf 1581216) (lf 16510632146) (lf 117655797940308) (lf 1581216))) (node (node (lf 94567664820362) (lf 16040845519) (lf 3309935) (lf 1044942874816839688)) (node (lf 10625756967207516225552) (lf 999919527894007962) (lf 1053959967663112220) (lf 7969876236634862157862)) (node (lf 16040583343) (lf 131407411765419) (lf 100063612010550) (lf 16040583343)) (node (lf 6778691653) (lf 208915397509180) (lf 983124) (lf 6778691653))) (node (node (lf 1695919) (lf 5839167571) (lf 3506557) (lf 7305793435686459179020)) (node (lf 88858040197222780681601030) (lf 53332287299617) (lf 918826689671823400) (lf 972885277557686320)) (node (lf 135802505322663) (lf 132507192090855) (lf 963875881427320896) (lf 135802505322663)) (node (lf 4765294601) (lf 3162391) (lf 128657491050586) (lf 4765294601))) (node (node (lf 1812127763) (lf 135804250415303) (lf 126452897726564) (lf 7305793441184017317910)) (node (lf 3288670217) (lf 15772442787) (lf 11275108392) (lf 7969885260326791331908)) (node (lf 4362575917) (lf 132507192074449) (lf 117661435084876) (lf 4362575917)) (node (lf 129206509461699) (lf 3522861) (lf 983140) (lf 129206509461699))))))
set_option maxRecDepth 524288 in
private def p12830 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x18721fdc39905210f2e1e583b887ef1c040f5872087e3077c0f2870e87bb07940f1873087af19140ee863e86bb0d4c1e140bf814a02fa19dc71b03da1c82193c39d07320a32191c41308a10c2e19383990645000e00181ca84cb07ec1a041d7812e067a002c005038906d612f826c829b016402682550846052602c804d04b20d4412a4143803e00740b340e18eb2075a066c05300a20dd2040c267036a0e7a017c2c303ea099200cc019061600c419c80cd005e0cec070808107ee0524206835c805f050c01783fb07e210341eb814d06b9050e0a2814307ba0d723dac44b085e0c0a3d9c3b5073d1ec60df87968f5f06f41814793815a1e4a3d6c2a10cb306fc3c144ad807200dc2564655812a067a106c20d0cb2082432a420d8416083434147a583820c0a212c42104d900ce01980370f490f7621283dc8f570bd418247a984c209ba20cc41904dd1e9e00680128f4b0d4c09247a3806600dc09247a1879609ba3bfc77f07dd1e7e3c2826c8f3b0e841dc844b0f3710bc1e38393060913a627481bd09b51ade05680608c6b08f40ec462b8c5618d407e86b68c5703e407f862a8f33099c14081b1073d1e5e17a83028f2b1e4c030803502f91e4e01b813900c11e4617c83b3073d1e1e058808a847708ec0ec4237846e1e1a1edc0a507b6020a336c1590cd91e3e17983048f1b097c14a826e8f1704e40c7478986960f0a3c3c1ad03ad10ee207843a8f0b108422f4783883610bc181839704d9171e1da8164823b171c08e4781858607ec15c477f883a09ba1f4c3e9077d1df608783428ef7034408a40cb80f6032a1f6c0af00f60fb21ecc2f706810046034820d00220f62165c2cb0dca07ac36d42cb83be079436f426585a2099415c421f86aa087a159c2b3014101ae13282c105960ae201ec06b0022083c01e475f85fe1dea18ac31506360e7a3adc1b1035e0e7a0e1c1ab03851d5611e81d6844b08941ea474f803a02dc03042e5869a0d1a065c2e501951ce60c4806088a702e422944ad85ee0d1a24dc36100c1118e0d581c488c308fc2204453827e1d3a1f9c34b068d037e1f980de889f08c412a444987020f0a223c1a50385110609f837287e70fcc2048170887f04fc0c743e38eaa0c0a053c15b01be0f8c05343df87be029a038c071005110f60d281c487c301ec12a43d980560f8219dc01707b1012600b8048826300d43ad408182620202012c1ed0ebd004e009802482170eec19d403d805600f2017c02f021507ce01881f2839700640e540e1802e0382041c015010509ce1d2827284e30e94138426f874a09ba136c3a504d910c6256849a885705fc39c430787460c1a181c3a306050c161d18304881f113c21844078892101a1eac45307a90ffe20783fe87d3103c1f4442188561082209c42b082510ce22384328873118c21c440d881a1102212c425087d102e212840a881310f420443bf88c20efa22fc45f077d117622e83be81bf005c06f40a780fe0054053425b806e096a3a0c0210e811d2603d8748840700e410140438066010a077c01f01dd03d600f80f481e7007c07940f1803e03c208ac0370229075e01081d681170074045404180660102050c0350141076601081d883ab00840ea4751835a1d4239dc01f0e751dee17e800a8ef30d341e143fd888e0ff23b9c2d705b2099415e457d80f6095a014c01b0051116e06780dc87eb04ec1ba4193832614aa1f6c23300c10f9613b857c87c30fb401e40e387c202fa024c0e30091037e09880de840b00e410243d587aa01221ecc3f501c10f461e684008003004c1e883e50001038e1ec80e288b301243b980be8823103420843ed8ef201221ebc3d700910f861f083ec88ab02340ce43cb87961082226c44f08990f761ee80488837116420d407380e61dda01fc04f00aa00fa1e6c44907990fe63aa830487df116c1df4081805e005c066808102160fbc1f8c45507f10f661ec83f08ef30f5422983d2810303340704001804a0004040415182a201221e2c07f07891d7601c8403845e01821edc3db00910f161e2804887c311241f043db87c20f6622483d8878b0f6c3ae808082a30f740a883c508051dde019803e87bf114c1ef40a7814e02023b9c77307d50f8e1f1843d07e51dd600a808087eb0fd402483c507b9037e06680de8ee7114c1ea4445803e04f406780ee87930f2422247718192067a1e5c3cb08a11dbe013809a8edb02240b3476b87520ee23b4c3b907420f1c225445780f6032a1e3c3c708ae0efa3a9c7530015108e16183c2883b113c20e44198832118c211425b826e0452129c25300a6096a3b3c3a5052e097c136476581a205f23b1c17b02fa1d8601b80d102720452147c1ad051d1d7e0f086448ebb10f41f1475b806e05f23acc05700b2002a3abc3a3060e1d561df8431089e116a3a9c0d3073d1d46010823703a91d3e11f80608e9b0b1410e41ab835206ac1cf474b86aa0f0a3a4c2e50e8f08cc12c474580b6032a16ac0d900150a3e01c823704050a26147839b05110b4e16a805d05a51d0e05782e504660b5a3a0c23103a91cfe225842f88b210ba39ec3bd0236171e1df83fd088e11722d4c2c5078516761cd80b101660592289c5130b520a642e34513853a0a8c2ce44ad8302060c289449b895a05fc24d473b81aa04dc07a4739828e046a1dcc3a10771) (ReplayFast.packedGroup 6 0x103c1c787ae88770bcc21d87d10f491dfe1d2877e8f0b08d4156476f90be1c6239dc0f50e7605e21adc6050c160d6c3044681868e0d0409d837281eb04f407a418f8166063a1f9c75f07e516a61d2878489d3083434044df8b5213a426f41d58eb60752274c1bb09d116a60df84e887eb07a432743e5818a1dba1bac3f506ea05e217dc79105f509961a6826485ff0bfc1f24215842a112208fc11f0609126e1a885a882cb02140b2436386a60e22146c363093503b61c8838d0efd022604482a90eda03b4005826703a20a32430c2c90bb1217e32481e90c8504760c1811c90bb1e1c0bd46b7869e043c1a343e583f60b9203ac0750eed02ae05580a0855b04fc35b4225855a0f92037c06f0449153e14e82a30a9d0c7615780a0861f0694187431986320c741cf485b80ba013c12c4859816e022a2afc8170abd215e0d5800a81e3033c08080f08e13040422d46498c9218f40f187088c93076c0ef864884f709fc13d839e90ab029413a808290a7027c0bd432186be0c8216bc17d016605e2061c0c305dd015616b805500c10aee0f181db0c7d015e12f829904dd015602b8055007200d415d48518f6e0e220fac1f5059a0ae239fc73f0f1d213e15384e68b430a942d0484d818a067a425c0e7020d0bde1a782f70685044e087811301b91e0e3c180bc909307a436f40b9816a02e2423c2c3057121161da808905191fee16080a08f631ec415287fa856f0adc0be482185ee20821ecc35f07b1210e08080cf02ba04f40774841846207623bac04f00ba095a09bc15d0331038e05280e30ee9035606a813701dd209639c819a8b4720942d1483f87461e741c7838d07f120f60df82a50ff60c1a190c2f7064120ee3e38361068120e610082b8880702ac01a807b080520de01b813700c10fde19f83f6906b007c00e839902cd20ce12f87a18f420ee2417c35307051df61a7877c8147060405148218696208210dc32b105d086610d83c104311e6e1d1879a90630fc4327482f86ce0e1a416c5db052e16fa2afc55f0ab120ae04c8106905308bc12a4827809a016412a481b84ce06da400c3b510010ebe1d7881a8abf0a5c2af4825819e1db240bc2a5102d20861af8342900703341c341a78072069a05cc0b902f51dce11982d885771dcc15d45c7809e200a0d3c1a700151706410859284c7013c13145a381121db42e3813d01e10dd609f837489ab05bc0b584d4849b09342e085a2904708cc12a481f903e16ae15285aa904306ec2df481f8b7e0a842f945438a860ee240ec3b7073d206e1d485d090330d3c1e14739830e1ce228cc2a5053e14622cdc2a5053e166a40bc29f0a9d1656152829f0b2920563bd81788c331a0c30c81e30cfd1f2e19a831e8f2b092c12887948b3f0eec2dc411f8f96047a131c05305b5093613082630b3d04661ad8118848f093412380609027096c0bc481187620e7c3aac2f90ea90bee17d800a901f002406e480d81ae002a2a2c56f02d615123f0c18f027e04f4185476d876a1db21eec1c10fc20f723edc2670f2104661d187db0232110c21787aa8237042408d480b87721cfc3d5443b852a06d208cc2f506fa046421d810b85ea042a3e5c3ff086d091612287ad0f95202613887d10f2d1f9615087e48b2f07042cb480787461f6a382c7d1060d082e0dd87090e0a082c330480580a60b62401c05d04a92006133839e8f1705f43c5817a8bbf0eec30445c98776177a2c0c1bb0b0116b61d683a90a6916ae15385ac8b2f097c3cf429b8b2e0a84153829a85bb1cc435882dd0e69165e2cb82a50b91165e2cb829f0b55172614b85c885370a6c2cf4543875a0ea42a147ff8036007c08343c5802a0f122efc3bd0bbd1fbe1de87ee8fcf1f9c0bc42fb87660bec1cf413982fa05ec09c81148beb0ea42fa47fd854e0c143fdc73f07711fe60c581788fef0d4c1c247e5837e1f92212c42508691fd613085c184be17023f9c0a102f91fc60e0879e84db0a840df826c8fdf09843cf47ed83821e0a3f1c18501d61f8a3f2c7e5083e09b23e4c3bb0f911f760be87dd01411f863f084348fd70ecc0b342b7856e0e7a3cfc3a50f3d1fa61d287c88fcf096c0b147c98f920fba3f2c4330f2d1f8e1d98162823b00ec08e47e1884209ca3e3c22f0f8d1f7e0c2819a8b8b1f7c15085c48fbf0a542f647858f0a09ca0dac1c103691f760c681788fb70eec17a83f88a770eac1d6853a8fb3103c3cb47d7810e0a223eac26700151f4e13887d1884210d21cec39d07320a1a058c0b101411f3e03d82588f9b0bcc1f147cb88860dea0b2c18d02c91f2620787b08f8f08e41c247c58116026a3b3c1bf0ecd1f0e0ea832887b700541ed443b88760c1205ec44b0771028e05e80a28f730a6c2cd43f782760dc200cc129003109e61d582788677090419d43f187e20fda21fc0b50f71032e05c843e815f02bc06542b3816a0aca30ec23f02760182079c0cf01e5106611f80b905ad09e612f8279053210621eec1c10f2d09e614c825f04f10ebe1d783ab0c090cee0f1861c804b0cec32580250c9d0cee1ee833a8b1716d40e0858a8f83034406e475585f6002a187c30f0ea9096e06a825a8f7f0d3417e81f906810dbe06780f486db0db402f836e8f7b098413647bb884e0b823dcc2b501411ede17383c28c3b1c040f4871a88270b0c10e440d83b6)) (q (ReplayFast.packedGroup 6 0x52441382a70846067c2328467017609841708427083609b423440058042006c00281d7003900160028638803f0074010801b033e007c00280970c71007e00f801d033e02ec038847d0482053423d847504c20a841708427083609b4240407180e2007200fc01d003e01c60648078803f007c03f82ab00e201dc07f80fd0d6901fe0b6846d003e1db203cc19f003901de00d801f0c5203e4319406f86a20f0a025c2c7078500760258483003a007c31d88350f6601bc038c2a5053e11c2037c01d003e18ec41a87b308f2050c1d3883308ed012e237848302d611b2023c11302f100f61608788805b0cd4192402980520cec15d86448053192c38581df0e35004615480c28007033c080802901de014407880030766012c00d875b0015000e067810101de00a402880f1076601e4025801b00060c44008885701320052015c077033d0056387872103b61cc2008c1010052000c02880f1062e033c077807705260ecc03c804b0036195c41b80828007033c08080ef0052014407883b300f201dc0088463008e023c00a81e100060774352400386120554031802b04ea21541f38411005a08b400183da805b0774386402b83ba1a0a00ac101005201e400a871d00360144078804b019e03bc38b830d005608ac04987148057006c080802900a203c402580cf01de1c5c0478079002a1a1c03b86ab014a004418683b302aa018c01683c50d390056080802900a203c406780ef008e01c41d98463002a079c32f4015820200a402880f1019e03bc023808f0766118c00a81e70cfd00560238101019e03bc014805101e20ecc2318077002a079c3514015802a00ac0238101019e03bc014801102aa018c05282df007a1fcc0cb80e3017e01fc1f5869f07aa01bc110843f0e4900f6080802900c6004402382df014a0054015822707aa0f4c1f580bf0202033c077802900a203c41d984630e12045c01e81970db5011e0088101005201e4031807700e2011c00a812d025e026433286e50d5a1c8c01580a5032e052c113812902a104be0968101005201e404c8718825b0404014805101e2006c02580cf01de1c5c038807700c601e40aa83b3061a00442318047025a026439986af0cd21ebc11680a5005600b41ed86a104ee1cbc21f82b3036d04b60ed8223008e0044080802900a203c400d804b019e03bc38b830d07660554031807701320f14353869b014a00b2023c0470132023c080802900a203c406780ef076601e4025868f0f5e06ac0ed86848253045c3844047811e02643444011808e0044094812f01321c8a094c0990dc90046023810100520144078801b019e03bc384807900ee01c409480cf0d32045c1d983e90d1a004438e81e70e050046097801103ce1b6a094c047011e1a2c09786748127033c08080ef0052014407883b30365020e14d826305dd011e384801b020200a402880f10096033c0778309012604a40238101005201e406780ef0106014407883b30096006c04c885703b61c42041c0990e65011e023804502aa09d404183e70822072c0d0800a8253006c080802900a203c402580cf01de1c5c09483b300f204bc09681e103ba0fa436e412d825e024c00d810100520144078804b019e03bc38b8129061a0ecc03c8053009e01c4096839f0cae20dc04c87af036606a410c817705b60892096c12f026a026436c4093825a04d409781330346210c04986d88347026433c4133825a04bc080802900f2023c0f08676825b04b4047867a825b04b404c808f02660404014807903c21a42099c69510861bea094c1010052014407882f7034604a4099812f01321b32094c2050252026436b420581321bc20d1c10100520144078830d019e03bc1d9830900f2014c025801b034608140478673025219ea102c135026604bc33888430d91068e023804502aa09d404183e70822072c0d081a303c2195c102872902661b4a34cc6990dce04cc3654699825204bc36843c58b3a0e7a016c02d078906ce01c839f03661eba2cec0350b3a195c050401180221bf2331c2990b79089637286df0dda1ba4375869904120892071c19701c5004600a86e30cc61c54355812f04560294008414b8e320de437241418282052c293483b87460e942d748379002002a346c03909d2002a32bc39f094b09a4005448989121294250816d095d12960b4816f09491226244848f02d6122a274c1b30f21083610684e90cae083c34644f185320a8c27847178766033c18f82f900150886111822704421c5a3f9c1e10dcd134e28284d3028e135a30ec3bd0f9908e635b82390ef917be063807c8baf09441c245138a2617bc2eb82950b75160e01b861c8aeb15d40df85828cdf066c0cf80c50559005e00a80170cdd03be014805101dd1ebe00d800a8f4f0bf4100834887d3033c00f803710ad028e1f480a2823f05fc0a0811e843b1ddc10e478585e61eba03bc0770051080e11c82028ef714ac0b684d880cb01943d3476f8c16141c0a5857280f701ec3c246ff869620ea324c355084507d616081f487ef08e41fb4641803e20da1ecc34b07b10cfe16087f2803308b400c431d858a0bc205ac0b5063904ee09d833f0ef518ee1cd81668c7318e40f2c64903ca07840ee863a8c731bfc31c81eb03ce190231cc6fd03da18e237fc76f0dfd1e0e0e082a30f051f461d083ef0ed2) (ReplayFast.packedGroup 6 0x54c1e8801281ab056c297405780ae067420040578ee2045c22b82ab029e067409b80db01ae03dc0c881890f8a022c039869308ea0f3c204817502e2015c06a413781b603dc0c8815502e210241e784750eee01cc1f28137020d007600e81da833b11fc1d2416789ea13ac3d684fa829f1dc423c814f033a0cd4022414f822e11e423d8117066a11e422b81df0766064422d82e102ce053c32741df88aa11e408b833508f608b40e381df090f166c304447b86da0cd422b873706b60ebc1dc844b0836077c0dc82730b71115623c8335008a026c06c847b07da115223dc479066a0ecc0ea846310621dc414d4411901e07121d2c1170ba616dc1d285f6880f11140cd41df8e1e193c41881e910821cc20aec6bf03be1b0a08bc11702ba10060c880030ee20a6c15586c50dde03e401580db0802101c04a8198880f1b143b08859082210160ad86928803000c0c881550822023c3b0816087bf0414015425f8ee2066415583ec82bb11fc12f415982e2037c202861707be18820a7c1550ec2057436280fd0821045e12f819108fe120406080c501920a6c155804501ee015c06b80db0eee11d41e7840902e20554045869301ab056c0ac86c501ea1be2022c0c905560a6c32780c103221bbc07f804501aa022c349845b0f8211ea06ac19102aa116c3e08410808b1bbc03680ff0322045c02280d50d8a04ac0a78401080e05c40ad808d0d25011603680ff032205540b8808d080e102c3498401000201140a74483834a0092240c479033206141f6447f865a015c19a447d8d2611ee362815b082111e63b882aa84bf1dc412f85f288ef075419244758c9e0194335419d87da0672239c31303ab07543ad875888e30c4c3ad41db8c4e188c0ed8624803b00740f481e30d75007600e86c0867318b432883390c8d11be08380f503350fc60f481df0d0d003e007866087af0fc41eb43798e6e1bbc1bc873088cb11942f8425f8b7e176c2ff825f0fc911b63e7819e88cb21842f044578b8a1ee42d343a5837e1c143b3420f874a117421981bf06060e5c3cf42098412083c33343ad8a8a0eb42a083ad0742115c3e4853888af0eb4167852b0302036c244439187221da2167c2cf08c90eb60b5856f02d615a42ad83ad0f610a7e14f84b2880705f416b80a086bb0b041ae411b823605e206ac44501aa05e21f9c5b30f0a15da1f3c18102fe125a167c18102fe124a151c49b089902ee15180ba80230b3c008438b874220ea044c3b1011103b61c580ec825304c4094405788ce1f8c2128427084a100c06d846f0772112c20d80571016115a02bc3f307ce015c0c1852088af106c22b846d0306196428e446f87560eb42858183094511b62918183098d11ae40b846982fe1462233c0db07d2100a232c4a10306142222bc4b700ae12fa229c50f030612a2226c44d094e060c286444d82fe060424a43e987d212c40c185168807036c20142a7836e0e6c19240bf86ca02ac1538387044207f405f82b8851b071c2cf828d037e184221cc1bf0a5910b6403859a8807100c09880d70766052c0a88223027110a63ed80588807109429d8403084f0a7c2d04425826209da208c6d501be1b12201c83f051a1da21f9c51b030612d21f6c7c5016e026a1f3c4b500ae12f21b8c23506e10bee3d480570b85027e04f82fa857b027c15e436f86de041a1d4c0a10ec500ee24684d1007613821c8c391075a0ea42d685310fe214f2188c31107ce12aa1edc3db091605fc24343e983020fa21f5c4d50ef50fa60bf849e831f20540c7876285ef0a9c0cd82f707110f9e0c18510816705e43b180b30fc10f6e0c18181099d062602d818910290f5614f82a50b310f4e152855285db213408042eb85da025c17543c5828e1cf214ec4f105390eee128824b0e9d0e3e248818109b10dae042818d02c10d8e2a7855d0532154219dc5c708ad0106020812480f720bc1b1807b03350c5e127824900c10c460bf818109310c360e085a885bf0b7c10e42fb84420afa17bc07b033d0b8622d816285bf013c402429d89ca0a7427342d5810a058215dc18b031a0182156c35d10250a9e1e083828543031c097428d877617e213bc0d704eb068c0a6426d84021ada130c2010681091e0e381b6845b0b143a5422786d20dac030410b885a10e4085422580a21d1208fc03b023d00160028582844700142ce4221800a1292102c005106d072e002868c8367001433741a9800a1d4a03dc00500f5069e00283f28113001404441a3800a1f520a8c0050ea9053600288108297001417d4149800a0a320a1c0050eb904d60028856826700140d3412f800a0ab202ac00500a904b60028402825300144124101800a1ce2078c005048d03be002879481c700143c940bf800a0fb205ec00508a5024e00282d480c30014030400b800a002a041c1c10126020a05dc1c10f06024e1c78391084a0c0a041c7ed017901fe00284a51072002a03cc3930f6a1daa03bc0050ebd01c613482b880b30014406404d800a035c40682fd0cad00861a68412803f0b0c3bc401d83be1af200dc38d072a1e82002c01d0ee211f400d801d000a090400f848108ea0a840cf865901761eea00fc7ff08fa00741208059009a09640cf832b01760a9c1708429089a109c20d876b077211fc239839104d9006e00e80050482007c235807108fa))) (q (q (ReplayFast.packedGroup 6 0x23c40f81c7002a1cc438786c5046e08242028034826f02641558137005103d601c832c81bf0e4c18185fe8077147c2de85a5078a156a01cc13100b20be413b800701b600240e3825305560a6c01c8269009600ec001802701be1d4418a81cf06f205c41d685df01e905c613487a7068204441e082bd00c1037e17c82a7061608041fb80b2809704142398638807304c413b829b0556094c0e3800700b20be400480db022e012c16382d3078602b4082800308ee00e418d837908ca1cd2056c0df015a0fb20b3c32d06b60db4389415d87de1f640ae415f87460fbc4038757081e06fc1f9415382a6055c3ab415d8b6e16342cb85d282b306ec0df858482af06f40df857882a71f44107857a81830304294408386221134041814f87ce114a00dc79d003504f60c1817f095d006e00d85b0825b0b6c177412980ee0d7c40e407b80f6200a092c779031d02fe05f8636823b0e8c1fc411781421e2a080c7f50efd012e1ab804a81f7096c08340f58a2616ec2fd859101ea0c32079c0f301eb149c0c184ca81e7181c40385fa815702ac058809a81c3070430e40df82f61e1c055809a80cb0ee4225842f08360c1c03240c18bc6164c06084cc81bb18242c985bf07ba17fa067c7a708c201fa062c1f905c903061de811c814f180c3c785fc80df177416485d080cb09cc2d840478be6178c16485da800f195400340458182029a016c26701020e7c10c82fd06ad001e3b887df008a03141a8806f02620bdc0038331008a001c06d802d046e03140cd819f026201940398219049e092408040078262001c0628045033e025c04683510846066c21284450762011c145827504ba034441080cf103e045a067c50309de13e43f284fe808b00b4067804501f60ccc21e81d7014d033e0988007005a074c21e846d04ee0744049833501ba034c13d80a6805b0314003802d06a2108c0cf819b01ea011e1a884190e860e12016c131005a033c19980e1008e071406f4047873203cc199880f0c56011c09281290a86112c21781670f5613fa094c2a5109d049628284ed09ee13f41ad824481c304c401680cf0666118c06fc1d70151033e09880fb005b001c0168425080e037c1b281b2805b001c1d8812904ea034c067802c818b001c09280c501c204b42d140e1800e0ed43ad80d70fc60382062c007024a0ed40628253038600a40628335024a001c1da80c504a61f8c19681c3005104de13d81b1001503f607e8290825f071c0144125818a04940968253038e0cb41b78107027a066404b80a6825b0494094c425000d04960628253066a067c04b802481fb024414340fb81ae0cb423740f5811a025c14440df8762054419440c5833e03140cd80ad000e04c41768097011a032406f81d3047a07341c380590661037e1448327047e0b4437f87f70751032622788230511006600c80c903d607b436e40c98c62079c3174019803218ca060c483038902fe37b81e90de900960128447014d02a61eb8830808f1df402382390881029e01d80a703d6079c32540a78c7e07b4385407b86962142036c3810f6d01961a883c304260e24187838480af18cc37581e30dc90116118846c80771c3c1fa873080730a9c19e830a8057056c009c61907e2103430d40078caa001a006c03903f20162003c007001a004c0cf80c1109a1dc41a5813100b2052403b83850f7e1bfc1f04013800e035c00680130ee2041c155829b026e097c09880c5018201640cd82fd027a03d40308227039e07fc18f87bf0736091a009c00701ae00343b8832d0556004c0cf80c5018211cc0988059044e1efc0e386388027001c3b8832d001a094c42d834d033e12b40628059044e1efa007c40b082d001e015803b001e00341a5819f018a030400980410292001c06e400f801a00ec3c4819f018a0324198834b06be0f64007838480831f04019403b866a01142404035887214ba019c343068a00e403b401990921baa006c65500ae003400c87710336067c06b8097020e0a6c019846f02be075423188308067066c083813d033e030406b884d01b604c402c8061017e1d8a00cc19b00ae00340cf80970192023400987610536064422d862b08f9004e019807a801f0844414400d87be015c007819f011a213406d877703361d8408180d70ee20aac14d832b06ee06440098035015601640c2812903fa0edc23181d501f618e4006837f046618cc30f86430c8e1944316864d01520062009c00f01b61d8a007c77105560a6c02b819b033e03140c8808d01be045c02080730ec210440078129030e004c31c81e50ea2086426f863d00ca1afa009c37706fe04b4118824901f6003419c803b0c29003e02b877105560a6c0cd819f01be0104208876100e6023408b8191001e18e43a8821909be1a6c3678685014e1afa007c11706ee003c42084710e81003e07d800d0c3e056c0ac400d859604ac009800d001d01060cf80c50182066c3b8803301b20d4c02080930662017c1b287c705f211cc3fb806d0651037e0c2844480cb086407e806502b6083427184db04f21372032c0fd01be05c420483cf00ca196c0f4865c80cf019c22c4117822e03e407e8632822f18a407f86b481f7057431440e381c6056c0ab867c81c719b435c406d87320e6c18b844f048d01061a9803301c604bc0928041042a1fda009c06d01f6) (ReplayFast.packedGroup 6 0x1de41d68763031e014402d81270eee045c10c806b057202bc3c382e3000a210400e8309063220b439b872d0d261b1433586b10dde00c411580a502b601a4024401782620164009875b035e005400880db000e005c3df818f00b6045c03382c305020ae200bc0130262016411e801701721e6416c40178262016400981af002a0044423800701b60054008813100b2004c0d2875b0636005c10c8241047a0e9c0e4811700b60dcc1bf836f0046207c01485bf003206fc2ff40178eee00fc066801f022d004e00a8011026201640038013058a126c00b802d022e022c13482b903ea00e40258061000a1efc00383ad0262016402783b7065a0d6c0d587270e6e0774389404f800e036c074830b020a026c057882d01e615cc294814700ad0016065800502f1012e01380c7013500e60088013058a00540988059000e00b408b82690572036c14982e30ef20eb40c785df00a21ddc10c81b9007100b6003801300220b1406d805b0249005e154806b005a045a009c015002204c402c800901b6001c009806700b6013c02e80b9007e027c02a818f0f7e02b40828003012a023c17e81310536012c1cd812904b20b7400b404b85360e2c1928735008e012c3b5844b0c260fa41e34067822e0b0c13482b905b2017c11f87bf031d015600982aa809701bc2f44021907e16c2009c13100b2005400880db000e004c1cc881b0372008404c8027011e00b4144878b022e02d401780550056207c1d685df007316fc1f485a8805704440624021800e036c09880590022004c00481a3002a00ac016811705860ae4141809b044a01cc0578021031d00b605c87d6805700540988059000e036c00880130732206c0dc83a70012068c149827d0056211c08b402b800e04c402c8009002a036c04f8065003316fc1f487ef0bc50056008813100b2036c003800d03ee063c02d8116802704c400481a3035603f41cf80b905fa1e2c0c780b500a20f0c3bb83510e8e00b2008c01901b604c402c8007002606b43ad801d002a004401583b707b21d8c0c7805b0ff60eb42e085df0716019c2af84870152117421987970b960a5c2d7402b82620ec4035811700b6063c0d38109071601b406082a5029e00ac1de85a480570a9422e8433019205ac1e9878f0aa900a60f783230771004600c8013003a005409880590eb606bc0d681b101b6001c00883b7062a0c640e78107004e025412b802b022e05c41d685df00e2071c014837902a617ea008c06b022e1dd400840158032004c00e813100b21d6c0d78099002a0c64083402988620c44226808302ae04da00dc01b0ed1007609880590eb606b400381050626005419683b7005200440358116802b0aa41db4013838e0064098805901b6001c00a80130072012c00e8095011e01e4036807180e2157a054c46902fe021e0c0849c80e3071c21385c10d52065c370406d838e01c403640678f120eb406e40178e5a005c35886930e421b14377866b006208a4052812b032e019a03cc3270512206c05c843f0f1501c6151814f03761c3a036c1c7017d007609880590012036c00a8013003a012e0038175061603a41c1834b031d00e60098019002a04c402c800901b6001c04c812f05ce1e2407d882b01661cea009c019002a071c06d8007065604140818013005218e2015c0b9018500a622482c105d2045c04d80b7010e2172009c1c7052602440368012802b071c00c802b0262016400480db000e00a40548027002a1dd412b878b022e08bc11987fb00e1005600a80f50e1607843804029813200a417387b70eea0b8c1ab807f022d00ae0818105038e006406d813100b20024003832d04ee0be4015804b0eea1e2c08b87c50ff609a406387490afa0ae402f81428057071c00482930122037c0db802b0f6e1dd41ab8201022d00ae0e380390056035416785a9072a01e206fc1c704ba088408b8775007201e6137841f086600ac06a82cf0f3e0e3400d80de8073071c0a7802b0a6620fc29b40258d66065c3794019800e009406d80430262016400481830e76006401c82370eb60e9c1db827f020e01e4071881f038e082c22681590726183c2c085930ffa161a0acc38b078e16a422581590ed615d2071c1c7029e207c05f40c98a5a14cc3c28534817f184c38783910b8100e600c81c70072026403c881f002901e60478027013200940c1813101b6001c2e380c904aa045c1db805f009a063a01cc0190262016400480250306007639d8106803304c402c8009004a060c39d81c7000e036c082801d036208dc0d7875b076e09fc14282810136089419d818f00320d2c1a383c3058e0afc0bb881f01c6064c05f401d838e007431c84490676171c163878b0f8a0ac4157839d10350076004873b038e0a4c04882ab034601e4009c039003a004c06a815b04e6107c210843308a2150c183853e8073071c0a7803880f311242e382c70f160ac415783fb103500e600e80130072056c29685330a6a14dc03c87d0830704c402c80db000e09dc19582ab02ea060c0d681cf07b2063c02882550435060e185838700060cec2e387c482eb0d7c1b3818e826f090c38540f583ce077438d402b8056007206ac01d002606fc0dd80d480730074009815b0a5a06f4299402584a6009201ac201036d00960988059001200e439d80db008603d40e38137004a)) (q (ReplayFast.packedGroup 6 0x1e8c03b8093100200041e18045003e009a022c077012609b4163401d8b920074022841f079610cc1d587ab0ba9007640b8595090e0bd43d5811d086a0604210801d053d013e27483d8809b155c0b784ea804b205c0b78024804f009c023c3ab0ac205bc2794027804e0ee4225841b008b0bec2ad816f09dd010e02f813f0f8500b6016858e8073001c01c403b8e7e1daa01cc00107d500d62b28181098900760df801c806712ec0c0855a802b0054201402f8002168a016c5ed017616e2013c36302de0a72009c1fb04ca1a04009823504390096000802389de0a64279401d854a1ef200dc1690ae5001600284d2802f08840a54005828215c40a08004802b0004089401182161eaa007c54b0ada07c42b14005828a1452000c00700360004098800501b60ecc07587eb01ae10a402c814b02a202340e580910eb6011401c83d9065200fc1c5803106b20da401d845d0792003c14d81010b7d003e177824106f6182a006c559030212e2000c131000a035c000820503460ed406d80150036001c006803906020b0c017875b06ea0f0c1a8835b00461db44228103012e0092006c005009e000606d8001002a0d4424d80d70262003401c802d0586088402c81f7002d00360028001002a126c06b813100b21efc1b0800d00a6088416c8780801b000400a813100b21efc1b081a1000a003424d829b066e0554103801b01ee0b4c02382ab03b21cac38f822903e6003c0b940018036036c00380310022177c3b1809d000200740114001800a035c06d8011007200540988221005a006c1ad836d02aa07d4019818b057603c4063800101220c72000c0c7004e018c07b832d0d661a5c3298173014a102c0004033800a036c008881502f2039c0b0808f065a03ea008c01b01b604c400a8007069a016400682fd0f7e1a0400982350eee104c10c81b9002100ae0878402803b0e2c22f83ef0842103c01a801d01461e3c2f3401d897213043c684c2802b006c003813101b6035c00e8221000a00541da820500560c043ad884505261704018838b0bbe16a4028402b800a013c00ac02b01b60054098801d00b2001402980d70442010c160804d038e00ca026c01b002a071c2e08166802b0054015c01b0bb617fc2c985bf0c0a10ec2f940158262035c00e82c100b20804026807f038e08ec00a401d81b6035c01c801d009e001200ec0d701b600e42018111021204c400d800700560f040e382c7000a00fc00e805900aa015c0c680ef070a0d84150812c80af05ec05880ab0006058202ac2fd07820b9c048838506c218d409d81b7002a18ec0b28641020601ea015c4030212035c06d80390036001c01f8789003b0e2c2e08031003a00ac22e860b0a4a0ff42154051805616ba008c03f00620042022c131044100de1d183e2806b172c2d7878d0bc900ae22f845d084210cc181839705e609c42da40298b9e16d414a85e6803b0e2c00e40238ae2159c014856a80430bcc011401d8ace00742ac401b81b6001c010801b0656119c00283b301d60c8200dc021000a00ac09880d7001600b400d83b501021f9c09a818b007200d41618351062e085a01ac02b000a006c1da813101ae002c3ad81a3000e1db4422810305260a341f4876902be17d200dc02b01ae00b4098800b0042006c1a8849b00720b0c0fb8221002f005c15c401b800a008401580d7005a1d8c098800b000e00e40218221038e006c3fd803380661124128824b057601841568161011e212a019c7630ff60bac11d82b5059a06dc1ba8399070e1f9c08285ef0575006e1d7829b00660c4400d40338772112c20d842f10161e3c2e68589036a16ca015c033000a013c1d78021066e04c402c849b001a0bf43df802b06c200d41b5831700c2009c31a829b055601940dc8638806b068410380f70206000c31a829b05561cb4390822903e610541e6847500ea0112019c005009e001402180d700420144098805906d601dc0198149004e041c1bf8635038e01f43c48035018e0b1a019c07706d60d2c01b803306820444099828f03fe018401385d7020e0aac16384490c71014600280d70042040c001805106c204c403b805906961e241c48635038e00d416387b704a202ac15d817a806b088401a4053831a214a028c0210696040c1c1404f8eda04c40728077040900ee13182db017a0b5201bc033006e01dc130800a80430084002803b01d61db4213403b8076008414980050262016406b80390442013c1da875b1089013e01d8021000e11ac21683d480770014010813101ae001c02c82fd040a013c3ee810900760d3400687bf0d02004c11a87770e9a0a6a01dc46b07420f5401d82990ba215fc07085c2809f001c01080050262035c02c82fd040a11ac09880d7000e0084002805905fa081440b85ab05820e8402883ef077e103c1ff8519009e029a028c39307aa1464182843707fe013c33185d8809f04c40a3842b02360424067404b8a9207042aa4021800e0fa400d80ed004101262b684c90032028c2f5403f877a178a018c13d0062145201cc139005a0282018c13d010d00b602d811505ad00a62b681190a29008e0e087d30f4900762b5854b03821f3200cc56d0302132200bc77305bd00561cd8399036d004e028805306e500463ab85fe800b001c07b813101b601640088015002606940d78017058a) (q (ReplayFast.packedGroup 5 0x162a380038fbe000400184ff000a05bc2b440058bfe000e0198015000602240174003802a007400183b30016024c00482f9002e00fc003800506a6013c24d8791080605941118109021a05ec077838506b200340088018801b0e8c009400580020054001800b000e00740498009002e0ecc0068025035613a419a85c1000a1b843838195001d00360498009002e0ecc1628403035613a4090821e8017000c1d9801500020074407800d0046002c3f5816301a6034404680850122007c1dd833f05e1007e1d980428027170401b815d05ea121a006c80f000e00c41d98023001606a400687eb0122021404680d10eca1fe415980f105dd00360e18005866a17040164003802a007400380050026000c1ae824d045a177c2e08027004220240064003803a0004003800500260db41ad832f003e00a4001865301fe00d2014c36d06b61b1c07c8034802700940494005800e0054000801d101e002c06980050052177c24d8031004d00163e0880f000a0d2c01e849b034e080c020400580620cbc002860d00560b141a68013080500ae3ab811d05e6162a010c5b70c0200842c6401f8bbe007c28087e909d900a619780050069005600a8007003a024c0128609100e15cc0c084cc804b0bf4015401f89ae06042474015804a00044078007003a00c400a83a3100e007c00580d10eca208404e8044803f00740008007101e00c400580d10a52141c20180290726177c2b984cd023e0bfc2c94015802a00940498267029a00ba00ac001003e036401d83b30126005c0a880150806072c09a875b0246048408683c3058e08641b887ca8077007c0038001003a0cbc049876f006a01dc015c26d005500d61b68034803f001c000801d074600c4002880f00760ecc3e08151100e06a4135817d056e027400f80458bbe012200fc0310f36110c1a48359003d00ee0008007003a0014018832f0c1a04741798604806b0d6c3794029874604741f7839705e610742da802904dd009e3ab811d05e6009a019c01d090900b63088756804f06f42ba401f86fa182a00ec007003e0074012c76d0047000422d401f805a008c40b801d0772007c2254023800200940b78022804b0074000816f07b620fa00fc83f0cb2053a00ec131000e0364019802d003e00740008027004900b60008046804b0094405883d0099009e1628818803b001c06c8033000200b400e8017004d00b606c8033004e005c00a402780020ebc01283b9089610bc18384df007605bc025401f800e007c1aa834f0059007e06c80010f4600cc00f8649004d00ce13a802e803f007c016c001005a201c0198035071e02ec0b7854c803f) (ReplayFast.packedGroup 0 0xc0008507000e00140b6801a800b0014001c0030071)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12830 : (runProg 6 (evenMask 217) (s12830,get4 s12830 0) p12830).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h88 h90 h93 h94 h100 h114 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s12830 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1914,Z3547,(R Z5864 u124 124)⟩,⟨(R Z514 u12 12),Z2232,(R (R Z4686 u114 114) u124 124),Z7266⟩,⟨(R u82 Z999 82),(R Z2556 u114 114),(R Z5188 u124 124),(R Z7801 u52 52)⟩,⟨(R u62 Z1516 62),Z2916,(R (R Z5737 u63 63) u127 127),(R u62 Z1516 62)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1981 7),Z3713,Z6767⟩,⟨(R (R Z647 u73 73) u78 78),(R u36 Z2253 36),(R Z4953 u78 78),Z7388⟩,⟨(R u82 Z1108 82),Z2661,(R Z5279 u114 114),(R Z7828 u52 52)⟩,⟨Z1659,(R u62 (R u57 Z2966 57) 62),(R (R (R Z5760 u63 63) u106 106) u127 127),Z1659⟩⟩,⟨⟨(R (R Z295 u66 66) u78 78),Z2030,Z3825,Z6864⟩,⟨(R u76 Z790 76),(R u126 Z2377 126),(R (R Z5027 u78 78) u124 124),Z7613⟩,⟨Z1193,(R Z2766 u125 125),(R (R (R Z5498 u63 63) u114 114) u127 127),Z1193⟩,⟨Z1729,(R u126 Z3207 126),(R Z5794 u124 124),Z1729⟩⟩,⟨⟨(R u71 Z333 71),(R u57 Z2089 57),Z3879,Z7012⟩,⟨Z940,(R (R Z2480 u46 46) u64 64),Z5144,(R (R Z7710 u52 52) u88 88)⟩,⟨(R (R Z1388 u89 89) u92 92),Z2854,(R (R Z5624 u63 63) u127 127),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u36 Z1823 36),Z3425,(R (R Z5836 u63 63) u127 127),(R u36 Z1823 36)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1925,Z3585,(R (R (R Z5871 u63 63) u124 124) u127 127)⟩,⟨(R u76 Z529 76),Z2237,(R Z4906 u78 78),Z7274⟩,⟨Z1023,Z2613,Z5209,Z7808⟩,⟨(R u93 Z1582 93),(R (R Z2930 u88 88) u128 128),Z5743,(R u93 Z1582 93)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),(R u7 Z1990 7),Z3760,Z6814⟩,⟨(R u7 Z723 7),(R u76 Z2275 76),(R (R Z4981 u78 78) u106 106),(R Z7466 u52 52)⟩,⟨(R u7 Z1132 7),Z2665,(R (R (R Z5312 u63 63) u124 124) u127 127),Z7836⟩,⟨(R u65 Z1694 65),(R u57 Z3020 57),(R Z5771 u106 106),(R u65 Z1694 65)⟩⟩,⟨⟨(R u7 Z317 7),Z2059,Z3854,Z6874⟩,⟨(R u76 Z803 76),Z2402,(R (R Z5052 u78 78) u124 124),(R Z7634 u88 88)⟩,⟨Z1198,(R Z2771 u125 125),Z5603,Z1198⟩,⟨Z1765,Z3335,(R Z5800 u124 124),Z1765⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z2126 121),(R Z4166 u114 114),Z7027⟩,⟨Z950,Z2495,(R (R Z5151 u106 106) u114 114),(R Z7719 u88 88)⟩,⟨(R u28 Z1399 28),Z2863,(R (R (R Z5642 u63 63) u114 114) u127 127),(R u28 Z1399 28)⟩,⟨(R u36 Z1831 36),Z3458,(R (R Z5846 u63 63) u127 127),(R u36 Z1831 36)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1952,Z3651,(R Z6623 u52 52)⟩,⟨(R u76 (R u74 Z576 74) 76),Z2241,(R (R (R Z4920 u63 63) u78 78) u127 127),Z7286⟩,⟨(R u93 Z1064 93),Z2646,(R Z5241 u114 114),Z7814⟩,⟨Z1606,(R u57 Z2940 57),(R Z5750 u124 124),Z1606⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u71 Z2010 71),Z3778,(R Z6834 u88 88)⟩,⟨(R u71 Z742 71),Z2330,(R (R (R Z4990 u63 63) u78 78) u127 127),(R Z7484 u52 52)⟩,⟨(R u7 Z1141 7),(R (R (R Z2716 u100 100) u114 114) u124 124),Z5459,(R Z7844 u52 52)⟩,⟨(R u65 Z1701 65),(R u121 Z3058 121),(R (R (R (R Z5778 u63 63) u106 106) u114 114) u127 127),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z321 71),Z2076,Z3863,Z6880⟩,⟨(R u82 (R u65 Z843 65) 82),Z2438,Z5069,Z7672⟩,⟨Z1206,(R u126 Z2812 126),(R Z5610 u106 106),Z1206⟩,⟨Z1805,Z3357,(R (R Z5810 u63 63) u127 127),Z1805⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z2161 u10 10) u46 46),(R Z4554 u106 106),(R Z7227 u88 88)⟩,⟨Z966,(R Z2506 u128 128),Z5158,(R Z7729 u88 88)⟩,⟨(R u28 (R (R Z1415 u12 12) u26 26) 28),(R Z2875 u127 127),(R Z5650 u124 124),(R u28 (R (R Z1415 u12 12) u26 26) 28)⟩,⟨Z1879,Z3501,(R (R Z5851 u63 63) u127 127),Z1879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1972,Z3707,Z6756⟩,⟨(R u76 (R u74 Z587 74) 76),Z2245,(R (R Z4931 u78 78) u114 114),(R Z7349 u88 88)⟩,⟨Z1078,Z2655,(R Z5268 u106 106),Z7823⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R u121 Z2955 121),(R (R Z5755 u106 106) u114 114),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u71 Z2019 71),Z3801,Z6856⟩,⟨(R u71 Z751 71),(R Z2342 u125 125),(R (R (R Z5019 u78 78) u106 106) u124 124),Z7601⟩,⟨(R u71 Z1169 71),Z2735,(R (R (R Z5472 u63 63) u106 106) u127 127),(R u71 Z1169 71)⟩,⟨Z1712,(R (R Z3092 u52 52) u64 64),(R (R (R Z5785 u63 63) u106 106) u127 127),Z1712⟩⟩,⟨⟨(R u71 Z329 71),(R Z2081 u100 100),Z3875,Z6912⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z2452 u127 127),(R (R Z5126 u63 63) u127 127),(R Z7701 u88 88)⟩,⟨(R u28 Z1347 28),Z2825,(R (R Z5615 u106 106) u124 124),(R u28 Z1347 28)⟩,⟨(R Z1816 u100 100),Z3385,(R (R Z5815 u63 63) u127 127),(R Z1816 u100 100)⟩⟩,⟨⟨(R u71 Z367 71),Z2213,(R (R Z4618 u63 63) u127 127),(R Z7244 u88 88)⟩,⟨(R u28 Z975 28),(R u121 Z2547 121),(R (R Z5177 u63 63) u127 127),(R Z7792 u52 52)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z2888,(R (R Z5715 u106 106) u124 124),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z1903,Z3519,(R (R (R Z5859 u63 63) u114 114) u127 127),Z1903⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1919,Z3550,(R (R Z5867 u63 63) u127 127)⟩,⟨(R Z518 u12 12),Z2234,(R (R (R Z4730 u63 63) u124 124) u127 127),Z7267⟩,⟨(R u82 Z1000 82),(R (R Z2581 u52 52) u54 54),(R (R Z5189 u63 63) u127 127),Z7802⟩,⟨(R u62 Z1520 62),(R (R Z2926 u88 88) u128 128),(R Z5738 u114 114),(R u62 Z1520 62)⟩⟩,⟨⟨Z141,(R u7 Z1984 7),Z3716,Z6810⟩,⟨(R (R Z675 u10 10) u46 46),Z2254,(R Z4957 u78 78),Z7461⟩,⟨(R u82 Z1109 82),Z2662,(R Z5299 u114 114),Z7829⟩,⟨(R u1 Z1672 1),(R u62 (R u57 Z2970 57) 62),(R (R Z5766 u106 106) u124 124),(R u1 Z1672 1)⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),(R u36 Z2042 36),Z3827,Z6865⟩,⟨(R u76 Z791 76),(R u126 Z2382 126),(R (R Z5040 u78 78) u124 124),Z7614⟩,⟨Z1194,(R Z2767 u125 125),(R (R Z5502 u63 63) u127 127),Z1194⟩,⟨(R (R (R Z1760 u66 66) u100 100) u106 106),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R Z5795 u63 63) u127 127),(R (R (R Z1760 u66 66) u100 100) u106 106)⟩⟩,⟨⟨Z334,(R u57 Z2095 57),Z3881,Z7017⟩,⟨Z942,Z2485,(R Z5146 u124 124),(R Z7713 u88 88)⟩,⟨(R (R Z1389 u89 89) u92 92),Z2855,(R Z5630 u124 124),(R (R Z1389 u89 89) u92 92)⟩,⟨(R u36 Z1825 36),Z3427,(R (R (R Z5837 u63 63) u124 124) u127 127),(R u36 Z1825 36)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z1928,Z3586,(R (R (R Z5872 u63 63) u124 124) u127 127)⟩,⟨(R Z545 u73 73),Z2238,(R Z4908 u78 78),Z7277⟩,⟨Z1046,Z2632,Z5213,(R Z7810 u52 52)⟩,⟨(R u93 Z1590 93),(R u57 Z2933 57),(R Z5745 u124 124),(R u93 Z1590 93)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u7 Z1993 7),Z3763,(R Z6816 u52 52)⟩,⟨(R u71 Z733 71),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z4985 u78 78) u114 114),Z7469⟩,⟨(R u7 Z1135 7),Z2699,(R (R Z5442 u63 63) u127 127),Z7837⟩,⟨(R u65 Z1695 65),(R u57 Z3021 57),(R (R Z5772 u106 106) u124 124),(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z318 71),Z2064,Z3859,(R Z6876 u52 52)⟩,⟨(R Z808 u78 78),Z2428,(R (R Z5054 u78 78) u124 124),(R Z7636 u88 88)⟩,⟨Z1200,(R u126 Z2800 126),(R Z5606 u124 124),Z1200⟩,⟨Z1791,Z3337,(R (R Z5805 u114 114) u124 124),Z1791⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2131 u73 73) u106 106),(R Z4182 u124 124),(R Z7032 u52 52)⟩,⟨Z952,(R Z2501 u128 128),(R Z5153 u106 106),(R Z7723 u88 88)⟩,⟨(R u28 Z1401 28),Z2864,(R Z5645 u124 124),(R u28 Z1401 28)⟩,⟨(R u36 Z1833 36),Z3469,(R Z5848 u124 124),(R u36 Z1833 36)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1961,Z3658,(R Z6695 u52 52)⟩,⟨(R u76 Z581 76),Z2242,(R Z4922 u78 78),(R Z7288 u52 52)⟩,⟨(R u93 Z1067 93),Z2647,Z5244,(R Z7817 u52 52)⟩,⟨(R u28 Z1611 28),(R u57 Z2942 57),(R (R (R Z5752 u63 63) u124 124) u127 127),(R u28 Z1611 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u71 Z2012 71),Z3780,(R Z6835 u88 88)⟩,⟨(R u71 Z745 71),Z2334,(R (R Z5012 u78 78) u106 106),(R Z7488 u52 52)⟩,⟨(R u7 Z1145 7),(R (R Z2717 u100 100) u124 124),(R (R Z5467 u106 106) u114 114),Z7845⟩,⟨(R u65 Z1703 65),(R u121 Z3059 121),(R Z5779 u106 106),(R u65 Z1703 65)⟩⟩,⟨⟨(R u71 Z322 71),(R Z2077 u100 100),Z3866,(R Z6883 u52 52)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z2448 u127 127),(R Z5071 u124 124),Z7673⟩,⟨Z1207,(R u126 Z2813 126),(R (R Z5611 u106 106) u114 114),Z1207⟩,⟨Z1808,Z3372,(R Z5812 u124 124),Z1808⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2162 u10 10) u46 46),(R Z4570 u106 106),Z7237⟩,⟨Z967,(R u57 Z2509 57),(R (R Z5164 u63 63) u127 127),(R (R Z7732 u52 52) u88 88)⟩,⟨(R u28 (R (R Z1418 u12 12) u26 26) 28),(R Z2876 u127 127),(R (R (R Z5652 u63 63) u124 124) u127 127),(R u28 (R (R Z1418 u12 12) u26 26) 28)⟩,⟨Z1894,Z3503,(R (R (R Z5852 u63 63) u124 124) u127 127),Z1894⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1973,Z3708,Z6757⟩,⟨(R (R u76 Z597 76) u92 92),(R u36 Z2247 36),(R Z4934 u78 78),Z7373⟩,⟨(R (R Z1098 u18 18) u54 54),Z2656,(R (R Z5271 u106 106) u114 114),(R Z7825 u52 52)⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R u121 Z2956 121),(R Z5757 u106 106),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩⟩,⟨⟨Z267,(R u71 Z2021 71),Z3805,Z6858⟩,⟨Z758,(R Z2345 u125 125),(R (R (R (R Z5020 u63 63) u78 78) u106 106) u127 127),Z7605⟩,⟨(R u71 Z1171 71),(R Z2741 u54 54),(R (R Z5480 u63 63) u127 127),(R u71 Z1171 71)⟩,⟨(R u36 Z1723 36),(R u62 (R u57 Z3129 57) 62),(R (R Z5786 u106 106) u124 124),(R u36 Z1723 36)⟩⟩,⟨⟨(R u71 Z330 71),(R Z2082 u100 100),Z3876,Z6974⟩,⟨(R u90 (R u82 Z901 82) 90),(R Z2453 u127 127),(R Z5138 u106 106),(R Z7705 u88 88)⟩,⟨(R u28 Z1349 28),Z2826,(R (R (R Z5616 u63 63) u106 106) u127 127),(R u28 Z1349 28)⟩,⟨(R u36 Z1819 36),Z3386,(R (R (R Z5816 u63 63) u124 124) u127 127),(R u36 Z1819 36)⟩⟩,⟨⟨(R u71 Z369 71),Z2217,(R Z4642 u124 124),(R Z7247 u88 88)⟩,⟨Z976,(R u121 Z2548 121),(R Z5179 u114 114),Z7793⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z5716 u63 63) u106 106) u127 127),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z1905,Z3525,(R (R Z5860 u114 114) u124 124),Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1923,Z3581,(R (R (R Z5868 u63 63) u124 124) u127 127)⟩,⟨(R u76 Z525 76),Z2235,(R (R (R Z4732 u63 63) u124 124) u127 127),Z7268⟩,⟨(R u82 Z1012 82),(R (R (R Z2582 u18 18) u52 52) u54 54),(R Z5190 u124 124),Z7804⟩,⟨(R u93 Z1580 93),(R (R Z2928 u88 88) u128 128),(R (R Z5741 u114 114) u124 124),(R u93 Z1580 93)⟩⟩,⟨⟨(R Z162 u12 12),(R u7 Z1986 7),Z3756,Z6811⟩,⟨(R u7 Z710 7),(R u36 Z2256 36),(R (R Z4964 u78 78) u124 124),Z7463⟩,⟨(R (R Z1126 u88 88) u94 94),Z2663,(R (R Z5301 u114 114) u124 124),Z7831⟩,⟨(R u65 Z1689 65),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u65 Z1689 65)⟩⟩,⟨⟨(R u7 Z314 7),(R u36 Z2047 36),Z3829,(R Z6867 u52 52)⟩,⟨(R u76 Z801 76),(R u126 Z2388 126),(R (R (R Z5041 u63 63) u78 78) u127 127),(R Z7628 u52 52)⟩,⟨Z1195,(R Z2769 u125 125),(R (R Z5505 u63 63) u127 127),Z1195⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),Z3326,Z5798,(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u7 Z335 7),(R u121 Z2121 121),(R Z4150 u106 106),Z7018⟩,⟨Z945,Z2489,(R Z5148 u106 106),(R Z7714 u88 88)⟩,⟨(R (R Z1390 u89 89) u92 92),Z2857,(R (R Z5637 u63 63) u127 127),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u36 Z1827 36),Z3428,(R (R Z5841 u114 114) u124 124),(R u36 Z1827 36)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1931,Z3613,(R (R Z6527 u52 52) u88 88)⟩,⟨(R u76 (R u74 Z573 74) 76),Z2239,(R Z4917 u78 78),Z7278⟩,⟨(R u93 Z1051 93),Z2643,Z5236,Z7811⟩,⟨(R u93 Z1591 93),(R u57 Z2938 57),(R Z5748 u124 124),(R u93 Z1591 93)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u7 Z1996 7),Z3775,Z6825⟩,⟨(R u71 Z739 71),Z2310,(R Z4988 u78 78),Z7470⟩,⟨(R u7 Z1137 7),(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z5454 u106 106),(R Z7838 u52 52)⟩,⟨(R u65 Z1698 65),(R u57 Z3022 57),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z319 71),Z2071,Z3860,Z6878⟩,⟨(R u1 Z823 1),Z2429,(R (R (R (R Z5056 u63 63) u78 78) u124 124) u127 127),(R Z7639 u88 88)⟩,⟨Z1201,(R u126 Z2806 126),(R (R Z5607 u63 63) u127 127),Z1201⟩,⟨Z1802,Z3353,Z5807,Z1802⟩⟩,⟨⟨(R u7 Z340 7),(R Z2157 u46 46),(R (R Z4366 u63 63) u127 127),Z7223⟩,⟨Z958,(R Z2504 u128 128),(R (R Z5155 u106 106) u124 124),(R Z7727 u88 88)⟩,⟨(R u28 Z1403 28),(R Z2872 u127 127),(R Z5648 u124 124),(R u28 Z1403 28)⟩,⟨(R u36 Z1836 36),Z3471,(R (R Z5849 u63 63) u127 127),(R u36 Z1836 36)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1965,Z3665,Z6727⟩,⟨(R u76 (R u74 Z583 74) 76),Z2243,(R Z4926 u78 78),Z7289⟩,⟨Z1072,Z2651,(R Z5245 u124 124),Z7818⟩,⟨(R u28 Z1617 28),(R u57 Z2943 57),(R Z5753 u106 106),(R u28 Z1617 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u71 Z2013 71),Z3782,(R (R Z6837 u52 52) u88 88)⟩,⟨(R u71 Z746 71),Z2336,(R (R (R Z5015 u78 78) u106 106) u114 114),(R Z7584 u88 88)⟩,⟨(R u7 Z1149 7),(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z5468 u106 106),(R Z7849 u52 52)⟩,⟨(R u65 Z1704 65),(R u121 Z3060 121),(R (R Z5781 u106 106) u124 124),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 Z324 71),(R Z2078 u100 100),Z3868,Z6909⟩,⟨(R u65 Z849 65),(R Z2450 u127 127),(R (R Z5101 u63 63) u127 127),(R Z7683 u52 52)⟩,⟨Z1341,(R u126 Z2818 126),(R Z5612 u106 106),Z1341⟩,⟨(R Z1813 u100 100),Z3382,(R (R Z5813 u63 63) u127 127),(R Z1813 u100 100)⟩⟩,⟨⟨(R u71 Z364 71),Z2198,(R (R Z4582 u106 106) u124 124),(R Z7241 u88 88)⟩,⟨Z969,(R u57 Z2512 57),Z5174,Z7772⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),(R Z2877 u127 127),(R Z5712 u106 106),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,⟨Z1899,Z3505,(R (R (R Z5856 u63 63) u114 114) u127 127),Z1899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1974,Z3710,Z6759⟩,⟨Z599,Z2248,(R (R Z4935 u78 78) u124 124),Z7378⟩,⟨(R (R Z1101 u18 18) u54 54),Z2659,(R Z5273 u106 106),Z7826⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2961 121),(R Z5758 u106 106),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩⟩,⟨⟨Z270,(R u71 Z2022 71),Z3823,Z6859⟩,⟨Z774,(R Z2346 u125 125),(R (R Z5023 u78 78) u114 114),Z7607⟩,⟨(R u71 Z1172 71),Z2748,(R Z5494 u114 114),(R u71 Z1172 71)⟩,⟨(R u36 Z1724 36),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5787 u63 63) u106 106) u127 127),(R u36 Z1724 36)⟩⟩,⟨⟨(R u71 Z331 71),Z2083,Z3877,Z6977⟩,⟨(R (R u82 (R Z913 u66 66) 82) u114 114),Z2463,Z5139,(R Z7707 u88 88)⟩,⟨Z1384,Z2848,Z5618,Z1384⟩,⟨(R u36 Z1820 36),Z3388,(R (R Z5831 u63 63) u127 127),(R u36 Z1820 36)⟩⟩,⟨⟨(R Z386 u88 88),Z2221,(R (R Z4670 u63 63) u127 127),Z7261⟩,⟨(R u28 Z978 28),(R u121 Z2550 121),(R (R Z5181 u114 114) u124 124),Z7798⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R Z2900 u52 52) u54 54) u64 64),Z5717,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z1908,Z3531,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1908⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1924,Z3583,(R Z5869 u124 124)⟩,⟨(R u76 Z526 76),Z2236,(R Z4904 u78 78),Z7273⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z5192 u63 63) u124 124) u127 127),(R Z7806 u52 52)⟩,⟨(R u93 Z1581 93),(R (R Z2929 u88 88) u128 128),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u93 Z1581 93)⟩⟩,⟨⟨(R u76 Z184 76),(R u7 Z1987 7),Z3759,Z6813⟩,⟨(R u7 Z716 7),(R u36 Z2259 36),(R Z4980 u78 78),Z7464⟩,⟨Z1129,Z2664,(R Z5310 u124 124),(R Z7832 u52 52)⟩,⟨(R u65 Z1692 65),Z3018,(R Z5770 u106 106),(R u65 Z1692 65)⟩⟩,⟨⟨(R u7 Z316 7),Z2058,Z3830,Z6870⟩,⟨(R u76 Z802 76),(R (R Z2396 u78 78) u106 106),(R (R Z5043 u78 78) u114 114),(R Z7632 u52 52)⟩,⟨Z1197,(R Z2770 u125 125),(R (R (R Z5508 u63 63) u124 124) u127 127),Z1197⟩,⟨(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114),Z3331,Z5799,(R (R (R (R Z1764 u66 66) u100 100) u106 106) u114 114)⟩⟩,⟨⟨(R u7 Z336 7),(R u121 Z2123 121),Z4158,Z7023⟩,⟨Z948,Z2491,(R Z5150 u106 106),(R Z7717 u88 88)⟩,⟨(R (R Z1391 u89 89) u92 92),Z2858,(R (R Z5641 u114 114) u124 124),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u36 Z1829 36),Z3430,(R Z5845 u124 124),(R u36 Z1829 36)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1937,Z3620,Z6615⟩,⟨(R u76 (R u74 Z574 74) 76),Z2240,(R (R Z4919 u78 78) u124 124),Z7283⟩,⟨(R u93 Z1058 93),Z2645,(R Z5237 u106 106),(R Z7813 u52 52)⟩,⟨(R Z1604 u127 127),(R u57 Z2939 57),(R (R Z5749 u63 63) u127 127),(R Z1604 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u71 Z2007 71),Z3776,(R Z6831 u88 88)⟩,⟨(R u71 Z740 71),Z2325,(R (R Z4989 u78 78) u124 124),Z7479⟩,⟨(R u7 Z1139 7),(R (R Z2714 u114 114) u124 124),(R Z5458 u114 114),Z7843⟩,⟨(R u65 Z1700 65),(R u57 Z3032 57),(R (R (R Z5777 u106 106) u114 114) u124 124),(R u65 Z1700 65)⟩⟩,⟨⟨(R u71 Z320 71),Z2072,Z3861,(R Z6879 u52 52)⟩,⟨(R u82 (R u65 Z840 65) 82),Z2434,Z5060,Z7663⟩,⟨Z1203,(R u126 Z2807 126),(R Z5608 u106 106),Z1203⟩,⟨Z1803,Z3355,(R Z5809 u124 124),Z1803⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z2159 u10 10) u46 46),(R (R Z4466 u63 63) u127 127),(R Z7225 u52 52)⟩,⟨Z964,(R Z2505 u128 128),(R (R (R Z5156 u63 63) u106 106) u127 127),(R (R Z7728 u52 52) u88 88)⟩,⟨(R u28 Z1412 28),(R Z2873 u127 127),(R (R Z5649 u63 63) u127 127),(R u28 Z1412 28)⟩,⟨(R (R u36 Z1843 36) u52 52),Z3500,(R Z5850 u124 124),(R (R u36 Z1843 36) u52 52)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1971,Z3668,Z6752⟩,⟨(R u76 (R u74 Z585 74) 76),(R u36 Z2244 36),(R (R Z4927 u78 78) u106 106),(R Z7292 u52 52)⟩,⟨Z1076,Z2652,(R (R Z5246 u63 63) u127 127),Z7822⟩,⟨(R u28 Z1623 28),(R u57 Z2945 57),(R Z5754 u106 106),(R u28 Z1623 28)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u71 Z2016 71),Z3783,Z6852⟩,⟨(R u71 Z748 71),Z2339,(R (R Z5017 u78 78) u106 106),(R (R Z7586 u52 52) u88 88)⟩,⟨(R u71 Z1167 71),Z2719,(R (R Z5471 u106 106) u124 124),(R Z7851 u52 52)⟩,⟨Z1706,(R (R Z3069 u124 124) u127 127),(R (R Z5784 u106 106) u124 124),Z1706⟩⟩,⟨⟨(R u71 Z326 71),(R Z2079 u100 100),Z3874,Z6911⟩,⟨(R u90 (R u82 Z892 82) 90),(R Z2451 u127 127),(R Z5125 u124 124),Z7684⟩,⟨(R u28 Z1346 28),(R Z2821 u114 114),(R Z5613 u106 106),(R u28 Z1346 28)⟩,⟨(R Z1814 u100 100),Z3384,(R Z5814 u124 124),(R Z1814 u100 100)⟩⟩,⟨⟨(R u71 Z365 71),Z2207,(R (R (R Z4586 u63 63) u106 106) u127 127),(R Z7243 u88 88)⟩,⟨Z970,(R u121 Z2544 121),(R Z5176 u124 124),Z7787⟩,⟨(R u93 Z1487 93),Z2878,(R Z5713 u106 106),(R u93 Z1487 93)⟩,⟨Z1902,Z3506,(R (R Z5858 u114 114) u124 124),Z1902⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1975,Z3712,Z6760⟩,⟨(R u93 Z641 93),(R u36 Z2250 36),(R (R (R Z4936 u63 63) u78 78) u127 127),Z7382⟩,⟨(R (R Z1102 u18 18) u54 54),Z2660,(R (R (R Z5276 u63 63) u106 106) u127 127),Z7827⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z5759 u106 106) u124 124),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R u71 Z2023 71),Z3824,(R Z6861 u52 52)⟩,⟨(R Z783 u12 12),(R Z2347 u125 125),(R Z5025 u78 78),Z7608⟩,⟨(R u71 Z1175 71),Z2761,(R (R Z5497 u114 114) u124 124),(R u71 Z1175 71)⟩,⟨(R u36 Z1726 36),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R (R (R Z5788 u63 63) u106 106) u124 124) u127 127),(R u36 Z1726 36)⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z2086 57),Z3878,Z7009⟩,⟨Z938,Z2472,(R Z5142 u114 114),(R Z7708 u88 88)⟩,⟨Z1385,Z2852,(R Z5623 u124 124),Z1385⟩,⟨(R u36 Z1822 36),Z3422,(R (R Z5834 u63 63) u127 127),(R u36 Z1822 36)⟩⟩,⟨⟨(R u1 Z398 1),Z2223,(R Z4674 u114 114),Z7265⟩,⟨(R u28 Z987 28),(R u121 Z2551 121),(R (R (R Z5182 u63 63) u114 114) u127 127),Z7799⟩,⟨(R u62 Z1515 62),Z2910,(R (R Z5724 u63 63) u127 127),(R u62 Z1515 62)⟩,⟨Z1909,Z3534,(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),Z1909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12830 ok12830)
