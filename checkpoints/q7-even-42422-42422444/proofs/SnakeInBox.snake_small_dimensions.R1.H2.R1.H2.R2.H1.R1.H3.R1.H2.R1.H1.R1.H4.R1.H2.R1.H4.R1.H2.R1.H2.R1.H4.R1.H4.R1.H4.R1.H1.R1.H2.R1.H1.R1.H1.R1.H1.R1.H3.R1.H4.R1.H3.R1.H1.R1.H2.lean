import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s34860 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457347) (lf 8191291226307494019142) (lf 90117)) (node (lf 11208532131) (lf 8264916049926136627228) (lf 11208532131) (lf 11208532131)) (node (lf 860289795624386718) (lf 954868680830386240) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 8191020978444014092300) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 614411) (lf 3408255) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 100066833236008) (lf 2751766537) (lf 2751766537)) (node (lf 5973352519) (lf 1117015860944044122) (lf 5973352519) (lf 5973352519)) (node (lf 15235375275) (lf 7453160227091591118868) (lf 15235375275) (lf 15235375275))) (node (node (lf 1204243) (lf 105565330604043) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 8486421102795223040044) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 134703328296992) (lf 6510223437) (lf 6510223437)) (node (lf 2023543) (lf 7674611231267590848538) (lf 2023543) (lf 2023543))) (node (node (lf 32437539397651) (lf 1117009264881107028) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015642841239) (lf 9150620987438333214772) (lf 105015642841239) (lf 105015642841239)) (node (lf 8191327264458147414166) (lf 7453160220494521352200) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 7453367402570055188518) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1035927980323160092) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4765294659) (lf 8486457149184428113996) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 7674539165976971395084) (lf 1859779) (lf 1859779))) (node (node (lf 95118293049477) (lf 1116978478823964700) (lf 95118293049477) (lf 95118293049477)) (node (lf 1400875) (lf 8486367057400671240232) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1103458883646619656) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 7231979442191768993812) (lf 7449927727) (lf 7449927727))) (node (node (lf 46732801122323) (lf 12214632459) (lf 46732801122323) (lf 46732801122323)) (node (lf 91880723694654925561987088) (lf 963870387895713844) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5839167571) (lf 855777395541000234) (lf 5839167571) (lf 5839167571)) (node (lf 16712122612) (lf 8191291202118238208026) (lf 16712122612) (lf 16712122612))) (node (node (lf 1286173) (lf 123154631229530) (lf 1286173) (lf 1286173)) (node (lf 171531867422760) (lf 1116998272918945856) (lf 171531867422760) (lf 171531867422760)) (node (lf 123709622509781) (lf 7231862342004387381256) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211553) (lf 8191210146121038413866) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 10846892702916925472774) (lf 1035913683048022044) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5704818755) (lf 8265105231896812109908) (lf 5704818755) (lf 5704818755)) (node (lf 135805189808295) (lf 8191102043237306908684) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385055) (lf 837764097751072812) (lf 385055) (lf 385055)) (node (lf 26941055131685) (lf 1116985074618417192) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082885) (lf 1103463281961631756) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124990160) (lf 8191093041535610290198) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14295670933) (lf 102263910334522) (lf 14295670933) (lf 14295670933)) (node (lf 106114751733905) (lf 864790090541957172) (lf 106114751733905) (lf 106114751733905)) (node (lf 12544308434414017740820) (lf 999903578733396030) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195139) (lf 972885277557686304) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 1117015860944044043) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 104466155454618) (lf 12214632538) (lf 104466155454618) (lf 104466155454618)) (node (lf 1558295504352788506) (lf 7305766411889671651336) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260715) (lf 7969885249331675054128) (lf 3260715) (lf 3260715)))) (node (node (node (lf 188423) (lf 3482023) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 9150359772062875484200) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1630279) (lf 117654455795798) (lf 1630279) (lf 1630279)) (node (lf 843817) (lf 8191210129628363997196) (lf 843817) (lf 843817))) (node (node (lf 2214731789) (lf 918833285130780683) (lf 2214731789) (lf 2214731789)) (node (lf 130303739076749) (lf 9150395803058917769260) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465227) (lf 1103500665894404116) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7969903249436533407766) (lf 2007219) (lf 2007219))) (node (node (lf 14429905047) (lf 1080969471201902603) (lf 14429905047) (lf 14429905047)) (node (lf 12282388627) (lf 963869282344288308) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 5460866824533992112136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244301) (lf 7305703376888051138596) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 1117024657037197323) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244511) (lf 954865382295502906) (lf 35738356244511) (lf 35738356244511)) (node (lf 6376087639) (lf 7969930263337716285448) (lf 6376087639) (lf 6376087639)) (node (lf 3227961) (lf 7674755366246876266558) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 8191327257303536304202) (lf 286731)) (node (lf 11476983971) (lf 819754098697338908) (lf 11476983971) (lf 11476983971)) (node (lf 4362592305) (lf 963875880085143616) (lf 4362592305) (lf 4362592305)) (node (lf 123709890961617) (lf 7453160222693544607756) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1663115) (lf 126452897726475) (lf 1663115) (lf 1663115)) (node (lf 401449) (lf 7084387486198430908456) (lf 401449) (lf 401449)) (node (lf 5973270537) (lf 1080990361923141722) (lf 5973270537) (lf 5973270537)) (node (lf 129757540335786) (lf 7305604288900155785236) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5570256915) (lf 116560447463508) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 9150548925446248644652) (lf 16040468655) (lf 16040468655)) (node (lf 6510223377) (lf 1103489671851704356) (lf 6510223377) (lf 6510223377)) (node (lf 7986798679) (lf 8191147086930162090010) (lf 7986798679) (lf 7986798679))) (node (node (lf 85231410240267290920763402) (lf 117653784674315) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322647) (lf 1008908583326974010) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798001593970114710) (lf 693629111553441800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162395) (lf 7674755353052736733222) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3473749) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 7896044218846057807900) (lf 99517413499043) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 9150548943038434689100) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 13134604253569890156580) (lf 792710503452639244) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 6346382602072256233604) (lf 100066833555496) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10994520702001000833034) (lf 918826689671823400) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12175256455500754599946) (lf 1103472077786349576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192058031) (lf 7453367392674450538516) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981046450943836164) (lf 131953610252400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 97318524526761) (lf 1035927981933772852) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 1103492970789290026) (lf 14430150867) (lf 14430150867)) (node (lf 2007277) (lf 909818389160312864) (lf 2007277) (lf 2007277))) (node (node (lf 18143888187405) (lf 126450683035659) (lf 18143888187405) (lf 18143888187405)) (node (lf 33539064422427) (lf 116560447094868) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101272279) (lf 6494001586253917896712) (lf 15101272279) (lf 15101272279)) (node (lf 3195173) (lf 7674755355251759988778) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 8855446047466539712540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6778626117) (lf 116554944168020) (lf 6778626117) (lf 6778626117)) (node (lf 1108012517094375590) (lf 7453250294686092181516) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187979) (lf 94564040146955) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 1116985074618499112) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1103472078054785036) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506990543024) (lf 7453277321781414592534) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 117110136283269) (lf 1116994971498381370) (lf 117110136283269) (lf 117110136283269)) (node (lf 7084346957107568115856) (lf 9150449850652492824628) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 119311307415701) (lf 1103500669115629636) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260675) (lf 972886377069330464) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 126453166162020) (lf 2214846487) (lf 2214846487)) (node (lf 4362575931) (lf 1117015865104990304) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 8781560002974881234992) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 2751782949) (lf 7527082322370501181480) (lf 2751782949) (lf 2751782949)) (node (lf 6912925767) (lf 1008923970986836054) (lf 6912925767) (lf 6912925767)) (node (lf 991333) (lf 7453376395475658784780) (lf 991333) (lf 991333))) (node (node (lf 3288473609) (lf 98962086723595) (lf 3288473609) (lf 3288473609)) (node (lf 1062944631225090188) (lf 1116992774689718316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302214727) (lf 1103490770423824406) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 8191327228716233981974) (lf 1859795) (lf 1859795))) (node (node (lf 7896026205551422750854) (lf 963882476215304203) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1482805) (lf 98962758123572) (lf 1482805) (lf 1482805)) (node (lf 122610110881991) (lf 7231754255613330292744) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211535) (lf 7674728330355460833316) (lf 3211535) (lf 3211535))) (node (node (lf 35736342732817) (lf 7084306414808068325404) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691405495) (lf 8855401027962940342330) (lf 106115691405495) (lf 106115691405495)) (node (lf 15034212566) (lf 5682263784414951669772) (lf 15034212566) (lf 15034212566)) (node (lf 3391803) (lf 7969930293024530235454) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 810733701544968220) (lf 15235113123) (lf 15235113123)) (node (lf 4362477601) (lf 1008911876358930496) (lf 4362477601) (lf 4362477601)) (node (lf 123709958062288) (lf 693631310576697356) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 42334217805837) (lf 100066028249116) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919941079177) (lf 837761896379007016) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436383241) (lf 1080987063388242016) (lf 5436383241) (lf 5436383241)) (node (lf 1941677) (lf 882786895388737556) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 117659958689803) (lf 14161191059) (lf 14161191059)) (node (lf 12819226791) (lf 1080958476085919788) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 1103503965503078436) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781975) (lf 8191210137324945391642) (lf 16577781975) (lf 16577781975))) (node (node (lf 87421711769747) (lf 117657073123414) (lf 87421711769747) (lf 87421711769747)) (node (lf 1107989974220161174) (lf 918839889314283584) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882133) (lf 7305604282303086018568) (lf 66526426882133) (lf 66526426882133)) (node (lf 3293467) (lf 8191291208715307974694) (lf 3293467) (lf 3293467)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 864776897073512476) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 1008918473428697164) (lf 15235326147) (lf 15235326147)) (node (lf 6912794663) (lf 909804095509102604) (lf 6912794663) (lf 6912794663))) (node (node (lf 139275) (lf 1080956277062172679) (lf 139275) (lf 139275)) (node (lf 11745468587) (lf 8486457129393218813992) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1103489669972656136) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211025) (lf 8191264177221939052564) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408787) (lf 136351656640523) (lf 14295408787) (lf 14295408787)) (node (lf 132503030849705) (lf 7822257255745224917044) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 909823889604427824) (lf 14430134419) (lf 14430134419)) (node (lf 7986864223) (lf 909823886718533664) (lf 7986864223) (lf 7986864223))) (node (node (lf 10478020867438799912972) (lf 136348770959450) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11584834534455804051482) (lf 1080980471016194132) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 7674593206973476683784) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 7969930282029413957674) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 1116978477548732444) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747289283) (lf 8486511196778003169364) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121016421) (lf 7305703363693911605260) (lf 8121016421) (lf 8121016421))) (node (node (lf 1302667) (lf 1080958476085461003) (lf 1302667) (lf 1302667)) (node (lf 11068316686594672508940) (lf 819754099771080748) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793800333) (lf 1103500665357533196) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7453367393773962166294) (lf 974899) (lf 974899))) (node (node (lf 10256777031044682629126) (lf 963875879145439243) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1466419) (lf 8855355988668131672116) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1103500669249847366) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3383707) (lf 999910174259494944) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 136347495727111) (lf 4228112411) (lf 4228112411)) (node (lf 4362575925) (lf 1080990366620844134) (lf 4362575925) (lf 4362575925)) (node (lf 1008927826794610844) (lf 7453376393276635529224) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244337) (lf 8781623053369664536624) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786663433) (lf 9150395800859894513704) (lf 26940786663433) (lf 26940786663433)) (node (lf 117661100425350) (lf 1035945568885309526) (lf 117661100425350) (lf 117661100425350)) (node (lf 8121098281) (lf 7674755338759085572108) (lf 8121098281) (lf 8121098281))) (node (node (lf 5436219409) (lf 1035926877187244043) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 8264979109117012951084) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 765696606900404250) (lf 7449731143) (lf 7449731143)) (node (lf 2007157) (lf 891797393312579610) (lf 2007157) (lf 2007157))) (node (node (lf 14563844233) (lf 1035940071326973963) (lf 14563844233) (lf 14563844233)) (node (lf 33538661720085) (lf 1008905279289163828) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 8190984947447971807240) (lf 122609976631495) (lf 122609976631495)) (node (lf 3326223) (lf 7969903257133114802212) (lf 3326223) (lf 3326223))) (node (node (lf 87046201075363972919820304) (lf 8264898035527627112476) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691372703) (lf 1080966172667314234) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967029918) (lf 6272559594774731063308) (lf 14967029918) (lf 14967029918)) (node (lf 3162431) (lf 7674755369545411149892) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 864791194482769948) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581246) (lf 1116998268758032448) (lf 1581246) (lf 1581246)) (node (lf 6913024067) (lf 7010456379322219577356) (lf 6913024067) (lf 6913024067))) (node (node (lf 81000834017453136196747268) (lf 85771235917852) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 96768366002340) (lf 7896071247040891846696) (lf 96768366002340) (lf 96768366002340)) (node (lf 729169) (lf 1080990361923141732) (lf 729169) (lf 729169)) (node (lf 1957999) (lf 8191093040436098662420) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 123157517230176) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605737) (lf 837769598329110580) (lf 35737416605737) (lf 35737416605737)) (node (lf 131955422757008) (lf 1103492970520854566) (lf 131955422757008) (lf 131955422757008)) (node (lf 2039929) (lf 8191246166121964421146) (lf 2039929) (lf 2039929))) (node (node (lf 711654513434574986) (lf 1117010364392734806) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8120705077) (lf 1008911881861857344) (lf 8120705077) (lf 8120705077)) (node (lf 6510288981) (lf 891787497707929608) (lf 6510288981) (lf 6510288981)) (node (lf 3473693) (lf 7305703380186586021930) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 810740302977712260) (lf 9150539909450900865052) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14161633475) (lf 1117004865827799116) (lf 14161633475) (lf 14161633475)) (node (lf 127008828350631) (lf 7453223273088327909388) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 90119) (lf 1116985074618007563) (lf 90119) (lf 90119)) (node (lf 12550791339) (lf 8486466136592473571368) (lf 12550791339) (lf 12550791339)) (node (lf 1495239061920104516) (lf 1103496267042521096) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1657386792661942320) (lf 8191048005539336503318) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12147990677) (lf 954865381221548043) (lf 12147990677) (lf 12147990677)) (node (lf 132503030833321) (lf 837768493448773684) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 1103489673596534846) (lf 46734814781461) (lf 46734814781461)) (node (lf 210014640521278) (lf 972881979022753824) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506572181645) (lf 1035951066443415563) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015911276699) (lf 1035945574254035030) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 7674611221371986198536) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326247) (lf 7305793455477668479024) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 6641602578033813061672) (lf 127005875364007) (lf 127005875364007)) (node (lf 112163408068740) (lf 1117009263874310228) (lf 112163408068740) (lf 112163408068740)) (node (lf 925799) (lf 7305766414088694906892) (lf 925799) (lf 925799))) (node (node (lf 1433759) (lf 100067638829108) (lf 1433759) (lf 1433759)) (node (lf 97318390292621) (lf 7896017206044386557996) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707800064226900869260) (lf 134700106776596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13651122103079349665842) (lf 7453376400973216923670) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 12282159251) (lf 105559827677195) (lf 12282159251) (lf 12282159251)) (node (lf 12148170915) (lf 954862083760619572) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 1103503968053215306) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7453232293481722200100) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1117019160485757030) (lf 6375858207) (lf 6375858207)) (node (lf 4094074909) (lf 7896071256936496496698) (lf 4094074909) (lf 4094074909)) (node (lf 6510338139) (lf 7674755336560062316552) (lf 6510338139) (lf 6510338139)) (node (lf 3424565) (lf 7969876249829001691198) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1138699) (lf 3506557) (lf 1138699) (lf 1138699)) (node (lf 2751782921) (lf 954863187835650088) (lf 2751782921) (lf 2751782921)) (node (lf 5436399685) (lf 9150666042126304673878) (lf 5436399685) (lf 5436399685)) (node (lf 15906463915) (lf 7969930265536739541004) (lf 15906463915) (lf 15906463915))) (node (node (lf 11879456905) (lf 1116991672963498036) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 864785693166534700) (lf 4228243499) (lf 4228243499)) (node (lf 62127843434573) (lf 1103492969715548186) (lf 62127843434573) (lf 62127843434573)) (node (lf 958517) (lf 7453223280784909303834) (lf 958517) (lf 958517))) (node (node (lf 118757323341960) (lf 963886874261880843) (lf 118757323341960) (lf 118757323341960)) (node (lf 134152566751380) (lf 1035926877187637300) (lf 134152566751380) (lf 134152566751380)) (node (lf 122609976533143) (lf 7453151213295266594824) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277077) (lf 8191327236412815376420) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 6862963500321660567580) (lf 2885984291) (lf 2885984291)) (node (lf 864796144299327662) (lf 918839883811356736) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 7305577262904345001996) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 8191327254005001420868) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 8191327255104513048646) (lf 155653)) (node (lf 11476967587) (lf 774704904525938716) (lf 11476967587) (lf 11476967587)) (node (lf 1581121) (lf 8486457142587358347328) (lf 1581121) (lf 1581121)) (node (lf 1585320401054597152) (lf 8781316788803793485836) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 335909) (lf 1035927981128466472) (lf 335909) (lf 335909)) (node (lf 663623) (lf 126450683117658) (lf 663623) (lf 663623)) (node (lf 130857723248842) (lf 693635708623208468) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1543675923) (lf 105565331218496) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 7583965261) (lf 134703462531104) (lf 7583965261) (lf 7583965261)) (node (lf 991351) (lf 8191120065332397817882) (lf 991351) (lf 991351))) (node (node (lf 50031738724379) (lf 1117009263874179083) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617327796375) (lf 9150666023434607001652) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 7674521149379438624776) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 7969876236634862157862) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 1116992773615976476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5033730115) (lf 8855392030659290234956) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 7969687071156861091852) (lf 1859747) (lf 1859747))) (node (node (lf 112710479093893) (lf 810740300963545128) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747504683) (lf 9150449844055423057960) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 1103463281693196296) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143398363182) (lf 7453340371076686266388) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 46731190509573) (lf 12214952036) (lf 46731190509573) (lf 46731190509573)) (node (lf 91882494582086001678942224) (lf 100067638460468) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 1103489672254357546) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 8191327230915257237530) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 18143888236565) (lf 6711623687) (lf 18143888236565) (lf 18143888236565)) (node (lf 171531867521064) (lf 954875283403079756) (lf 171531867521064) (lf 171531867521064)) (node (lf 136903762043093) (lf 7453223270889304653832) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244321) (lf 7453367404769078444074) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1116978477548650524) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128323) (lf 963886875201421396) (lf 46734412128323) (lf 46734412128323)) (node (lf 1108016365720846534) (lf 8781397853597086302220) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647199) (lf 837764098019508268) (lf 647199) (lf 647199)) (node (lf 26941055131661) (lf 9150593959243499175976) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301387) (lf 693631316280950796) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507124990128) (lf 7305658333195195957270) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 99516339626117) (lf 1080966172666970123) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607913) (lf 8265006135112823734324) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308436063486509076) (lf 1103490773510832196) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3219847) (lf 999906875724562464) (lf 3219847) (lf 3219847))) (node (node (lf 120956816359564) (lf 1117015862219309152) (lf 120956816359564) (lf 120956816359564)) (node (lf 104466155389082) (lf 136351656640602) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765570287405265141786) (lf 7453340364479616499720) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 7674755358550294872112) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3359091) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 819754099502645288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794691) (lf 1035945568885227606) (lf 6912794691) (lf 6912794691)) (node (lf 8121098341) (lf 7305793435686459179020) (lf 8121098341) (lf 8121098341))) (node (node (lf 3288473613) (lf 954862082686615563) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 864791195556511788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465223) (lf 1103466581167652886) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 8191264178321450680342) (lf 2023651) (lf 2023651))) (node (node (lf 100615985488019) (lf 1116998269764829248) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 963869283015376948) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 5534653800828964536328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260685) (lf 7453340379872779288612) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 1117024658312331376) (lf 14966579351) (lf 14966579351)) (node (lf 4362592315) (lf 8855392020763685584954) (lf 4362592315) (lf 4362592315)) (node (lf 6376087631) (lf 8191291192222633558024) (lf 6376087631) (lf 6376087631)) (node (lf 3277113) (lf 7969903271426765963326) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 8191327260602071187536) (lf 548875)) (node (lf 12013854883) (lf 6862999529118679597084) (lf 12013854883) (lf 12013854883)) (node (lf 4362592289) (lf 9150548936441364922432) (lf 4362592289) (lf 4362592289)) (node (lf 1013431976714764496) (lf 7674521151578461880332) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 756690508633669660) (lf 1155085) (lf 1155085)) (node (lf 3288670217) (lf 7822257249148155150376) (lf 3288670217) (lf 3288670217)) (node (lf 581641) (lf 1117019159478976602) (lf 581641) (lf 581641)) (node (lf 130857051963562) (lf 7453178241490100633620) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10134659219) (lf 116560447045643) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 1116987273641672748) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 1103490771363348516) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 7231979445490303877146) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 1008923970718318603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135801968320663) (lf 102266796015674) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 6125012661583527231496) (lf 1777753) (lf 1777753)) (node (lf 3195163) (lf 7969903258232626429990) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 8264979100320919928860) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 1008918473160212556) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 855760899175350284) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 864783491727163403) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10994520700901422022666) (lf 9150503887250951602216) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13758980291) (lf 1103475376321282056) (lf 13758980291) (lf 13758980291)) (node (lf 16040911023) (lf 7453376399873705295892) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645083369476) (lf 131953610063883) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751783085) (lf 1080963978207559732) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916739) (lf 1103486374122078256) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 1071947978161569824) (lf 2007261) (lf 2007261))) (node (node (lf 10478020867438799962132) (lf 131948912263179) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 34638576050203) (lf 1008922876978135124) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 7010510420318724866056) (lf 16711885015) (lf 16711885015)) (node (lf 3227941) (lf 7969903260431649685546) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707747) (lf 9150593952646429409308) (lf 100616656707747) (lf 100616656707747)) (node (lf 6778691653) (lf 1035944469373599828) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365720617126) (lf 7674611223571009454092) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187975) (lf 1008900880973791243) (lf 1187975) (lf 1187975)) (node (lf 33538393350157) (lf 8855473075661373751336) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 1103489670241091596) (lf 114912724033677) (lf 114912724033677)) (node (lf 958547) (lf 7969786155846221561878) (lf 958547) (lf 958547))) (node (node (lf 7822230220957683957892) (lf 918839882200645643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855234388183685070992) (lf 7822338320538517733428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 121510330671253) (lf 1103503967650562116) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 999907975236206624) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 131950455947364) (lf 4228128799) (lf 4228128799)) (node (lf 4094124085) (lf 126456051843172) (lf 4094124085) (lf 4094124085)) (node (lf 14832804045) (lf 7674728314962298044424) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 7969930285327948841008) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1368199) (lf 3187075) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 810740297943646248) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630151012419) (lf 8486511197877514797142) (lf 56630151012419) (lf 56630151012419)) (node (lf 8120999977) (lf 7674737324360576057356) (lf 8120999977) (lf 8120999977))) (node (node (lf 5435957257) (lf 98962757812235) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693858444) (lf 7084387488397454164012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 1103492969447112726) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 765696601867157530) (lf 1859763) (lf 1859763))) (node (node (lf 10134659209) (lf 112156226453515) (lf 10134659209) (lf 10134659209)) (node (lf 3557187605) (lf 1035926877187555380) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881943) (lf 7305541231908302716936) (lf 122610110881943) (lf 122610110881943)) (node (lf 3244303) (lf 7453376408669798318116) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293661) (lf 7822176177757792567324) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405487) (lf 8855446063959214129210) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269340830) (lf 666609712812425228) (lf 123160269340830) (lf 123160269340830)) (node (lf 3473723) (lf 8191291221909447508030) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8486313007608072929308) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11806208975238779502624) (lf 9150593972437638709312) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123709823844560) (lf 6125012663782550487052) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 9150422822457658785832) (lf 97318121824393) (lf 97318121824393)) (node (lf 729157) (lf 1117015860944076896) (lf 729157) (lf 729157)) (node (lf 16175177933) (lf 891794094777696276) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 117659959124054) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 1116987273641754668) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353681) (lf 1103489671985922086) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577781943) (lf 7453367395972985421850) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815008792731) (lf 1035945571099918422) (lf 102815008792731) (lf 102815008792731)) (node (lf 1107986125593821334) (lf 954868686333313088) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288983) (lf 7453178234893030866952) (lf 6510288983) (lf 6510288983)) (node (lf 3326235) (lf 8781587019075087368230) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 8486367050803601473564) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 9150593979034708475980) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1071933684510359564) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253969) (lf 1080956277062172683) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 9150539916047970631720) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921869) (lf 1103490769484300296) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 8781559987581718446100) (lf 7584210993) (lf 7584210993))) (node (node (lf 99516339626131) (lf 136351656796280) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607919) (lf 7896044232040197341236) (lf 132504104607919) (lf 132504104607919)) (node (lf 963886882651390098) (lf 1103492971191943216) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 7449862207) (lf 972874282441244704) (lf 7449862207) (lf 7449862207))) (node (node (lf 86322065875085) (lf 123154362826848) (lf 86322065875085) (lf 86322065875085)) (node (lf 11584834534455803985946) (lf 1117009268035223636) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16711950553) (lf 7969741112153366380552) (lf 16711950553) (lf 16711950553)) (node (lf 3227943) (lf 8191291210914331230250) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 8855473069064303984668) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 9150593983432754987092) (lf 117111747289221) (lf 117111747289221)) (node (lf 843877) (lf 7453277316283856453644) (lf 843877) (lf 843877))) (node (node (lf 1433739) (lf 1116987274648551468) (lf 1433739) (lf 1433739)) (node (lf 11068316684945203691532) (lf 6862999537914772619308) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130305886822541) (lf 1103503963892465676) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 7674728322658879438870) (lf 811091) (lf 811091))) (node (node (lf 1252047976952643590) (lf 105559156588555) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 3959857203) (lf 9150503893848021368884) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 1103503967784779846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 1071967769371164704) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 136348502524004) (lf 6375596059) (lf 6375596059)) (node (lf 4362575917) (lf 1117019163639873638) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 7305793463174249873470) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11342520453) (lf 3416479) (lf 11342520453) (lf 11342520453)) (node (lf 3288670247) (lf 837769597523804200) (lf 3288670247) (lf 3288670247)) (node (lf 126457193447558) (lf 1080981565830103126) (lf 126457193447558) (lf 126457193447558)) (node (lf 925737) (lf 7969903243938975268876) (lf 925737) (lf 925737))) (node (node (lf 9731940489) (lf 1080962874132037643) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 837764095402262572) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 1103478676064174106) (lf 7449862223) (lf 7449862223)) (node (lf 991349) (lf 909811792090497050) (lf 991349) (lf 991349))) (node (node (lf 10067542152) (lf 1080976068271767563) (lf 10067542152) (lf 10067542152)) (node (lf 93091568025196665124454420) (lf 8486511179185817124916) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976631447) (lf 5534689829625983565832) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178773) (lf 8191264186018032074788) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516225552) (lf 756690506016423964) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 105015911309487) (lf 1116994970223149114) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 6493920523659648335884) (lf 1843297) (lf 1843297)) (node (lf 3211583) (lf 7969903274725300846660) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 954863187030343708) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953567408) (lf 9150620994035402981440) (lf 12953567408) (lf 12953567408)) (node (lf 1892579) (lf 7231817308207136849932) (lf 1892579) (lf 1892579))) (node (node (lf 95118293082253) (lf 1035913683047514123) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919873962120) (lf 864783493472190504) (lf 92919873962120) (lf 92919873962120)) (node (lf 5973352457) (lf 1117019159478976612) (lf 5973352457) (lf 5973352457)) (node (lf 7584211047) (lf 7453232284685629177876) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161240211) (lf 123157516910603) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 864791196093382708) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898653840) (lf 1103496269055787046) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 991351) (lf 7674755346455666966554) (lf 991351) (lf 991351))) (node (node (lf 837756402579759242) (lf 1117010363385823243) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120606761) (lf 105565330899008) (lf 8120606761) (lf 8120606761)) (node (lf 66526963769429) (lf 909801896485847048) (lf 66526963769429) (lf 66526963769429)) (node (lf 3490077) (lf 7453277332776530870314) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 963856088204754972) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15235375299) (lf 9150621000632472748108) (lf 15235375299) (lf 15235375299)) (node (lf 135805726941383) (lf 6272640659568023879692) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 1116985075893731368) (lf 253963) (lf 253963)) (node (lf 12550758563) (lf 9150548923247225389096) (lf 12550758563) (lf 12550758563)) (node (lf 1495239061920104460) (lf 1103500665089097736) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192107185) (lf 909809593067241494) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295474325) (lf 963872580610506763) (lf 14295474325) (lf 14295474325)) (node (lf 106114751766673) (lf 8855274923874838855732) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 909831586185822270) (lf 48933972254741) (lf 48933972254741)) (node (lf 210014103650366) (lf 891820483057057824) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86321998758028) (lf 1080987063388209163) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015911211163) (lf 1080981570527821910) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 8191120055436793167880) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162411) (lf 7453367408067613327408) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 7084324435803647606824) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 116561454579844) (lf 8855473099850629562452) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584145449) (lf 7453340366678639755276) (lf 7584145449) (lf 7584145449))) (node (node (lf 783713206245867654) (lf 100067638149131) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 97318390243469) (lf 8264952087519248678956) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1103472078591655956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023669) (lf 8191246163922941165590) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 105562445217856) (lf 14429642899) (lf 14429642899)) (node (lf 12148170899) (lf 8486457135990288580660) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1103500669920936016) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293449) (lf 8191102056431446442020) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 1117019159478976523) (lf 10671579287) (lf 10671579287)) (node (lf 4094009373) (lf 8265006138411358617658) (lf 4094009373) (lf 4094009373)) (node (lf 53332690001999) (lf 7969903241739952013320) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506485) (lf 7453376422963449479230) (lf 3506485) (lf 3506485)))) (node (node (node (lf 106507) (lf 3539325) (lf 106507) (lf 106507)) (node (lf 3288670245) (lf 963870387090407464) (lf 3288670245) (lf 3288670245)) (node (lf 5973270597) (lf 123152013983834) (lf 5973270597) (lf 5973270597)) (node (lf 16040878283) (lf 8191291194421656813580) (lf 16040878283) (lf 16040878283))) (node (node (lf 14026940553) (lf 102266795671563) (lf 14026940553) (lf 14026940553)) (node (lf 7449468971) (lf 8486367059599694495788) (lf 7449468971) (lf 7449468971)) (node (lf 6510223439) (lf 999883787524096026) (lf 6510223439) (lf 6510223439)) (node (lf 2040053) (lf 8191093043734633545754) (lf 2040053) (lf 2040053))) (node (node (lf 14496743560) (lf 116554273030155) (lf 14496743560) (lf 14496743560)) (node (lf 1098977826827436180) (lf 1080962874132430900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653068439) (lf 5682272789415183171592) (lf 135804653068439) (lf 135804653068439)) (node (lf 3293461) (lf 7453250308979743342630) (lf 3293461) (lf 3293461))) (node (node (lf 2886000675) (lf 7084324429206577840156) (lf 2886000675) (lf 2886000675)) (node (lf 864796144299327646) (lf 9150503900445091135552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 7674755370644922777670) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 8781650087062056714310) (lf 286725)) (node (lf 12013838499) (lf 8486276978811053899804) (lf 12013838499) (lf 12013838499)) (node (lf 4362592317) (lf 9150539929242110165056) (lf 4362592317) (lf 4362592317)) (node (lf 123710025212113) (lf 6272568601973985820684) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1269899) (lf 3506559) (lf 1269899) (lf 1269899)) (node (lf 2751766537) (lf 1080963977402253352) (lf 2751766537) (lf 2751766537)) (node (lf 5436399625) (lf 131948912345178) (lf 5436399625) (lf 5436399625)) (node (lf 130857723248810) (lf 7010456383720266088468) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1812111379) (lf 112162400469003) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192781) (lf 134703730999328) (lf 62128917192781) (lf 62128917192781)) (node (lf 974951) (lf 7453277323980437848090) (lf 974951) (lf 974951))) (node (node (lf 50031738740763) (lf 1117009265149542484) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642742935) (lf 864793395250855994) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076770979996205891734) (lf 7969669054559328321544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 7453376409769309945894) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3391829) (lf 1204363) (lf 1204363)) (node (lf 95119098552483) (lf 7084387479601361141788) (lf 95119098552483) (lf 95119098552483)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 6778806341) (lf 8191048000041778364428) (lf 6778806341) (lf 6778806341))) (node (node (lf 112711552835717) (lf 100066833522728) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 7822338313941447966760) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1103464381204840456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 8191210134026410508308) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 126456052113510) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491159056) (lf 1008906384169500724) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5704933443) (lf 1103490771766001706) (lf 5704933443) (lf 5704933443)) (node (lf 16712106200) (lf 8781650062872800903194) (lf 16712106200) (lf 16712106200))) (node (node (lf 18143888236557) (lf 6711623691) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 1117004869988712524) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 8191093033839028895752) (lf 14564384981) (lf 14564384981)) (node (lf 3277089) (lf 7453376411968333201450) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 1008892085149630492) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 55531042021443) (lf 9150548947436481200212) (lf 55531042021443) (lf 55531042021443)) (node (lf 1108016365720846502) (lf 7010528436916257636364) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647215) (lf 864785690750451723) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 1035920280117870632) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 1103466580496564236) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085498367919390896) (lf 7453232285785140805654) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525670533) (lf 1116994971229945914) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 864790091213045812) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311307530437) (lf 1103492972534120516) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 909835981346619424) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 126452897726564) (lf 1302559) (lf 1302559)) (node (lf 102816283967642) (lf 123157516943456) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305045) (lf 7674701293364533772296) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 7969903263730184568880) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 6862999535715749363752) (lf 1384489) (lf 1384489)) (node (lf 5839118407) (lf 1080981565830021206) (lf 5839118407) (lf 5839118407)) (node (lf 925797) (lf 7453367388276404027404) (lf 925797) (lf 925797))) (node (node (lf 5435957261) (lf 963869285364187188) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693907620) (lf 963870387358842924) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6376005711) (lf 1103472078725873686) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 8781559988681230073878) (lf 2023635) (lf 2023635))) (node (node (lf 118209782145171) (lf 1116998270033264704) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 8855401024664405458996) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215052822) (lf 5682227753418909384712) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293453) (lf 7969849213937586257956) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 6641584557038233780252) (lf 14966841503) (lf 14966841503)) (node (lf 4362592303) (lf 9150539925943575281722) (lf 4362592303) (lf 4362592303)) (node (lf 105784551419033653416149022) (lf 8191327221019652587528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309881) (lf 8191264200311683235902) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 8781623070961850581072) (lf 286739)) (node (lf 15235080355) (lf 7084360458003596869660) (lf 15235080355) (lf 15235080355)) (node (lf 35738356162593) (lf 105559827890240) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095064) (lf 8191029985643268849676) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 24740957921293) (lf 810733698323546123) (lf 24740957921293) (lf 24740957921293)) (node (lf 335881) (lf 7896044225443127574568) (lf 335881) (lf 335881)) (node (lf 5973352517) (lf 1117024657037197402) (lf 5973352517) (lf 5973352517)) (node (lf 1974509) (lf 7969687075554907602964) (lf 1974509) (lf 1974509))) (node (node (lf 10403094675) (lf 116560447496276) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353741) (lf 1103496268921569316) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712130775) (lf 7453340374375221149722) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897477251082) (lf 117656804687958) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855784546461073558) (lf 1035930181091246138) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332287348821) (lf 6272586614173472079880) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244315) (lf 8191264187117543702566) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 837755299309240348) (lf 95119098552453) (lf 95119098552453)) (node (lf 13624713411) (lf 112156897656908) (lf 13624713411) (lf 13624713411)) (node (lf 7449927751) (lf 882782497342226444) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046280383705464964) (lf 92368037249064) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994520702000933650442) (lf 954855486019764264) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 112163810721930) (lf 1103478674856214536) (lf 112163810721930) (lf 112163810721930)) (node (lf 131957436235950) (lf 7674755343157132083220) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10537312403) (lf 131953610285168) (lf 10537312403) (lf 10537312403)) (node (lf 132503030849709) (lf 1116992775226589236) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916691) (lf 1103489672657010736) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 855777391849848864) (lf 1941725) (lf 1941725))) (node (node (lf 10478020867438799962124) (lf 136348502523994) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 32439015923739) (lf 116560447176788) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930389) (lf 7231871349203642138632) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309861) (lf 8191264189316566958122) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774371) (lf 1035913683048103964) (lf 127004935774371) (lf 127004935774371)) (node (lf 5704818693) (lf 1117009263874228308) (lf 5704818693) (lf 5704818693)) (node (lf 9076870067985174806694) (lf 8191120057635816423436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302673) (lf 94564711235595) (lf 1302673) (lf 1302673)) (node (lf 90671650296583557193433100) (lf 9150620980841263448104) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301325) (lf 1103490769752735756) (lf 121510062301325) (lf 121510062301325)) (node (lf 974947) (lf 7453340372176197894166) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 954868679756480523) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 918833286741590068) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834406084) (lf 1103512763743715396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3416479) (lf 936859778536783904) (lf 3416479) (lf 3416479))) (node (node (lf 6375612447) (lf 131948912345099) (lf 6375612447) (lf 6375612447)) (node (lf 4094124077) (lf 131953610063972) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 7969876220142187741192) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 8191291214212866113584) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1630343) (lf 3219847) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 8264952085320225423400) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 8855446079352376918102) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 827433) (lf 8191246158425383026700) (lf 827433) (lf 827433))) (node (node (lf 3288604689) (lf 98965375451188) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 7822257251347178405932) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1103500666028621846) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 855768595756744730) (lf 1728691) (lf 1728691))) (node (node (lf 14563860629) (lf 1008918473160097803) (lf 14563860629) (lf 14563860629)) (node (lf 4094074917) (lf 1080962874132348980) (lf 4094074917) (lf 4094074917)) (node (lf 135804250415303) (lf 7453115184498247565320) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260687) (lf 8191246171619522560036) (lf 3260687) (lf 3260687))) (node (node (lf 10625612834976808796176) (lf 7895963154052764991516) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691405471) (lf 9150593969139103825978) (lf 106115691405471) (lf 106115691405471)) (node (lf 15034212510) (lf 6051198665889813790732) (lf 15034212510) (lf 15034212510)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9150395794262824747036) (lf 1351717) (lf 1351717)) (node (lf 12953567408) (lf 1035933474257403968) (lf 12953567408) (lf 12953567408)) (node (lf 1859683) (lf 6272586616372495335436) (lf 1859683) (lf 1859683))) (node (node (lf 81000833945388945089052676) (lf 963856087935844363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 7527136365566029725736) (lf 97318121808009) (lf 97318121808009)) (node (lf 5973254153) (lf 9150621011627589025888) (lf 5973254153) (lf 5973254153)) (node (lf 16175177901) (lf 909808493555613716) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 12214550539) (lf 12013723795) (lf 12013723795)) (node (lf 16040583343) (lf 9150620983040286703660) (lf 16040583343) (lf 16040583343)) (node (lf 131956429430988) (lf 1103490771497566246) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577650871) (lf 7969876230037792391194) (lf 16577650871) (lf 16577650871))) (node (node (lf 102814874558611) (lf 1035945568885194763) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220062870) (lf 963875885588070464) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769431) (lf 7674539163777948139528) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375389) (lf 8191327237512327004198) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 810742502202319010) (lf 9150449837458353291292) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14161600707) (lf 1035940071327170636) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 7231862344203410636812) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385041) (lf 1080956278874701864) (lf 385041) (lf 385041)) (node (lf 11611234467) (lf 963862685274521640) (lf 11611234467) (lf 11611234467)) (node (lf 42336231399437) (lf 909801899371872264) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 8191291198819703324692) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283283) (lf 864793387331960843) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766697) (lf 837768492777685044) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 1103500667773452336) (lf 1744981) (lf 1744981)) (node (lf 210014640652382) (lf 882809985133166624) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572230805) (lf 123152013983755) (lf 121506572230805) (lf 121506572230805)) (node (lf 11584825526706189451290) (lf 117659958722646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1117015867454570708) (lf 8191102041038283653128) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260711) (lf 7453340386469849055280) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 9150620974244193681436) (lf 100617059360931) (lf 100617059360931)) (node (lf 116561924366530) (lf 1035944469373681748) (lf 116561924366530) (lf 116561924366530)) (node (lf 6913040425) (lf 7969786150348663422988) (lf 6913040425) (lf 6913040425))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 1302663) (lf 1302663)) (node (lf 11068316686594672459788) (lf 7084360466799689891884) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8707854109071898132676) (lf 1103464382010146836) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811059) (lf 7969876227838769135638) (lf 811059) (lf 811059))) (node (node (lf 1252047977422446598) (lf 1008911876090232843) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 12282405043) (lf 954862083089530932) (lf 12282405043) (lf 12282405043)) (node (lf 9003002018649834291348) (lf 1103512763877933126) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211529) (lf 972891874627551264) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 136347495727115) (lf 4228112407) (lf 4228112407)) (node (lf 4362575901) (lf 1117024661198012528) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 7969885227341442498568) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 7453367415764194721854) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11342585993) (lf 3441021) (lf 11342585993) (lf 11342585993)) (node (lf 2751782921) (lf 864791195288076328) (lf 2751782921) (lf 2751782921)) (node (lf 126458200121478) (lf 1117010363385938006) (lf 126458200121478) (lf 126458200121478)) (node (lf 991273) (lf 8191264172823892541452) (lf 991273) (lf 991273))) (node (node (lf 11879456909) (lf 1116991672695062580) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 9150422824656682041388) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1103489671180615706) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 972862187813208090) (lf 958565) (lf 958565))) (node (node (lf 118757323341960) (lf 1117004865827602443) (lf 118757323341960) (lf 118757323341960)) (node (lf 99517816152213) (lf 8855446060660679245876) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 5682263782215928414216) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195157) (lf 7969930278730879074340) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 9150341751067296202780) (lf 1335331) (lf 1335331)) (node (lf 105015911309471) (lf 9150620990736868098106) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018385) (lf 7010429357724455305228) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244351) (lf 7969930296323065118788) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 100066027847708) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581232) (lf 9150666030031676768320) (lf 1581232) (lf 1581232)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 1116978478555529244) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768366002312) (lf 8265006128515753967656) (lf 96768366002312) (lf 96768366002312)) (node (lf 663561) (lf 1117024657037197412) (lf 663561) (lf 663561)) (node (lf 62129856897103) (lf 7453250299084138692628) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7748434236364146507923) (lf 123157517262944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 918834391621926964) (lf 62126769446957) (lf 62126769446957)) (node (lf 131956429430928) (lf 1103500667102363686) (lf 131956429430928) (lf 131956429430928)) (node (lf 991321) (lf 7969903251635556663322) (lf 991321) (lf 991321))) (node (node (lf 837755303000948874) (lf 1117010364661170262) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120705065) (lf 1035933479626129472) (lf 8120705065) (lf 8120705065)) (node (lf 8120901717) (lf 936823494652723208) (lf 8120901717) (lf 8120901717)) (node (lf 3522845) (lf 7453340383171314171946) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202318980) (lf 8855401011470265925660) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8338874188302428700867) (lf 9150666036628746534988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941351) (lf 7453232280287582666764) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385035) (lf 100067101212683) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 1008898681950912552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495237412451287052) (lf 1103503963624030216) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507191877809) (lf 7231862349700968775702) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925125) (lf 102260621656075) (lf 12147925125) (lf 12147925125)) (node (lf 132504104607917) (lf 9150422829054728552500) (lf 132504104607917) (lf 132504104607917)) (node (lf 12544308436063486623812) (lf 1103492972131467326) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3162371) (lf 909834881834975264) (lf 3162371) (lf 3162371))) (node (node (lf 120956816408724) (lf 1117015860944044039) (lf 120956816408724) (lf 120956816408724)) (node (lf 102816351084699) (lf 1117010367546851414) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 7453277314084833198088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195179) (lf 7969876242132420296752) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8486285992611741450374) (lf 8264916056523206393896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 954875284410613892) (lf 9150621005030519259220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 991335) (lf 7674701295563557027852) (lf 991335) (lf 991335))) (node (node (lf 1187857) (lf 100067638861876) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 810742497637990444) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854107422429315212) (lf 1103478675661520916) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 8781541974282720559126) (lf 2007267) (lf 2007267))) (node (node (lf 12282224791) (lf 1035933476472012864) (lf 12282224791) (lf 12282224791)) (node (lf 12550856883) (lf 8855392017465150701620) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 1103503968992739416) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 7305676355290286866468) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 1117019160754192486) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 864793389747929146) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 8191264170624869285896) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 7674737351848366751806) (lf 3522869) (lf 3522869)))) (node (node (node (lf 221195) (lf 3359103) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 100066833154088) (lf 26940786647049) (lf 26940786647049)) (node (lf 581701) (lf 1035951066443415642) (lf 581701) (lf 581701)) (node (lf 16040878251) (lf 8781623033578455236620) (lf 16040878251) (lf 16040878251))) (node (node (lf 14027202705) (lf 102266796335162) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 9150449846254446313516) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 134701985955872) (lf 7583965263) (lf 7583965263)) (node (lf 2007253) (lf 7453232287984164061210) (lf 2007253) (lf 2007253))) (node (node (lf 14496727176) (lf 116554944118795) (lf 14496727176) (lf 14496727176)) (node (lf 134152566636692) (lf 1116991671688265780) (lf 134152566636692) (lf 134152566636692)) (node (lf 135804116066455) (lf 6272568599774962565128) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162391) (lf 7453277330577507614758) (lf 3162391) (lf 3162391))) (node (node (lf 3422904355) (lf 7822194192156302082076) (lf 3422904355) (lf 3422904355)) (node (lf 864796144299262110) (lf 7896161332227578953792) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457315920) (lf 7674512144379207122956) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 7969903275824812474438) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155659) (lf 3260743) (lf 7969930299621600002122) (lf 155659)) (node (lf 15235063971) (lf 9150359765465805717532) (lf 15235063971) (lf 15235063971)) (node (lf 35738356260897) (lf 963875879414054976) (lf 35738356260897) (lf 35738356260897)) (node (lf 123710025179345) (lf 7010438364923710062604) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1400971) (lf 12214951943) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 1116992774421282856) (lf 3288670217) (lf 3288670217)) (node (lf 729159) (lf 136347495727194) (lf 729159) (lf 729159)) (node (lf 130857723052202) (lf 7231817312605183361044) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812127763) (lf 112162400985164) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 9150539918246993887276) (lf 12819243183) (lf 12819243183)) (node (lf 7584096337) (lf 134704670638112) (lf 7584096337) (lf 7584096337)) (node (lf 974935) (lf 7969786158045244817434) (lf 974935) (lf 974935))) (node (node (lf 50031738707987) (lf 117656804606038) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802505322663) (lf 954865387798429754) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061472918) (lf 8191029983444245594120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 8191246172719034187814) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3424597) (lf 1335435) (lf 1335435)) (node (lf 99517145063587) (lf 7822257242551085383708) (lf 99517145063587) (lf 99517145063587)) (node (lf 6644359235) (lf 963882476483821644) (lf 6644359235) (lf 6644359235)) (node (lf 6778560549) (lf 8781343810401557757964) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 100066832744459) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994466657705893576714) (lf 8265060171711282511912) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12175202411205714526218) (lf 134699301470216) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175194287) (lf 7305793440084505690132) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836931262867980292) (lf 126456052146278) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 91882494649641645356941328) (lf 100067638542388) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 6107619411) (lf 909820591069544490) (lf 6107619411) (lf 6107619411)) (node (lf 25502318652) (lf 909817289648668704) (lf 25502318652) (lf 25502318652))) (node (node (lf 15944730714125) (lf 9328951386) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399003) (lf 963886880704348244) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930391) (lf 6272640657369000624136) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293473) (lf 8191246174918057443370) (lf 3293473) (lf 3293473)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794660253702) (lf 8486511165991677591580) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5704884293) (lf 1008922871206723668) (lf 5704884293) (lf 5704884293)) (node (lf 1071983720075411622) (lf 7305676342096147333132) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81605370723245044590002182) (lf 954857684640038923) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 33538124898317) (lf 1080956277062664232) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713566560397) (lf 134699569905676) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124760752) (lf 7453250300183650320406) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136348821) (lf 1116994970222805003) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607889) (lf 8486367063997741006900) (lf 132504104607889) (lf 132504104607889)) (node (lf 117112149942421) (lf 1103496271069052996) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 936857579513495584) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 126450683117579) (lf 2214846491) (lf 2214846491)) (node (lf 855786745484361882) (lf 1080987068085960800) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 7969849198544423469064) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 8191264192615101841456) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3252619) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 7084360464600666636328) (lf 26940786663461) (lf 26940786663461)) (node (lf 6912860231) (lf 1117010363385856086) (lf 6912860231) (lf 6912860231)) (node (lf 7584129065) (lf 8191237151226128269324) (lf 7584129065) (lf 7584129065))) (node (node (lf 2214731785) (lf 963869282075574283) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907596) (lf 100067101671468) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449747535) (lf 1103489670912180246) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 8191291199919214952470) (lf 2023603) (lf 2023603))) (node (node (lf 118209782210711) (lf 954875276826345483) (lf 118209782210711) (lf 118209782210711)) (node (lf 6863008549520194945170) (lf 9150548929844295155764) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 630578716770140168) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162383) (lf 7453367401470543560740) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459926) (lf 819747501627473948) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11732417495893935505438) (lf 963872581550260282) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025162911) (lf 5534689831825006821388) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359035) (lf 8781560010671462629438) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 7822230220953321111580) (lf 12013887651) (lf 12013887651)) (node (lf 4362575905) (lf 1116998268757950528) (lf 4362575905) (lf 4362575905)) (node (lf 123709958095056) (lf 8781325796003048243212) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 42334217707533) (lf 100066027339787) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318121824421) (lf 8264979106917989695528) (lf 97318121824421) (lf 97318121824421)) (node (lf 663621) (lf 1035951066443448416) (lf 663621) (lf 663621)) (node (lf 1941709) (lf 855765297221861396) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 117659959091286) (lf 12013707411) (lf 12013707411)) (node (lf 16040452267) (lf 1035922479141126188) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 1103500666968145956) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130743) (lf 7969849208440028119066) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 117654455762955) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1107989974220161190) (lf 1116994974384062522) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973401685) (lf 7231817306008113594376) (lf 5973401685) (lf 5973401685)) (node (lf 3277083) (lf 8781559997477323096102) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597603) (lf 3408215) (lf 1597603) (lf 1597603)) (node (lf 99517145063557) (lf 9150422815860589019164) (lf 99517145063557) (lf 99517145063557)) (node (lf 14161584323) (lf 1035940071327088716) (lf 14161584323) (lf 14161584323)) (node (lf 7449927719) (lf 891789696731185164) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980775231620) (lf 92368305684520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 954855486690852904) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1103486371437723656) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 7969903248337021779988) (lf 1974385) (lf 1974385))) (node (node (lf 12147925139) (lf 136351656763512) (lf 12147925139) (lf 12147925139)) (node (lf 106114751783081) (lf 7527109350565335220276) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430134467) (lf 1103490772168654896) (lf 14430134467) (lf 14430134467)) (node (lf 16376496348) (lf 909820588183601184) (lf 16376496348) (lf 16376496348))) (node (node (lf 10478020865789331144716) (lf 136347495645195) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584834534455804051498) (lf 1035944474742407252) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272277) (lf 7453232278088559411208) (lf 15101272277) (lf 15101272277)) (node (lf 3162407) (lf 8781559999676346351658) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 1080949679992897564) (lf 100617059377319) (lf 100617059377319)) (node (lf 55531042086981) (lf 1008922871475208276) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584145509) (lf 8781415867995595816972) (lf 7584145509) (lf 7584145509))) (node (node (lf 1433745) (lf 1035922479140667403) (lf 1433745) (lf 1433745)) (node (lf 11068316686594672508964) (lf 9150666016837537234984) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 130306155323533) (lf 1103496267310956556) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 7305793441184017317910) (lf 974931) (lf 974931))) (node (node (lf 1252017190627065862) (lf 963875882433953856) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8855301943827497287824) (lf 8486421107193269551156) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9003002018649834406036) (lf 1103496271203270726) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3482023) (lf 972888576092618784) (lf 3482023) (lf 3482023))) (node (node (lf 2080595991) (lf 131950724382820) (lf 2080595991) (lf 2080595991)) (node (lf 4094124061) (lf 136351656640612) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 8191237149027105013768) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 8191327243009885143088) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 810740298614734888) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 9150593984532266614870) (lf 127008023044291) (lf 127008023044291)) (node (lf 991345) (lf 8781541968785162420236) (lf 991345) (lf 991345))) (node (node (lf 5436088337) (lf 1035926879402246196) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 7896044227642150830124) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 134700509429786) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 882790193923620890) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563860617) (lf 112156897542155) (lf 14563860617) (lf 14563860617)) (node (lf 3557072917) (lf 1116991671688183860) (lf 3557072917) (lf 3557072917)) (node (lf 119311441649815) (lf 7674476113383164837896) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293455) (lf 7674755351953225105444) (lf 3293455) (lf 3293455))) (node (node (lf 10625756950164884652048) (lf 756690505345335324) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 106115691372719) (lf 1035930175722520634) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269340830) (lf 6124985642184786214924) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522875) (lf 7969885260326791331908) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 29140078370853) (lf 837769596718497820) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953567408) (lf 1080969471202197568) (lf 12953567408) (lf 12953567408)) (node (lf 6913040483) (lf 6493947545257412608012) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 85767946993671) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 7822284270745919422504) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 565257) (lf 9150666047623862812768) (lf 565257) (lf 565257)) (node (lf 15906480301) (lf 7453223277486374420500) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 12214952026) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 9150666019036560490540) (lf 1450033) (lf 1450033)) (node (lf 123159329734800) (lf 909818392046288934) (lf 123159329734800) (lf 123159329734800)) (node (lf 1117028512710705334) (lf 7453376403172240179226) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 6862900449933387776138) (lf 1080981565829988363) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362510377) (lf 105565330817088) (lf 4362510377) (lf 4362510377)) (node (lf 8120901719) (lf 882780298318970888) (lf 8120901719) (lf 8120901719)) (node (lf 3391773) (lf 8781650069469870669862) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 774711505958748292) (lf 9150503880653881835548) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15235342531) (lf 1080976068271964236) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526567) (lf 7305649320498383061004) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 1116985075625295912) (lf 647185) (lf 647185)) (node (lf 12550774955) (lf 8265105207707556298792) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 1103492968507588616) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583965233) (lf 7453178242589612261398) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537312389) (lf 918836583665713163) (lf 10537312389) (lf 10537312389)) (node (lf 97318390276241) (lf 8264979113515059462196) (lf 97318390276241) (lf 97318390276241)) (node (lf 48933972369429) (lf 1103503966308384816) (lf 48933972369429) (lf 48933972369429)) (node (lf 210014640652350) (lf 909831583300042784) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572230797) (lf 1035951068658057312) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015911276715) (lf 117659958804566) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 7453250292487068925960) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309863) (lf 7969849220534656024624) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 9150666010240467468316) (lf 127005875298467) (lf 127005875298467)) (node (lf 954875284410613892) (lf 1080980466318475348) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121098343) (lf 7231979437793722482700) (lf 8121098343) (lf 8121098343))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 7822230229749414133804) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 1103466581033435156) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 679987) (lf 8191237156723686408214) (lf 679987) (lf 679987))) (node (node (lf 10256777031044682629126) (lf 105562176782400) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550840499) (lf 8265096207105371308084) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 1103496271471706186) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 999917870841004064) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 136348770959460) (lf 6375596055) (lf 6375596055)) (node (lf 4094074925) (lf 7822284280641524072506) (lf 4094074925) (lf 4094074925)) (node (lf 53332690034767) (lf 8191246156226359771144) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375413) (lf 7674728344649111994430) (lf 3375413) (lf 3375413)))) (node (node (node (lf 756683911430455428) (lf 3473789) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 335911) (lf 918834390816620584) (lf 335911) (lf 335911)) (node (lf 1035945575395639430) (lf 9150621006130030886998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960203) (lf 8781559983183671934988) (lf 16040960203) (lf 16040960203))) (node (node (lf 14026940557) (lf 1116991671687872523) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8265006130714777223212) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412365) (lf 909811794976522266) (lf 53331750412365) (lf 53331750412365)) (node (lf 958549) (lf 999883785980084250) (lf 958549) (lf 958549))) (node (node (lf 14496743572) (lf 1117004867103031372) (lf 14496743572) (lf 14496743572)) (node (lf 134152566751396) (lf 9150593965840568942644) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804653068487) (lf 666607513789169672) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227925) (lf 8191291207615796346916) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 6641602571436743295004) (lf 2617548835) (lf 2617548835)) (node (lf 7084410014100092207262) (lf 9150666026733141884986) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332690018337) (lf 7231790286609372577804) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277119) (lf 8191291225207982391364) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204359) (lf 3539277) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 100066027929628) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1597507) (lf 954875277229064268) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 1116978477548142603) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768365985928) (lf 864783494143279144) (lf 96768365985928) (lf 96768365985928)) (node (lf 729097) (lf 9150666050922397696102) (lf 729097) (lf 729097)) (node (lf 7449927759) (lf 7453277320681902964756) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 12214919268) (lf 1220629) (lf 1220629)) (node (lf 62125695672337) (lf 954863188640956468) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728595) (lf 1103512761730449446) (lf 1728595) (lf 1728595)) (node (lf 136905708437720) (lf 8191264180520473935898) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 837756402512576650) (lf 123151745499147) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 171528109326376) (lf 1080969475899916352) (lf 171528109326376) (lf 171528109326376)) (node (lf 8120967257) (lf 6125057697579801018376) (lf 8120967257) (lf 8120967257)) (node (lf 3178785) (lf 7674701312056231444522) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 963886874530332756) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 7674593209172499939340) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647179) (lf 100067101990956) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 92365688356904) (lf 1417261) (lf 1417261)) (node (lf 1495239061920055308) (lf 666609718516678668) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507057660081) (lf 7453223278585886048278) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295408773) (lf 102261292744715) (lf 14295408773) (lf 14295408773)) (node (lf 132503030833297) (lf 7527136372163099492404) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486623764) (lf 1103500668712976446) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3187075) (lf 936856480001851424) (lf 3187075) (lf 3187075))) (node (node (lf 120956816408716) (lf 1117015861950873696) (lf 120956816408716) (lf 120956816408716)) (node (lf 104466155454634) (lf 123157516910682) (lf 104466155454634) (lf 104466155454634)) (node (lf 1558297154224209946) (lf 7231979435594699227144) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244331) (lf 7453376415266868084784) (lf 3244331) (lf 3244331)))) (node (node (node (lf 73735) (lf 3457393) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 774711501595705384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 116561924366468) (lf 9150666041026793046100) (lf 116561924366468) (lf 116561924366468)) (node (lf 8121016361) (lf 7969849200743446724620) (lf 8121016361) (lf 8121016361))) (node (node (lf 1140957193) (lf 864790088797028363) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 8486313016404165951532) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898083468) (lf 1103489670777962516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 7674755344256643710998) (lf 2007251) (lf 2007251))) (node (node (lf 14429708439) (lf 1035933474257109003) (lf 14429708439) (lf 14429708439)) (node (lf 12282388643) (lf 9150539922645040398388) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1103512765085892696) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7453250307880231714852) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 1117024658043895920) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244527) (lf 9150449853951027707962) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909938767) (lf 8781559980984648679432) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178809) (lf 7969885257028256448574) (lf 3178809) (lf 3178809)))) (node (node (node (lf 352267) (lf 3383707) (lf 352267) (lf 352267)) (node (lf 3288670245) (lf 1008906383364194344) (lf 3288670245) (lf 3288670245)) (node (lf 4765294601) (lf 1080987063388209242) (lf 4765294601) (lf 4765294601)) (node (lf 16040681643) (lf 8781650055176219508748) (lf 16040681643) (lf 16040681643))) (node (node (lf 936845489248239752) (lf 105565331185728) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 7449468967) (lf 918828888695078956) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 134702925594656) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 7453250302382673575962) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 1035944469373550603) (lf 1269787) (lf 1269787)) (node (lf 105015642841255) (lf 8855473082258443518004) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 7453340380972290916390) (lf 3211543) (lf 3211543))) (node (node (lf 6644129827) (lf 7895981168451274506268) (lf 6644129827) (lf 6644129827)) (node (lf 864796144030826654) (lf 8265096213702441074752) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 7969660049559096819724) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3547567) (lf 7969930297422576746566) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p34860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c87851a583aa43428d1c07f02ad468607a81c2a33f45640f9519d85ee430a8cdc0fd2331200e401880d90da20328ccc0870606036a8cbc33f01b546460359190a32b14343645193800a01c28c8c30501b5463e156800d0311463601a80968ee31dc4063518b8ece031a8c4c0c70ece21ac3e68411064908f611e8242a30f03a48684a7387c629ca8c2c8670f0243a28c1c05f04d600e4038518187560f9a8bfd0f90fa111c62158470a2fb0bdc8bdc27921a145e6073827105e243428bbc40d064945d617e90d180be441442087b70482003400290d0a20b017c3ad878522091f563ea90c28fef21643fb47e7860e1f9a8b9c10722e3073c03f83ab031243a48b7d0fb0f1945b642087c2a2d3074403e9168a2d7080c173480b8ff6202a8b4c3e703121fe44208790a227444c06347698ed2031a86ec3ab018e43740c45123a24607b28b3c0cd0691459687c8760854b0eac15251638a4e17542de50b580d642d28b0c1dd22bf0c1c1fe515d80fe0a928adc8810fd321cc3f45159a1f61e8a8abc8590f8145560ee915386220ff28a8c067009603e403b514f812645363e188410ec9452e07a82db0691452604180f505b61daa8a3c30504b545161ee8418a16b0c1485a51438b7a220441bc873106d450634c8644a27f43ec3df476f8ede031a89ec833109a2212412c873104944ee2d4860ca2730f2c1a983b0a26f03dc36450658f764194190513584a60e3a899c7070bba1ce23f3c1dd08011d463a887e6a263041c0ab512f81e6444285dc0cd01a242ea896c2a721b7031c86d87bca25721ac3dd51298c0e1612893c1fb0c660922892c8670f65448e3d190f990ce1d5a872c06304e243920abc061018e43e40ab512181e2031a43fc87f0fcd0c8e3de910106451d7e436875ea05f42fc19148638db21c9c8178862a23f21f439c511d8de6429443ec727205e21f243ac8750e4d446e07b876b80a602a23a3c0c70ed61d1c3d98246a233089414c510b80fe018c0fd910b054e1ec488bc86d0f794456031910aa2271d9c435875ca223020c02480a894272814509821d1499443e0f0806901b544363b580c6900b219c402510b83f6090a3eac7d50f69442606f90bca20f0184879510580e2000c0a7510381260c843af910190da1f3a87fc08901b543f687c80c6a1f7219c3c050f98f02219c3b547d5a0ba053a3a5c74b0fa943de435877c8e8701843a150f580c200e407390bd80e2031c85e8752a1e7031c878c76b0e8e1e040a750ef90b21e3a876c0c70ed61d1c3d990c2a18f018c86380c6a1d709bc86150e9820e053a873c1cf029d439601b8070a1c7104419050e190d61eba86fc86d0f1543763c590db90da1da239fc73f0f3e07ba86cc07f05de104407690d4a18f431c3b750d780c609bc208824103da1ebc435879ea1ab07b406390bd0f3d066e042819a8e87041c06387670ed21dac39f87430e8e1e7c3c5878103de062c2ea8150a1a71e0c42c87b4a1a3053c03890cf8efa21ac3a9477590da1dd2866c0dd01b5432e04180daa19301840a750c7848243163a587b6847b1edc063874b0edd08d611a801b0479067e042819ea18707ec120419f8226067a860c321217f031c3e690bd90d61d9a85dc051015142e606680cf080142de0358311216b080412d485f80d60c44100825c8e9f1d3c42f50b38bb217f2858c04f20751c8e042819e87f707942f643f987f603641fc45a38dfa168c39150af8416083437750ad8b6241fa855c6fd0e5d42a603a817aa14f05841c950a58e061ce2851c13910e31bfc43850a18e1e1c8637d87208ea31d44437c86f0e4d427e84c85fca1171c24234856090e30d541bc46018e4e18048458870a13b1c3c83f509b8bfe4266423874d8e9a21c43935097a11a17fa84ac2050061424e09c90918df60d5c1bc508f8bfa4236412908b90e6211a844c13b0379421e37e85290b4a173409d854ea10b13d436050838dfa0d5c0a08378a1031c342d5907f8df61c8a413c869104d20d641a887f0f2941f608c86eea0f71bec3858720a0f320f442687eca0ef208c83ac87f106941ce2b08823105b21fc41647d990d21f62838c3470666036a837c30d057941b637b858f0a4214f2835c05908bd3d562bc857102393d2621984ac86ef1bfc1bb4f479e8e3d242418f549e8f12642438f46a0d341a46f084831ba941a624c84871ba5419e19187af20cb21ac3e6506383c641862bc85ea8fe321ac3f8505f80da11cc3888470a0bb21643c1505b86ae0dda82cc72710a221a443a4205840a081c377505780da11ca82ac06d08e1414e38685e88e3f01b438f870b0e1a11da828c6c10d92413e18480da8a670444299504d8b8e136a825c6e30dd2160a824c5c709bd411e34b872e8e4b1bec392504580ce03e414a8076a08704bc11480308b0f0c2435644ad811212b22c0c5870dca1602302c6050e5d410628e903f819a17b281bc089085a40da81ec06d085611ca81dc06701f601da81cc06708e540de26084aca06b173c39750338b7640c63938835205f21fc437502d84120af2815c2cf20531c9c3e3886110ed409e2e3872ea04b1bb437282530725408e31f9018a04321fc43e501f8236066280ec52b0a5a00c280dc3c9075d4066104830b04c5405e2ea90158a4e16ea809cc0b0b26304a808c31d059d403e28185071865) (ReplayFast.packedGroup 6 0x40b22a7c6fd0a9d05a603481688157020c05540a9810602a22aac6fd0aa9154637e85508a9b1bf42a645538dfa154a1bcc6ff06f10df637f837ca03f021480f4199810a06620cbc085032d0676042819c88eb01b423a50e58e1641fa82dc6ff20b5430e2199054a03301ac80c47af899e1cba3b3c6b31f1e1d5e18a80da8a171df43b38f7f1f6a3c347ce82f100fa07ec79b80ed0a16396c161826f08224192285cfb51e6e03b478681c71f3a07ec03e82f100c6020c3d78dc304e21e04751805102da3f8c2089065057e126c7f080f70a1602a43ab81a110ce1e8c0f65065a0ca0a9a3c0c27101da0bc403187808f5f020c7da8f3701da3c340e38f9d03f601f417880f3009205ac7518411034607b43d288590f820a9c15f9111015a1e462e781bc8f0343943a9886b0f5e430a3b3c7910ece474c17987811dfa364c70f8eff1de609c403d82c303f60a9c3ea914e8f0307443c0806322ae36dc7248f2f01d209c401a840d034a448e8918070a2af01f417983ab03f60ab48e3827122ad471e1798d9b238e35b23c0c07d05e63dec6d78f291c7a0eac07481a5006a0b0c3c051d59af2069c6b647678f221d9c8e9cf051efa1ece7cd807d07560bf40fd87b28f8f01f408281a303111d9e3c8877d00d20bcc3b38eff1ef636dc0e880e904e23cbc20687c71d3a0144085816d1f56105453a829723a6475407b849b1f51475604180a9015a068434790d70d1207d48e751d381060b841128689239f18840185185899614623e3c0e90346448c87247bb8d1e1cba3dbc8610f8d1d9e17987910efa1d9c3dd8d931de603a413881cb081a031c745816d1e3a46143db87af108221ac3d387df03e6446e2cf83a28f7707ec03f82f307561ece15687bf10ce1eca3b3c2f31b5e3bf479480e903a20eac20691c31d3605b424f8f8a818f10340e5827101d207ec031807f05e6020c87287530eae21ac43387670f761e8c3e880c7054e07cc0f69177057e0b0427f81a11df2446c78d51c3834644023d9c7b3230b018c8e290c2a30303a487247918f223c147be87bd9f360bf403e81fb07560ab43de886d0fe607448e191808f231df43c89185239d47460b581baa39f3cbc8d2c40d01da3bfc0e8806305e609bc0b58e9d034607b43d187a510ce21643d987d3048e1964192518585e601fc0fd91a5230a387c77982c3054e1ef443687cf04de453a8e3c0e3058606943e151b1a36206940d18dfaa36338c40d38e948f8701fc1d582ad0f8621043b291050006024a8a7c2f3229d46960fd806305e6461477981cb01da46928c7c7b310ce464a8abc7bf10ce1ecc03182f32185453e076840d0641441603f81d10756455c0c4479185e63dec77e807f03a20eac79480ed21d638f416181a505521f0c42087650f22471a875c40d01da0eac0e882f301e643ac15f9111034244060f6878b80fe1e943d0885910da1f043c5918ea1d70bcc1d580ed081a074403f82a90f7a21b43d0816b03da068c74d47d5a2021ef23c0d14f05511df6882877d1efe3ed47ce8ecd1e1a041c0e782f100c609bc3ea477d8efa3c147be8f9b1d9201f41d582fd03f60ab43df88670f0243a23bec77d236243ac77f8ec71c92038c797840d034a47360e890e922b207b28e3c09300060622875c1fb00fe018c17991851c3e0b0c15390eb0f7d46c61798f7b1dfa3b1471e807f03a20eac08382c305521f0c4208791031246a60d28f288efb45c48d88eff1d8e074402480f305e6019c874877d10d61e7c3e68f2f01da10340f681a122220afc8d48320a363461475b91b101da3bca8d8c1d503f6018c1798ef3234b10348c990eb90ce1ecc875519380fe03cc3d187bf03da0a9c0d082bf222146160fd807f05e60eac15687bf10ce1ecc03182f321d543a60e8806321d145c677e8ec500c207447bd83ab01e60bcc8b881a10ed646143df51719d8a041c0309170a20b44148e68f0c8a1703a4038803b1faa020c15f80ad095e132c7f0850b090a126c7f28fdb1fc601b42b48470904300bc11d447180e200ec2388fd48a1746c427285f90ece21ac3cf882103e60c742854473803e00b42395105a34a3df47bd8daf1dfa1e0c762476b80fe020c15682a903f20afc3b58f588f070744074805f075601fc17990e90efa1e0c3c0886b10b2219c3a991050f821fd415483192301441602f807f220a21043e191930559469617e91c71b263c1475b80e904e246928e3c2fd00c601f40e891cf075607ec15687bf0f7a219c43687b30fe6430c8e39180a39f473c7cd447780da11da8e7c2fd03a23b1c6db918784e2461a8abc2ad0f1f455c3c747f990821fe28e4c2fd00c607448c091c92185471613791c4a39b3dfc7da8dc31d9a0bc407482712397073c86851c98f66219c3fa51c78812471613a8dbca38710242058f30902b1fec40a478990d61e22890c31301b51cfe0768081224217ec39f8766829f040c0a751c1805a006422d50138e3a404a03bc06700ed46fe5d08651173541160269044a37b00bc22e51bb82d616128dcc201046d46de0af8584a1b7436c15651b58be607ca8d9c6af0a3909260318248a36303c427280c68edb1db4063512189c244828b9c06322e546be07c80da9433285c1f18a18a35b03f406d51ab8abe309a889d113012d46a61328076a34f0eac47e477990b21de2878c05f018e)) (q (ReplayFast.packedGroup 6 0x47a68ef8ebaa3cf0c541ff51e599d61cba82cd0590c51478e015811506f208ea8f0cceb0f5e3b7a8efd15721a6439a8edc1fb05de440e15387bf0bbf4494120427b9e52177c881826504f63d64026841101da071c17791851c7a06940f687a10ebe445c16191d981260014153518581e601da8bbc107038e45dc3b04877a0ea175c2dd45df9e5203b42ef8daf10ee03b40e3841122263d6402991d71d36476415f91db00763e048c281a1015203dc8c78f88a3bb1d4c3ac875b0ffe1e943a581f309fe0c928c2c41101da0bbc0f687a70e960c943578053231e46128edc05f01da0bbc03f807122461d4c3ac875b03421ffc3d2874b015207cc19280f709fe3e228ecc2ef00fe0c8443c87d1000a11c28ebc1c7034600dc89151d3885611628e1c0f7234b132c056518f893612147c58f85231b15248c5c42b08b546167c480f7230945e60fc80390f55177e79480ed018e177c43bce3d034a104416182ef00fe21dc0028878a2e31a44173514d807e07e4049914d054d177e79480ed038e0bbc04180f3082245c40b58ec5020e45e415f912f034207b43d087a721be1d2c0c585df064945e608380ed0822071c17783210fa245de87d90c8a2e33ca4208804901e603b40e382ef1d36068c0f687a70e960c84893c2bf0f2344bc3b3c7910159177e076841103da1e8c87d806700c2054486c85df1f1a07943b3511b857e0684897511380fe0b040fc8878a217439c7625105a19e01c2881c2871b5d43d6875872e885f10c421786eea1d7014c17084d301593ed6170872e9a6303a41778039058207e43d5c2a70f7e11c687c8070880f0bbc1608043055307e41b782a7043e1eac3df40c78552018c06384711f6a3c147cd8d311ca60be41d581d100fa07ec15687bf0f82445c89290ef0fee09241f387051e6206940708407031a1da42f1869f20cb21f439a450b834e4042238c0c70552142c2388eff1f3a392479781d1081a06941c6826f20ca36dc86bc035224541961378e491e5e103477f81a501c607440b781ed1f561e8c3f08782a087212c2fe487b85e221ea3fad0c50eb601c23f9c81d100111c615482f1018e07ec2388e1f0f670b0c3d982a688e307ec17884710f671efc892826f04811df6892915688e30ab415383ab0586396a063c2a90efa031c7da87b31e09031e3be82a9018e3bfc7ce8db703a209c40748f2f081a21748ce8ec71d3a01440b68fab09363ea407b8471000a448c03881a10eb61fcc054447185e2090443d90e103421f3423880a88fe71d2c238c2bf229d031e154877d00c6142c0638dc31e6e09c4074885d0f02455c7668ea3218a01a43ad816102da11c47f184891fb5031e0fd82f1018e09c46cd8d93081a1ef61d591c7055a445c3f940c783f60bc48ab87b10f6a445c3d287e3055a0eac6c98ef301d2031c206885d03963a2c75b816d03e6446c78e477d85521df47da87bd1e091df6154877d0fea3cbc8d28f9c8feb0bc40fd87f51e1a3bcc20681cb01da09bc8c791568feb09bc3fa5011820a21a23fac1fb05e2455c3d89117055a0a9c1d582bf1e6e44bc0e38395834221ea1c6c38d0dce0e523c1c71d07450aa677e8f7f1ef63df41d582f90f0638f416182a90f821fdc20491c68f073bf47bf81d11ef60be41d58f7d0106410c6d780e90f063b140348f29081a0f9c80887f50fe63a6c3f0911700a2042c15682a903ea07e415f80311eb220841b48287073d410e77e8f7f1ef63df48b890eb1e5140460e391c290f703b486b474383a61d0a43cc2ef20c91f0e17c87c290430074410487780f6440a439c07b222508f6031823c8e8f018c3a3486d839243d2435c13d208521a617c9104854b01fc152486785e645da432c065224d1c7e37d871e829f07240a7486180da46b242ec1c922f1216e03d918c90b30bdc885407180be01c2314c6f50c51062603e81888483018c120409780f6025a04cc07b01310aae03f82aa854f01fc153418b80fa062a0c7c07d031d024e03d8092894f0204253446d80ca11b20c6c07d0319091603182448487018c121424780c6091a0a8c06102a1054e030815282ab01840aa44a58102129204ac07b01290dce37c83728a871bdc2a145418dee150229fc6f70a7d0ab603f82ac89530204254453d8dee14f2154c07f055121461e99010906321a4418484d90d221423cbc8730f2d1d1643387448fc3219c3f047ab90ce1eaa3bbc8670eed1ffe435918a8e7b21ac39e47fd8ffe1ff23f7c7ff0fdd1f763ff87dc8f971ffc3e5479d8ffe1e72425c84d109520f6426883c90672134419482b909a20aa40ec84d10391e6e426879a88532184214481b90c2206a429c86110a51fee3fd885c90871fec42148419082216a3f2c8410fc91eb642087ac8fc721643f147a590b21e923a0c86d0e811ea643687a88e4f21ec393480190f21c9a3a4c8770e4d1b6643286d88853200421440138e92004a3a2c74500251d063a080128e7b1cf4009512381ce017c89151c78756074417c83e6a33b017c0e380e904e200dc0d19122a2af018c8ce50e7820e018487350898b9a42223e3c1c70f8d451e03591468b471c342d1506f810e41ba888c0fb0a3902be04180ae815b020c056437b8dfe0dea811c06b2045096e035825a84c701ac131425f80d6097a12ec06b04b909860358260857b021c15e502d810e) (ReplayFast.packedGroup 6 0x1e82698c04d00ed1eae16282a8872b138c2728fbf0af23f1a170c04306de049a165c42f08b509ee13d82e104de3bfc0638f2f038e10441658db7072a392427cc035034a448a1cac2f104de03b40e3841123963b1c8ce8e9d08e23ea4095839488e3126c0b68faa872b03b407b8395034207b489187a700761d2c7d1832109961eaa1cac0f7015202ac15f84cb06423e8c3e8803b08e10b2e7978eff07ba0e5477f8f2f01da0bc413784111a62439c76381c7034a07b43d187770f421d7c86f806300fa1e7c3ff87a70e960c9419082cb034a05ac0b78e9d1f56041401e9229012a04a43f584f90a76206c25c43af8ea20eba1cac2f104de104469890e71d8e07840e380ed1c92020c079816b1d3a068c0f687a3224a0e52698c1c701da1e1487b874b0f3e0c840f682bf034206948978e4890f310ac82a47b385e218bc35986a2825701f4031803300a2014c02a80711d3a3d7c7d18755020a07dc1b787750f521d04095844504451e0630d86488ecf439c27fd0d3048d13f63468688872b091c03380db062a18bc7d742e184f607ec17887b304f60b841378e1f03f601fc75580ed0822444c43c8ef9057e014c1ca81c91d6e13f46c984ff0f0203dc3b38f1a8f0333e405480ad03721d9c3d78f1a8ecf05b469844ff84de1e0227ec16b00fe21e415f912f22263be402980f30ecd0e56076826f0822444c77c805303f601fc43c82bf072a364c27f8e8b09fa03dc78d8ea9093601c478e803b090a3c4c8c68f1689ff03b41788063006e460489187530eb21d6c0d087ff0f4a1d2c05481f3064a03dc27f8f1a872b09bc0fd80ed00fe104443c82bf05e20e548974eab85c23bca740c2bf22051e063c08e8a9a63126c78e47819d5e460234ec57908e90b8613d82e10d3a09bc8f68d311ada1e046fd816d093e39ca698c26f23da071c6988d5782d646c2698c26f01da104417891f503d91a76170827b018e3d3c34e82710106071c07681fb00fe3a040288eab082221e415f84fd019603dc698849b1d523acc038803b090a355c0b68ff320123ff421592229aaf3b4476c918d1dc134c676f810b1a6205b48034d319aae09c46988f6f01da3abc038803b09123fc47fd842b20be462c018854704093abe3a98eada1c2455a27ec41100a209c407682f100c602a405681a1037243640f691230f461e9c01d91250e96445419284670c5613f475684cb099e35143974ead9fe240f47fd4eab84e2477a754c2f123c93a061388d31038e03b40fd807f05e2018c20891df233a21e47408e97057e01a40298ea901ee3ab424d8eaf1d663ac48ee8eaa9d6703b42fc91fa9d53104404180a9015a068486c91231d6600ec2658ea88d3b03b413784112226368c02981fb00fe21e415f81c723be360434e81a1034602a46bc80f71bb205b46ed85fb23f747ec0f951efa3de455a34ec41104de03b4178806321b207b43d187a7224a1d2c88a83250c561a7435792031bbd3d3e170827b240248b4137804901e647fc0b582bf05823afc89780ad02723d3a916c27b04de477c13d522ba1f6439a900c0f304f609bc900514d858a4532914c1050f8e049c913c353075d12de25b8094a44b172c2a7427b9dfa09ec7bd52238af24152910c0f705ee07ec031803300763eec26580ad057e0a9c42c91170c561da481e84671f7d487e2fd81eea43b00dc90e5209a412138c0368fbea43b03ac90dc2f724334794038521781ee06e426680aaa3cb47ac3a94eaba3ca12147559215885615a482a52138856115a908c02f08b1483e10282369e9f1a3c7a7520d8df61cba8acc5f70ab607bc8ac8150a0cf0bc431786b320ce090a904c4e5241207947e3520b8abe0542904c4e72409481e31792058eae3f22901c3150d594806170827b03f6012490091f9857e47e28ffc0ed03f647fa900c0ed23ff01fc2088878a2df176c2eb815122de062a759cead09ca139c7588eb323fb07943ab51fb85de47d68f5879e9e9f1a24311823a85c309ec13782e08f570afc05642e184f607ec17782e101d23d3c3d58e30a3d707ec8f547ab858600d43d545498a92116a8edc57908ed3d3e170827b23ea477c75d91db01ee3d340b6849b1e9d476e8ef8ebb1a623c9c029816d1e9e476c15f80a9037234c4793805323b60afc0568d0509361ebc7a6478f83121e3c15651f585c209ec0fd82ef23ea3a528fcc767015147de102823aa3eb46048f9c75323d7438412051e581d24604038803b1d510c7e3be87be85c30b840718e3105c202dc06e827b05de031c0418d9b00ce479442c9115063e1ee43fd86a31ea60c548f580daa3cb019c31586310c5e3d147a9831508ea036c0af91e8a2db133c0564f51a3be47923b2d1df1dbd101e34882e485c309ec0fd82ef05c238c46cd82c3054e45b43b284071c6246c47a88e94a3ab35b48ea8f511af147c63fe8726a3df1ed43f1839ea3db477c7044f51807a024a170c27b05c2366c203c16b23d10b8613d81fb018e366c079804905c2449c191c2ef06460a9a170c04901e61e4474a84071e4e07ec02480f300ce020c03182ef00fe0afc1708859054e1efc8b691eb23da47bc3b780ab03a6073c0de8f511d76172483186311e8947be08280f300ce341404191ed0ede074c0e78f511d761cbc2e384d120c63cf47a2804508421d128f6c69d01b60c547a951eb83c2))) (q (q (ReplayFast.packedGroup 6 0x377c35e878c9a2f0bdc0fd8d17034244bc15f804900ee07ec17b82a70f7e449413291569d37439c7664181818e011418481811ada08cc16f868683030bdc0fd81811a2f396c8d883ab055a1efc87d90e902d638220c0c1a1030113460e881c71e6d08ce0d0912f0152366c02881a31af106068978049065201da063c0451dfa3dec0638daf030238f4119830723523ca47c584d11a2e03f478b4d1785f63e3c0e380df006a345c7a787530eaa1d643c4875f0f4a024c0f782bf058e0a8c1a68189031a21bc35e810920ea3e242fc85ba89a3011477e8f7b018e36bc0c08e3d04663ca47c581c723520c1c06f914d1eb23b1406680fd1f12037c01a84d10922121474d8f811f0a041402d842b0f4211643ae84af01293b160228efd018e36bc0c08e3d046646a406f8f29038e00d402f807d1d8a1d4c3aa87590ffe1d7c3d2809503de12bc2f984f70a2e3e22762cf8b038e46a418380df006a017c03e80711e9e09947c78349057e024c3ae87630ffe1e9427984f103de3e347c285f320c645dc7624f8b838e46a401a8403051a448a7bfc6bf0e5d3d3e0388265069e1af478bc49d1f11346630b86288f431e2478b428181be00d414680708467031c6d781811c7a037c01a8f7b1dfa01147bf82f907560744140914d04420aac3c58f590eba09940498095057e12bc1198e9b09a23e2407e8f2903de17cc28b44d180ae12448c78f80846708843b981050a16049c09481f506d2111c119805b1f010a0677e8181235238f20c0c0c71b5e346402280f503020994268830705023d648a480530f41134677e8f7b1e523dfc26880c71b5e039c76844d1830201140638daf034245241408f588303011407a8083018e36bc77e8f7b1a323ca4073818105563dfc18384d1007200ec01b8f591f023a6c8a490eb03721cba268c0e700e21d4c87b910f221511162e5872e855708843a9807100060014434422187560be43c4912b1e9e0034156418181ce03d402f807d0342068c8a48e9b1eb201440fc8039015202ac03882bf0ea61d548bc90f722561ea417682f9055608847bf83a50306060439e844507fa0784885444585be346419a872f0b96134455684451f013df614d83489edf3a7c1a64f4f875607440c44f3187fa3b261ff835d0789031e02280c705063b22768c2f90756102c7684f1783120e941fe4f0581f2012403b47c787da036a13dc2dd0d121bac10383790471031e77e8f7b1e52031c71e804504f63b223d7c027111604e411c427b81c2069401f82c5229a024c3e387611d3643ec0b5910a818f011477e8f7b1e52031c7bf81c701f2019c68c808300923b847ac81f904f602d40778f891ca63e34782816b02e2485c7628f8b020e156c0a8877f222e0a9c15f87af01593c1668c8ee11eb2012407c8e9b0086449c1544e53860e07948d6427b9a323b847ac8083038e03e40338e5304f60bec7c787c71d3605ac0b88ec51f16041c8ac8f048f8f07e4082804306de0b843b9877b0f121eb43e382a3043d3b86024830701f20a548a487a185b60d2c0568693206909ee7298083060e071c07c80670f423a6c0b581711d8a3e2c083915904f51e860fc8049038e03e468b810500860dbc170878f05521dcc3bd877507520afc87b87890f5a1e84056818b044607bc4379075202e189c0a88f811d8a132c0b78f890bf63e2a729c083060e071c07c80670342068c89791491d360afc7ac816b02e207e47628f8b020e394c06282fb1f1e3b84782d1fd1f193b8608381c70ab617dc0a8877f0f0e445c42182ab03061792729c2a70f7e43ec0a8855b04f709ec06d478d8d5a1dae30d8688818f0be41d5840b018e38f40d280e11da1031e20583ab05f203e43b580c71d3605ac762810722d1031e02483ab020a1f1c72988690f1a3d640fa80050eee0a54063476b88160eac17c81a10ed61f043fb91c69da3071c88047ab807a1eaa764d0451eb13ac614a914a9d3f1a4c3974e5383f20be4082804310d2446c154427b83ca3e32063c12705b60da4119404584f63c147cd8f7d05ee031c0228dbd238a477c7648f3101ce3a7c729803524313a7e75880f71f86487424d8e9f02da3f12758c08301ce071c0f0806900fa0bdc0318ed11f7e3ac43ff875300e248842428fc29da3020c07381c700fa0bdc0318ee11f86488438f80711f921d4c76887fe9dc3039c0e3807d05ee018c90490ec9dbf042c0b44ed9806e01c2768c2f7018613cc9108fc700e21a743a9862b1d67438488a471f83c201a43ab404584f63df413b827b1e623df47cd8f05018e477c764804501ba0384729816b1e0a01240418f9b23be3b240f08067240e47e442c448d83f60bdc031804305c21dcc870873d222a107c1cac62b20ad01167be8f0523be3b2479881c700fa0bdc031816b02de3a7c7e2810503463acc0dd804502de3f1407d8fc30bf6123424081ef1f763efc3cf842b0ffe0e5482a404582d63a7c0b78fc51d66394c01e806705ee1c7c02284871f7d1c7e03187690ffe1dd43cf81290b3207ba022cfc50e3a0114014871f11413ace0f0806703f60bdc031808301e63acc7df80450ffe08f43cf862b03de1a742fb8fc6808b07840fd82f700c6036c18a8fc909e63f1c34e85790c56415488a841f08561ec43a080451f753ace17b806321da3ac627892049d5707bc04a8ea98ebe) (ReplayFast.packedGroup 6 0x460c0388ef9006600ec16d80ad1e26132c24e8f1a824f09d40938eaf00e200ec01a8e6523da122c24f8e691ce610ac2b79054824f09d47578275230601c401980f5060e049c8a482db015a173c041849d221e0bdc8e591e0824f03d40418307221e1232084c013021201140638127025309d40c68e1e824f3c3409381cb1de5049e7868ef304ea03d417b81fb0816455c3d887b5218a445c3d2875b054e07b403882bf034200cc05441098026031c022810901ea03f40938fe104ea477c292849b1d9a3a8c0b68fe2824f134417b81fb07560ab413a81268213004c063827509a2031c00982f703f6042409382ad07560b1a093c2f700fe018c3df911721f244943b48071222a00ec01a84670c56399481e8e688213011406380130252042417b807f00c60aac69e81270a4a3a8c02880a9015a06e42ed86bf0ea643843ff91150c561d0c7f384f309e23f9434e8fda8e870c247b746bf9a7a01c401d90f51fa9176e02280c700260aac7b18eaf2305149601b921a89a71a3c3444109880604248e48e5b09f23cda084c40305ee0aac79b91d71d46049c08442ab85ee07ec03f806307560aac15681a10f7e445c8a490f9224a1da48c18071222a00ec233862b1ece40f47b542c79cb6063601a921a82530bdc0fd818d1d9a0eac15582ad03421efc87c918300e23afc01a8128831b0bdc8e54129a2923822093c2bf05b645e47b141099a7a014405480ad034206e4891872f0076134c7ea4013818e011400981271b2606340848eb701f20784033830705ee036c0418e1f02523be414a816b1d163bcc0418e1f037606a444541298f5604a2084c109031b09a48228ef8821304240e48ef2821303e4033830705ee07ec03f80630212063477991570f621ed4862911720ba1e943b782a702aa07bc15f85db06923c7c14a81e51df2036c16280831c3d063620185251de5042607c830705ee07ec0d0818d1c3e0b1c77981a91d16012c8ab87c30f623be488b829502110b1e0d0818d1c3e100c77981a91d1621dc0b88f1c831b0bdc0fd8e81225d049e09380cd01f203d407e8d6d1b3637640d282c71b0209dc0e382f723d606343cf84e309ca07bc6e88ddd0be64182292c1ed0efa1e8a163c1c7060e0bdc0fd81070f1e0e941fe81c70a49049e13b82c71b36071c17b850b1b0207840348307219635b40d280db00521d0c3c5840323d60d343cf812703de05b46ed85fb1bb21afc35e86868f17071c17b81ed0f46449488a862b0c62415c6e8474385ee07ec7404127802e009c3b9875d1ada45346d18d7923aa041401e82bf024e0da411d450b84ee477a221c6bd1bb104260848348858f0bdc163808b0886142c8a6827703c20c1c3a184f780ce0a5402684f701b51d0e0f08067060e036c0b5816f03763dc438e8493090e22847b38f6b21ca40f2285c08b1aad110e17b8443229a09dc2854619802e01da292c4030a4a07b2285d045091913de44587af037512368ef8ebe8887022c0d291b11d76012c76242c7858e13dc22184f703c2019c183807f1aae036c0b5816f037637ec739888b020a0a5471c848d090e39a227bc1e100ce0c1c86542c7858e47b4221c269208a38e2163c221058e110c27b8ceb1dc210a227bc4f70106019c18382f700fe036c0f2850b0e86041c8b781ef0a4b48ac3d1450b9ab209a47708f7289ef3414770846b84d23c9a221c2f703f606841199149057e0a9c3df90fb21ce10a61348ebe858f020c1108067060e0bdc03f806323be036c87681e51dc613cc2728ee50eca1af488885190b8e4782110c1c7039e3aea0c6c2f703f601fc8634109857e0a9a009c0c705ee07ec03f8063008a004c07c80f501fa364c6e18d9b1ada13446ec83ab034a1e2c3c782ad044207bc00191170eba1da427b80948027031c0848f0d1b263bcc0e5850b1c3e004c75b82c7081607b40c687a2858f06a4094c16b1d15004e2858e1f1de6072c67b82f703f601fc0318eb31d1600f40d4814f02061dfc3c2905d00261d7c3ba9117218a1db48ec80950252092416384430a4a186423584290e913ace77981cb02e23c74205827710ef455c3da905d0f4a1f8c0aa81f30b2a0e8a3e1c2f703f60b1415387bf224a345c8ab450b9de6072c17b81fb0816464c0c6d12504ee455a0c0c2f703f645248978ef9057e09a48814109818e0bdc0fd807f00c601140c084d10bae142c65a8dc31b360eac43487c30f160ab408482c703de1f0488b90ef0ed221bc43b818c8a170bdc8a6850b208a3d8a285c1fb0a1645cc77e45d781160bdc0fd81a52362366c79b83ab055a1efc87d90e902d63aea0c0c0c705ee07ec03f8063008a06042688eb31b8635b46cd83ab22e6020c3c582ad1b0207bc3e0911700d217cc8778769031a175c6ee81e320c6036c6e8830909e2377a759ceb31cb63b447184eb3818e0114794816b09a23c5c79b804905ee07ec75181051d663f9c1848f4f224e0a9a7a7c7bf0f821ddc3d282e103da3d8c2018eb09d673c5c7518105009201dc17b8265052a3aca794cf1700923b147664f1783f621a48b981051dfb3bf40b58ed11d293bf67688eba9d673d8c170862f1d661dca762d1df1a2f099403b4181808a031c17b81fb00fe018c0c084d11a2e370c6b683ab010608cc15682df0f7e445c87d876921d2360403480db03c6377427284f31bb2)) (q (ReplayFast.packedGroup 6 0x10c07580e701ba011408480511a0a088c7a641098026010c0638045021209d4183808301d6039c0fd80b1016a03740318e951e9a041401b91e903c21c7c4308f531e8a18cc88a88590f620afc3a084211e7a01548d241098026010c07380c703f602c405980b500c6011479b8e950756041401b82ad0f1e1efc0d091250e8a452420f8f2704d64454231862b20ae3d12021c013018e01140848d9303d233e406e804900863bcc07782231e35010e0248221024e3c3467c8ee11df23a2c02180b501ba0aa415f8128824f07a409380dd1de603bc78d8181037233e4025818883d3387c0708ef28257040c86441279d163bcc8228ef908160dbc13491ee8213004c06380450212049c10f81e904ee05ac095421f824e087c65b805101ba366c0778dd90447485c0c4c1890e5d087e028822102d6087a110c0dd1a2d087e06e805123d203bc3b292171ea2062616f916c824f049c0f48307016a03748d8821f04ee04ac0f084f70312038471c818d1d5a1dca0c4ce310f563c9a095d1ed01c247a2093c30703f602dc05980b501ba020c0958cb51af204140938d9b0f1e03bc1d683a91bb209dc8ef8d8100d2078438f8e5310c2377c6ee8dd10c6644543d887b921be202c0c585e10b6e1cc4236842710c504ae06e80491a2e037405a81fb1d0204a602487908213004c063810902520624110812b03d335b40708d9a831304a408480c703f6004c05a81891b86366c1d582ad05561f020c4c05101ba04ac68b91df02d63b32095c1fb016a0eac8b982ad0f821fdc0b5827b1d7504a606381fb002602d42eb81291c62396c0f487bc825301140638013016a04240d091490252368c134812a825302d406e8233057e07ec15387bf224a175c0d0816b0252455a084c0c703f6004c05880b501ba0114084818904460b1c7518f37020a03bc7f090451ec609a402481fb00c6010c15482e1057e1dcc05690e10e7a132c88a841f1faa18ac81c84211fb50b1e0fd83ab10d20ab408287c11d2a0aae3fb827b8816471a111c21f020a21a4110ce5b01c23cda10fce9501c237ea0c4cdc3202235e2084c1a1021246c48a48189034611aa0c4c2691d2d04a60fd8189025207ec8a4912f057e0a9c3df90fb1d3643a421441299cb604a4704418983f6370c6c08129875643a489f82ac821307ec0948108825707ec6e1812987560c7c15641279af2068c6cd41099d46068c79b4013818e011418b80131a4e3bfc084812704ea06240958e49006a01c43aa875f012604a410a8f2f038e13e4207902a8253004c02280c70212049c0948e9d1dfe09d40958e49006a01c43a990f721ce3b1c0c487550ebe024c15f806f1e5e071c27c8403043e03f42388fa8843f0c1c7be412b82523a7413a83071dfe34a404180f5025606e410f918300e23d7c01d90f51f45087e3a990f721ce443c76341899dfe0684095848d1c9104ae0948e9d04ea3bfc69480f50256452405480ab1ebe0afc16f81f70072460c3a9875521ee1ea4873821f1d8e0da40858445029504a677f8275006e01c43a990f721ce3b1c0f083071e5e475c2018f30824f04240098eff018e01147ce82fd04ea049c0e88d27062e04a4724803500e21d4c3aa878921c21d7c120800d091a024c0c483a7205504a617e8275024e3d7c8a481a11e5e102c89181ed000a177c3d1412783ee47cc8c141098026031c0228db702520aac1838db701f2019c77f82c71c92049c1118349069e1a5424682e9009a09ec0b581710f5e3cbc1108ec71f56041c873915921ee3eb43cf8e53021109ee026827a891b069479742239dfe392418380f908063cbc0e381a503da1e8c3bb90fb21ce3b1c0f0816b09ee3a740c68f5e824f0a547af848d1d8e049c01f81f700fa018c082836f034e06343b9877b0ef21cf43d68763083e088c04a8627095e3e8c0278458891b0a547af803f03ee01f4031810721ce1dfc3c28741218a107c122862b0c62415c7d242c7858e3c146db42c79dfe0b1c24681c71e5d12366db8d291dc23d7c24681e10a4a049c183810505c21e843b945259e5e068c09344d186aa0dda246cdb71a523b847af81f701060c1c07c80671d8e041c873877f0f0a1dd48628241048a0bfc3158faf01b607947d68f2f091a0b848ac8e9d02e23eaa246cdb701f208cc19c9202858f36dc02480f91dfe100c19a8f2f046644bc05681c703da173c3d181bd21f6439c0b58ec6825301140098db7018e04a4155c269058d04a60098f9d008a36dc77f80c7055639240948f5f052a14940228013018e3bfc7ce848d02523d7c14a8e4901f2100c79781a5239a3b1c0b584f7037605744f3448d802639247ce80c7008a3bfc1848faf091a13447af82950a4b3cbc0d2840b239a27a48e88ec689a3074417e807d00c607dc01f82410f621ed4862905d0ede43a427984f11d8e3eb47d2857920aa05ac20f8e9d020a1d02246c3091f5e3e740e882fd00fa018c2018f2f034a07b43d1879f224a1ffc34f8246855736dc7ce8eff08320aac0948eb11ebd04a6094840b1e5d0aae6db82ab058f41147af42ab9b6e012417e80f903ee09043d887b50eea41748748ec700ee05ac1948e9d0466063608282e082530bf40fb82410f6a41743f190e9073e3b1c1b7812782d63a72084d21f1f51004e063804500260424093812904ea049c07a8ead0ea6) (q (ReplayFast.packedGroup 6 0x1c3c58c8a0113721c3c1e88b84937328044ff89b9023e1c3c3868a270276106420e8307080207944ed8a29067a2bb45778be116eb2cdc1eb8af095df2bbc1eb8b3295db2cc41eb8aec945319645f48be317c22faa513ca01023e1c345ba83d91452366c5158be115b6289a5baca0113fe047c3868b3315b62cc45f08d9b166d28065008adb8b621c9256cce530c2528064ff83cb079e1c3c5008a08951b012c03b4a01937227fc50083cd0796047c387870d083210741ee8307080207944ed8ad9067a0cd45468b1f1a522c8256ccadb15b234a456b4a8d96ea196c5364a0187960f243878b1a93ff26e408f870f0e1a1b9c4bf814106ee27fc50083c9079e0f344fd822b13d219545184a019402285c1ea8d9b17b528065008a1707aa2f64290858d1516208c4168a498bba422a500ca2707aa2f5a4ffc6e706ee05044dc811f0e1a27fc1ed83cf140229245468aef17c345146944a8d8e1a26e40a086e706ee27fc1ed83cf14022924115811f228a34a4546865517cd2a2e290858d0a7d2926576822b151619545f04a0193721b9c1bb89ff079e0f6c5008d9b15e12806115841d067a366c547865b17d527fe3738377028225fc4dc811f0e1e1c3420c841d07ba366c74a83cd13fe3a6c500822b067a27c432d8a489d370f746948a1a93ff27fc115833d13da196c51e4e959452289c6948a2a9b3716cc3924d298a4234a2510c5210b1a177484b853e93731c3c38586e713720f3c6cd897f144138e62c68ddf8bba44cc6e1c5ff1b47212c4424d9b87962ca2694c58d226614fc413888293b716cc4e3c5c90c1926e638589949353106420e830706760cd420081dd03c206ec0b980a100ed26563878b8c92ff04e41bc47758b9a1dd24b8c6e712bf05041bc48cf8dce0de244dc5c50e5d22262e2854c903f0f143d7c10d0331117e22f89a90f5e276c40f85b31371207e2c587af13b601f404085d90f5a20e441b88271062211c2fe85b10b5625fc4ca852320da1c1c23c85608f970c341ff4743879234a22a5c68d0e5d1236219905688bf01f4040807b091a26e422f874312fe172c4b88da31351117e22f87af13b6226c2a5448d911201e43e5881f119e12341e9895f0c26183420e8e530831207e3e587af13b61dee37d846a891b1f2c22f87af13b6271c37a848d12fe112c71c448d80f601fc2a686ed0ef620ec3db881f091a0b4a478c6f70e911f2e2e2874312fd152e4bf854d0dca41fa22fc45f113625fc6cd854b0f96233c34b87af241a276a44dc9a900fa02046e184628f97366c08f843f08be1f2c4bf889b11e20f5c37b8e730a82148c4d4489b9b36117c3e5897f1bbe0f6c09c889a9c7339cc71c4ddf887e1ebc4ed8e950b1e377a74acd9b023e3a2e37b8e730a851f2e2a587ca903f01ec03f82d3042a0dda3e5c7af13b611c637d87ba88bf366c4b8845f0a9610fc3d789db0df6020403d84bd103e1e743e589c708e2047c03e807b00fe3a540d782d3113608747454e9780b2116274ac3db07ae226c745c14711e1117e8358d9a88ab115400e845e9d03131428a4e6581ee02b26ecc4c7085a115a6cdcd9b12fe01f40408dd91cc939ce41588009bb3366c4bf8dc39b8620e441387af1c72276a3a1c7af13b637644dc87430b8e20e44b88827088e38e26ecc07d01023764732c463135138e68368ddf932a376e386907e9bb326a441c88270b32148c29e8dc38896271a6cdc07d010201ec4d48d9b0b9617144b889b91b4714043d6883b103612ea6cdc54f0dca1ebc83f89da9af3206c25e4d598bb217fa6abc357078934f622784bc8b8717842e14d2987c60eca693c35706f534161ab837899f3058467bc7150b1133ae1aa8858996b1c541c8488b86861b0a43bc5290aa121a6294854e90b31c540b083908fd71bfc39747c386ae1f0615b83c48f7f20942ee88470bf91ef638a81610b4a160a3d7c669138d1eb62ec85be8ef701f4040851f0ef51eae29188390f53209c29f47a1868610723c8c30d07f91e3e11584d08f1705142a94789865a465a3bdc5c113511de60a3837a8eeb04ec2a742d1863a0b423b9c7b70fd51d9609281ae8ec7207c3e582d28eab020403d850309751d0e03e80810b8a1d0a3a2c33d08391d0e4d4846312fd0ed61da887f0f291cc615b86848d7f20f42e0469f90de0d4c43f83b48bbf0adc1df45db856e175e1ab83be8b6f0d4c1da4525810201ec27cc505097506b603e807b07aa07ac0d644f78a26036a246c21d11e111c6467846b8d221cba231c5230b8110a60318809100a431488684278012090a1d6c1ed1d52024a0cdc19b1d710e9e01e806101c20e9c0a783a9a1ee1d721d3c1a901250c8e179840d07cd0c7e37f823885c3186c34142c78b92070a155c04901550aa634b84dc83df024c75481ee854f05a42b5817c84f708d411b835906f109ae16081f9064508ce31191ce844718d431d86ee8443172c855421f8b9a1cba0f4c3070699062621b84350ddd060603f82f921b9011603f82f90756436a021c5c709a9004e0098043008a36dc0738f2e818f43a48698240808b010c00980b5018e0114797818101de3ea40708e491a520374024822283033cbc77f8e9d208a068c7af818d0ee64384084c26903ee0902021c0130086039c0848ef28253040c8ab8127a1a64322084c0130086037c0738e310026) (ReplayFast.packedGroup 6 0xbc80e85509e27131c787c42d09593c360e5840b21a9062e08281a703153c16857825a9dff10241448324831f16e40c74107839e041c0a84efd80c2075c3b7412b83aa04aa77bc43b0ddd3bd617b82489ddb07540a84ec38dfe411a75dc7150ddd39ce29584588a731b4c29c862893431cb40df81bd00a202b2496c81d10a912fe3a4881b097d24762ec85ba922f1a5c05382e68ed70224043876a91fb020c043833504560b8a0cdc19b11f9244e0698089010e1b8c3858eb6921b275c483c65313b922fe47c8125114122462ee85e11341115e28085fc833724b4499819b122e020c0428ec311223aec7618891123a22fc1e68083010a243437b90811226115c0e0811f1ce62a2a22bc91d1226175406885eb121a032401480170b9e241c28b84570a02111c7fb4ec38306420448e88bf079a034404285eb1226458c2ea883d19f620020cdc92d1266048c0688029010a3b1444889170306169c4898ec30b5a41fc38584770be217840cd8f230aba3c62761cec51122060c45f80830052005c042890d1dda171c4838091124611747614eed8b4e3b144488eed117d3bce2d9907e8b4f169c6ed4eed830603440418085122617c42f08e2501223a1448349038b8e240a763d0210e6d3a1604480830052005c3478e849d87113c70d4ebf8b9e136a75dc5cd037d3ade344868b0d1a1ab2747c6990e6d24b606980d1124619ac33188a9125a0d0c20084169d1b112c29e49038d26240a742c45b09b9221e0418087067a221a741c5c50b4221a2715c7270f3a06ba481c0890106143426d48dd8a4614fa45ac03500e1048e091802501a205a445a85ab126522d6068802502d2048c75f48878d2a0b9a091c12307ba106447e812307c6240a43ec78d0d0d1d3e43e87368247048c06880d30802106235cc7490e9e1ae21fbc66b0cc622d20d5c22b05d1048e47e8ebb11223b0c1e786f310021c9c3f7812306f20d441d88183122d048e41e882b11fa048c06880d307ee3aec44889031d86020c042811f02da050448688870b8e245c48381830a46118c0d58e18910f3b1c48e81eb1e710f86041808507bf38ac74241ab896a1502091cebb11fa0094068816901a606ac2d489a711ba0fdc09180851122240c48e818303d63bb2091c8dd134e009406881ab02de05b40b485a50b5215ac75d88fd0112020c03c8085123a2244443890d1206060c0f583df07c23a0c7088ef31dee36241ce812309d6442246ecebb112223f40d5816d11ba269c1e7818308320f7474648dd86a20d4c1bc88dc9d1b0ec43f786f30e4d269e33489a6835706ac48b4e2b9d6e3a3c0d38e2a835703440128169035621a475d8e8d11f93a167428eec9d1b224448681830b3a020c0428ef51d193be6822841c9deb3bd40d48e2283570344069840103553b9628e84da835710640d581411d8506ae48b811f0de63aec47e8891121a240c1e781830a4620043cd883d035616f40f585d30c1a2472771c025002e1bfc37e814a9dc317642de4edd9e1e3ce40d28e5e9d773aec379802501a205a484388fd0106021476281bb023e04e448688dd123a245c29183cb0b361ea2768c083010a3b3639681be9d8f24342cd891c9d8b020c04285c9037d3b0e481839911b93aee01280d11d7605a475fcddb12653aee041808502da06ea3d4c7a910e93ae6739853c9d0b3a140d48e189d6f068c0d28df49d670c2c104825c9d630c14100828f04b93abe02a80ac954b2abc2248aa49d5b0584294854d207a1612108c20f04221bba754c837108e17fa751c07f05de1dba401c4e9084a11b440184a89d3b13b4212863308d93a6e79a81a51e15076617e81d922193a5609e837c97d701445f54e399c7217d42fd8f429c733fe42fc8f4097d703d416c80ac97d307741dd819697cf1c1439b4be386060d2c346868297c30c0c16b8bd984060af25ebc52f0aee10dc3774b8580b60b2a5bacb3101b602141e24b3b896612c46fb4b378d161a3c2564b359dba18bc7614b338c7e098a049d16501252cc6043830d01b52cbe08181071bd12c6608c872295df016c0184ad98c3a1c4c37747d586761a5c04f82e686430bbc19087d522b9299612e8a2b803601da514c6b50649289e0ed811302d1285e2b484749403072487e815493b707741dd830d07ed26e61dd906e935303d4056499587d20d741df48c18b9e029c0e1465b8e1e26e437383790cb60f241e58b1b079a0f2c1e788c1132a27da460c3cf079626a4504465b93b6196c46049db8e1e26e451389db0dce0de432d8b3693b716cc0bb8419083a0784461c3070801230651386e713720de438783d9118226a46cd8a2a91830f5c1ec88c111862dd44fc85b30b92276c3f3c41915b2107232dca2713721c3c32d83d907ae1f9c4fc8995883210741838401019a07740f081bd037605cc2e7804901591f9e32d83d9144e26e438789a9142d196e513870b1372265437383790e1a2ccc3f38a0114160f6c569841d067a0cd459d865b14c928062ee841907ba44cc4408885104a20dc4258a008fcf1b9c4dc8379144e1c2c4ca870f0db61cbc5148ad307b6282c20c841d0fce06f2513c9b90dce0de43878a2707a22c62576c40f1c7128062e685cf16622cbc5008b3494531a5459d864f1671289e3878b84940314842c6853d202e12c42fe49ffa0421cd24dcc9ff1402))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c3828c9aa43f0e5c4fa521d8bb2447a90dc3c524330efc0ee8198a42f029417352099c32389c3998e24a40f125c65052058cea197456252018e0e178488f51ffa3ca2f3a8fdc5dd18c11e2e2e584530f1547e637986f516f9456646c915911fd47d60af8580a3e70c348f8c1dd07f90ebe1f183aea3db0f441e58bdea3d7007411c51e980561c8a8f3c399172547961cc8b9aa3c70f4443751e18a5e00c28eec5430a7a0dbc29c51d9907a221439a51d78b8e48328eac7110afd47462258540a39f41e423151cd8e260e3a8e5c391238f076c0898198a38b1b5c29f51b187b20f4451a51a9942a0f545a451a58732305a8cec17f0781465e382869b0e692dce5b9865316e1464e1fa8390a31f0a7416b829a987f17642ee8c3ea31b148c48e51878a7a15848c2c4790bf94606018836522f314c437750778a46118c83b853c98d7178463551778a62059467b517380b6116a8b7c1eb213545b651a8669146145a683a88448d3f1be434f4edf9dbe05ea2dbc3cb0b6d457628e84dea2b30e64497514d87a247c4209514b87c62fca89fc125151544c6225906ca24f415432643af86a60eba88dc6f9024a1ea288ac399181144461cc8c9ca217295c0928c5ea2131bcc37b8b5e98230e6460851038cba323a500c061140144060f58fa4a1eb0cf420b4737a2b61cda34fc3cb0d3d0ed61a983b5035d07be07081ee854f078c153418183a20602022c1d1008943b608591e29f1703847c54f278e523c9a77fc2f31dfd28a60788a2883b3018c0ec4ead8b4a3ab2871c0ed21c504a60ea8128818f0bf4063506784e6419a816c2f1230d401604190049f871a447e14f6389163d8a7bec48b1ef9063e0e9818e896f039425b4f8d83aa43222e1c5270b850a9617c82a490cf03b4433486585f62192742c1df0bd92cce0ef8198807b00f47c644df8b9e137a4e6c5c71d0925be1898b3291a307948f3414f80c2053a42dc0df10b514961e58524919b077c7f048c7809246123f9c30b20590dc63468371139a436c4b7807b010201fc34890ed11a11d5622c854c8a4b01f403f85b689770c3c06d437186e2436c29286910ba601f404083d70976440440b44bb919a1a444b7808100f612f425d844f118d149686d86f90fe61d544b744bb810201ec4b784bb09ea149487a872d0b5e184a880d0750b7e23224c7c3d107ae23121b8d0db06e243d44b785251036205c83a869122020f5c4c7510180fa02043d688c8a1fb1be41e58748931f1be43a44371a1b61cb41b8860c90330f5c169c21d05a50dc64b785af21fa0dc4040807b0a06111c25d8819104e41b42d4898e919b1a4446643718b1625bc37c808100f6113c25e88191036213441385430a7a14e41b88748a1fb25bc396808100f601fc34888c712fa0f5c10e82d30f92207425d84f50c1d43d64b7808100f601fc34888cb136a43b61eb821d05a643743e4497380fa020428f85c1133d25be4b9868f12dd25ce332868f0d1a25ca875c35d071d43a618b841ca1b7436c34688f2a1bb207422484bca1b723ac327866308be41ec47b50d9860a098286ac10b003200b422d8e2f08b1432e3758648966f2cdc34247f58fea091a863c6ed072542d61ab83c0a1570a3c85a4edf9dbe05f284cc2c1229d3bd60fd8ef4a12f015c0a5508b87b20f6c570506b91f2275c4508977024a113c66f50698b8a153a831c0fd0c2141863329006a0bf199432c866f19353d9e7b39068a0870a5407c834e9ecf122c7b350118e2a15e41c950078ce619bc5644093806a024a802c06701e61d5a7fed0d302a93fee0fb82fd04810aae07982aa9fe7080c11b4ff18dde10bc7f3c61f00613f961e284009fc70bf43a3409381be024c0384fe182361c8a7edc0e700e13f56347862109561a0a21dc5c91ee10e2e044806907160e0c85786ef087600c27e4c1e107fd3f1e10082629f870adc1724fbf80aa02a27ddc01d20a93c663198f189f5f173c0e14fad8b96154a7d5c6df0db616227d4c5230a793e2e01e8f8a84cf07dc1334fa5a132180a7d1c6070bd53e76304872e875b03841d64f9b83ae482a7cbc497093a3fb27c7c4971a853e360d480e101293e2e0d48eaa9f133d8c6e4848f1ba53d8e2418f629f0b1bb437385889f03121c2498dc89efb125c24f8fee9ef707ec11e4f7385ee4452756c7151d593dc634a872e84cf099c78e4f6f9976121c6594f6b839207ca011c023002a1bf422d4f67893a127c7ff4807900e201482e910d000e05427b1c47d1b95271632e866913893d7e37486e30b093bc637f90348c9722740f589628c8f192c37186469c5f172c4344d899b123bc40d38e2e9b1306a40d18e1c9aef1c0c39a44df8d2e029c26f4d75839e44c26b3cd671aee35840d28d749acf3d7c6b381a71b113d7e0d481a31ac93d665458f45823e05ca484c9090e423d147a84f538a42422a7a8c06d00ce3d3e241849d1bad3d36290853c9e8b035438685ee921324243924f438492434c0a84f419e823e1c3168f969e8318c43179004921316ac2d8858b214241ec48489249e7b1ce479bd04311093cd616b83489e630cf411b4f2f80d601a41aa83929213246448789091e53148484585fd105a2112793c31f05d13c8e00d825a9e3f19fc34086428647072c1914f1d85e208f278dc6e90dda084a78cc2ff04853c5e00e80230052) (ReplayFast.packedGroup 6 0x2a629b4c1170ddd4d9e06780cd07f94d9638a9178a6c71a2435382bca6c304cc018535f86b20d6c018515383ca454a9adc35f26b54ac603580d72561470e02a91c2a6bb2c342cc8b06a6b70d840185359862609728adc5010c0531062ee8c66987f30fc6204a9d87c60f2439c915b076529b654e8a6ca6af44cc6335355825a06ea92ac16124aa16042979056a68f4d1c602535382e206ea75fc0a71d7d4d460b0838ca69f04e41be534d8dda0e3a5ffccf90b691cde1f183c90e6e0eca5abcb5717fe0e64965d2cb17652ffe5ff8c050b32304a5ffc59d17fd406e3828bd29e6710242058f32988f0f8c80d4c4198821784623534b8bba176455a53498e2e1bba9a3cab3072e2d7a9a2c3e3171d200e2dc8802a687303c2ec8c129b530a3414482771b514c662e4920ca457043c08886ee96871c0c98c42a98b9e0aa254ed22b153a304a536cb7714da0e745a1404583f60112963c501258d4b362ec908ea56301a406a83fd07191f1e3e392b0a58f111c2cc8ff4a5634ac459647c7a58e4b321f5c3eb0f8d4d063489334a67f026c19d82e6a67b14343094bfd8b2e2ff299dc66517a94ce63888644a66f289c0de53358b921cba999c5f10c214cc63828c76a65f033c06683fea65b2c5410e8b808437087410d8a60a6571b9c83f5329885611da5bac51316e94c9e3298c9ea64b0c1c1ff5323a61a0dda990cb17043a2e0a98fc665162d4c763328c5ea6374b6c43753198e0e2ef2644c65320f632228a1c7070bc2149c8a18734a5ef148497b450f8a1e036a8f2d1e5164d4a0e37a9282a62f199464b53158dd214ac95353138e221bbc7f3c61d1fcd4a5e94b8030a62311442a9511da27a158a36bc6d70b79103e88e90a5110a212c20785fea61f19945c1530d844e08bc018530b87fe0c541888646a6131c5485353078a5e187494353058a5e2b62608cc1116e14c0e1cc8b5896472e5c1cc8b22a6030f7497fc7070a4e17848a18738a5fb028c7d752fb8ba6447a6e1cdc30e714a762e7929ca5f32d141e98adca5ef112c75c52f58d9e16f2979c43f0c514bc61ee873a98cb17642ee8c64a5df04ec2d8854e980f176460352ed87a20f5c57c52eb8b32112c7d452d180da036a842d08525a14ba60c48476a5cf047c972c58b0a7d4b8e2f685829af335e441d52e186263c1296cc35712fd1ae618e83d30d71218e423888110c53b1e7638822910714bc377459b8bb2148c1ab859b25b220e44418ee1214a05fc1ee90b4a5b3209c96c52df8816447a96cd2d90a7d4b7681892d0a5b741d42de506d8b321efe3df906ca5b3047c1bc508f888e14042cc908f1f51218e38385dd10c54b5e2238eb893431f2c06689a08f970f143e583c0a5ab1d34440873aa5a7102c84d453d8b32111c280853d0972206c41452d18a4616f2770c5231dc14b3e94c8b4907a62b82966ca63073a2c6a965c59917912ffe2cf8bfe96af2d5c5bb859916bd2d5e2cf859d16ad4b262ce8baaa58f0e641cd8a74a58b0e641cd8a969dcb020c04480c91dc94b0e2908eb8a583019c95ec06902f54aee95e85990b3e4aea95fd2b3077d4af695f859d25794afe620859718a54af62c78c6ea577164c622529f8b9a04ec2d8929f0a9d45a62fe91690b7d296653383d314b14ae65138172a56f0f041e1808725654ad6042808707854ace1b1836500610706042808303814ac6543839717414abe38590ac9e6f17742ca8f371aed4ab609d81c2980f177460351358e2644d2955c70f21594aa65e4839917314a9e82a8648a54b16ac87252a3823e06f2950c3e908314a7e37290aca53b1a4c906528387ae087494151fb8bb247ea10fc6fd043d4a6e1eb8a06a5330f441eb8afca52f1c4c30f86eea52b014407a80a8a52717842ec8c6ea52316942bf528f87b20f5c501528d8b9a04ec2a944458dfa1a4c2224fed8932124c2438feca517178463452898dd60efa941c8750fb221341b992830c514a1e38886eea50b10b474b5283887e047c2a952818b4a31d27f8c7131fe149fe34a86c0a4fb1bec1ae870f0ddd49ee19c82ea95ab111c83b4a0d95aa27dc1e98a0ca4f30f441ec83d713f549de0db82e8a4eb0f5c400508587ae40c2431c735210a17f2312c62510c53a362cc8e8ca4e7148c75c527187d243ae12990ea86d70dac431526f8cd23032560cc0f072e2b02936c399153d49ae38686eea4d31b6c36e86429d93066476483c2a4cf157c70052658036451a931c5dd0e6949863298b80a4bf167c627525d87d2496e1a18416960b167c5825187909620cc41587070a4217748c3525986ba495e38983929d731bdc75c51c5a38a0dca92ac71502c2160a929d071083949461a2833101b5493e3898720a49b0c5c361492d897a24b431450dda1ba2002925c053015d49263738720a4831bdc22792409def10e477b52478e26190a922c09109792b561ed83d515a9490e1ae83e9078143ae38990eaa483200440e84bca47f014c05551e79766479c58f48578cd22d6242ac85510ae1f74415923ba4760dca91ec39914452a761cd8a9ca4570e64915513785ca0b9c0299137015548ee36b8540a10b1a648425239853e0aac1755237872e2aaa54ac39b152929a61ce8a68a46b0e6460a523386721b22918c5210f5148be1ae8ad8a45b177484d522b872e2b0a764c1991d9148a6286860ea443)) (q (ReplayFast.packedGroup 6 0x504e2e685528087143402153d98d4a0b829a6c72b03794bd617e82469ddf1b949a64aff858a12d457f4e2d84a60a62677c5d9204241d497a8734998f1bdc3a64cc5998e33bc0d48cc4998f069c0d18cc69c37386c0d381a31c59386e70d81a91ddd2b2e5658df89d131e043564acf81f64154014801d01b601dc1f793d895973a4c0d28e8894c3194447c465f959229c410e8a60842f085c10c8b7c8ca3197c3288ac70cae2b12328c6510cc62b2a32fc65f0cd619c464c48f991f22b243328ace91f319cc3368c9c91af275c46b821d11f1502601c9408a8231e943e9540f8dfa226a9f3c27127cd503601484589baf084415e4dd19bae16e46e8540b88621162a04c27d00e1501e07e8518a80b024446b5403819a146285fc385082928a603f807d1c290c8617a90bf145107e60fc82c10641444e6f98ded222637c29ffc02f005a4ffaa00c0f908394ffe1b3842ea33f07248cf90c8a18301fc17782c121814ff61778324a7f71a4498c53f983c617b29fbc2090616096a9fac43308ed4fce11a91b927e30d5402b8378a7af03f41498076a747002c008823c97230c4c1304b1d97220e6458e53a182c205ea95bc5d50bfd46f602d91bd047549267ac935b26112c0602d823a95ff3d2c5818aff0e421c2c3298b00a3df49241bb518f84a2036a7d3d35f006204bc1bc4f598c3a11bc3244f5186aa4e8c9bd4f4b8cd22bfa76dc6ed0dce160a525c6ff2741291e0a0837c948b094c1c649b78c3619124c3c3f10829257652286530cd2291c83d8a4a929f406414c494580d24adc089803092530f0437089198d1e40d2487c2910402096a484c0fb00ce079406d48ef810e0c2c06d414f807a0ea40a748d981f6181c28b48a38c361cc2325d3f11231167e2cf858b2581167e46c85570b3e228c4778909121e16d4494859f114623bc46c855701aa17bc484891900da01a40338f4b231e192a494c8a311de23644848eda921f155c06a85ef1212246445286e500da01ac7ac90031f2a26044a2888510964f5c3ba889c91b3228c477890911b123be451891911de2364387870d121d23664cc8715125d229648c896312121c342ee894e9147167c451839911b21c4c4df48a391fe1c4c32e895c8b6f1284341459f8b3e26dc4c388a30b6e0e6c06a85ef12323d4449488a49ea31c047d383dd1ea23cf22cfc9190b3e16da494c06b00ce0a741a1866f1251463e09d81729f4f01ac034838c9f0f060c8b14987936e261a477c5dd123123962908560914724644db88e501aa17bc2ee88ef00d601b47c380671bae01a4201802104ea236445191ef071a3e9c1f4918f20dd23be48c89b711ca177406a85ef00d6019c477848b1b6923be31888ef0e2623622dbc9b7123216dc47a88e527e317744844f5980da01ac7ca90031eb2251638087350c6625127acc06900ce22044128f58930f261c48c45b7936e03542f7891927e226642db8edb88d225164ec8713125d16de2ee840300da01ac03480671db6375c7c3892f04ea0e341d183dd07d21f7c899894521ee438444090e722ae1fa42db53f1923224244c3c5dd0bb2261a487c5dd121d26de38a870d136e24ba9f6c1250a8526fe32e88ee936f1c4438a865d124926ce1a1829c923326cc4db806d00d624649f793b693674fb44df865113654fbe03580690dd61b8c1c953eda14224629f5c695067a1b0a797c7131e5d4fa639882b725111cc63488730a6b318fc9ac539f90e208e28d4d1b1235128a617a8a28a5df1a349cf42a9814e0aa293cc5cd25dd283693c8a0ca00b079480251f98df247e2403c70f1de51366030880689af136439684d69dff0bcc3b7874b1dfd4f9e3da875900e200141214d7580fa35d29f2c04d21294f8e37a874ca7c308ac1bb53df8b5e41a29eec22b20b54f6e2d7860ca7b30cbc20a53d783d617fa9eac6850fe619329e9c083011213726eacf7d1baa37329e8c16520ae16126f2d003091637929e7d35b26c94f360ac8392a7971b94373811ca7574acc018812d032a14c49d552378e26094c95340f381e602b27dbd23718093cce7998fb708223ce29e4d2a916494f1e1f1911ea78b01d49bc52b9a57206ea9e1c6eb0dc60e429e0c24b04254efe0ae83fca6631c0c99853bd8c7a1bba9ddc5230a814ee60f283fca76f1c4c32452cb80ea0a72964d2c925954ed62968722a7671e440ee81bea7630d843914c41a526310464053af8062065495b53ad8a5e10f29d5c15b02394ea61ae930891071c5444153a78a024e962ee909ea46f163c6054b3fa46e2d4a54aca95167d4e8e1009308a7430d5456c4bfd8b3a2ff29cfc6a50d0945e63889178a73b1fcc9ca539b810a021c1e251e9a3d20af29c5c08927154e660f283c0a72f0f8c1d853958c8e4ce4861539386060c24342539186060af29c7c0cd0a2d459e06c9166896f010425b538d83ba1c8a9c5c42d00614e260818150a44f0f2c9135387887212b29c2c6ed06f14b262cf92c8a037406c39c5383836e1cba9c0c0cd0be14dfe34c8684a2131be488453318e0e4cc29bec50d1cc94dee0b09309196a0c4412e4ebb86aa3aea6eac47d1ba94de628b86c8a6ef064c1fa815d03cd4dd6559859915854dce9af8378a6e31c4c9ad86eea68b4d145d0536f860a19129b6c42b26bd29ce5398a74854f0a9c0b9536b95760e5c6054a998736) (q (ReplayFast.packedGroup 6 0x1c820e9cded0c4e37da072d0a101ca275c0e984a513c6193c4ee84b58e26094c3c044a593ae021ca0a890683a7032430c40e583a6039425290a113b912960e986532142275a221c35d2735074e0728d6b03a6110c318872113b9110e069802704c6034404380851b4e362c0c586eb1fca36ac1e391a683a71b8c0c5c0d30112021c75b40e581a6034404380851ba2039437387131fc90396072861b0c8503962218781031603940a68dd11ad6034c0688089002e021c013878d0d22074c376837f0b12129420041d381a6034404380851fca094c0e944438c36062c072814d1ba235ac06980d1002e009c32484430dda0dfc2c4930b0802221c252cd5720f6235c11d899d0abe3692221c0870c92374406980d1010a3f9412987211b22275a0e9c72113ae22ec33389e281cb03940c5c18b1ad6034401480170bda17c4a31871103a6110c303845b1ec5110e4eb84a50885074e29485a10b09062e0688029002e062c2b9856b0bda518c4eb81d3094a1d5422144a592065182221c98513ae35ac014801708ba25dc22784871b99074e396876a831703442f840e58112021c04280e51b1a36dc6be8dbb0b7212d2072c089010602140c584b501ca35b46b285b91ae103966e884b51ad6034c0688089004a021c04284a51b26377427781d301ca3f940b490810dda1b9c2bf85d90b52270a072c62b01a6022403c8713070a191c7448daf04ee0bdc3a380e301ca110c6de44a5894a1dac3488ed120f6501445044b581a2009425a8169210226c225ac7130e4226c2252cd6b084a13a46e8862b01a2009425a8549094a203c402912508da155c23e8169070a3bd46d64549810a11f46c785b91b9d12d66b58dd10c5612d46e8862b1ad6034c0688029004a005c043808508b2116c4088809218a15247f281690dda1b9c94848118b961094274862b01a603440448083004a11b42ab848702d21c4c1c286471d12240c349889109b637946da86bd0b6209dc14e88ba8a930e1477a8d8b0b7236d225ac42509d203440148025002e12944078805224a11b42ab848702d2116c1c28ef51b6616c44d8418b8c5635ac04480830052005c0428d7b1ac6361c6c085b909de074c21284b5094a203c408880521de11b40c5855908fa35cc6c285491afd12d60448d810106358c0148017095e12d422c8d7e9ba341ec6e8546381a217b42d385f09ba324cc4eb87131b22094c32486eb071d364633688ba9aaf021c0428d569ad7517483d80851b22020c6b58dd11d8a22840d28d98a8c319944f1545da8ba517e489865313ad374606885ed010a36440448dd11361244e4898720a8bb27748508926a5e7147c36992f32825516e115934ea8b31a54906545785b20c1c1e281dd01b5515615b8fc328a70ba4a28c0f50155513e11582e4a1b3416c682805721b15136326944ba1861a0aa24c669181140a681482d4a88f19b453854458bf207340f95443994e10446565165a2ca216aa1bd43716bd421624b849d0916351c8428d4ea88319743348bcaa87f221c0cd543d8cd229baa1dcb6726d719a45b14a99a6d60e6454c5437889e2d4a793c6e1004e021c00b808327363c9c0cd517fa2fe0c92a18c6fb0dfe1f1a9a6c6ff009a08e410182350e52231c82282e6a4bf03dc28c508580b614da830c75300e141462658454a00b04945a94c9f8e56179c3064b178be2183245fcc590b32324a29dc59d24bd04a683094310e3a04a2169c6dd0e52021c0448688825304a42438499093e124c2c582d30a751bc637e8d471972353c305c04f231514ee2c5811f0f4205dc37d86fd0dfe05845ab45378dfa462a169c2d300ea144c65c42d3917e50dc395872905a6414430542d3823e1bf428684551a861cac306857902ed04a6a1d94390a6e14ec2c5811f0e561bec37886ff090e166424f812916fa324c0928a510c1a184c163934d0ba603dc0bf8c870a32131426582a9210a2c4a094d439117e50dc132811f0e561b7437d86ff0ca619945c18c9f192e049452b860d0c260b1c9a685d30bce022c07b817f191a146406d85bd098a132c15482511076344c6a18cb1162e4ce43db8579200a0f5c1698ce7025234e2a1cc6fb0dfa50e2a1dc6fd0b3a19a43378c56a8734c7462c417582be05d245fc11f0e561bec37e86ff038222fc4c254358dc250d2a1bc6db0dbe01a40368584a86b4e6c0915431a0c2047c37d86fd0dfe1c745b38c45024a28fc37d899918ea26742c5872b0dba1b6c37e92bb0ca619943068613269a31dc63c81df09ee09443548644a0c3418429d9430a0c350c42ce90610df6162ca1886ff14e204944fa811f286941863369060a86b1cac0e188c702f950ce35486c2a0c3162ca18811f0e561bec37e86ff0b3a166424f906116fa324c64e812514a20b1c30988c70a1a115465850518bce4142a18c6fb0dfa50c4336867518b150c637d86fd285f2abc3348ab2864303c4190542d8c361a1286cc2b7057608da5c8cb9121b21b0aa15c33705d550a62b490c2a45748ac018542785660f12908c01b24214f3e9e78030a733077c9cc4ff1a6b63fc2a12c52928471c540b08584a23b1c1c88e8738a843148438391330bba163488e40f38b920662024c04901e5507e0298e648f7b14a43de541d9d0617142d0941b80b21532a0ccf4d20e714848395417868a0974a0ac61b25dd) (ReplayFast.packedGroup 6 0x2412187b90ff61a8a670c2f100c61dbc420c8410d45336e2bc90c299af12746b04cd5a05a379a664d0d11bcd33161928bff882237aa5c6c16f1717121c6ff4acb84d237b255cd055154315e4546c7331c0129be3998df4884318cc21084f108d927ce34a8339289d278e8a58c1893bb2e6c1f18b8a93af2e741f18b8c939f15b42b386ee8ae315c42bb90ae939309847e3829e9387301451a81251691264e2be86ee931b059c38a858290e718fc23a485b8b9e13523bbc40b15411d8654681768ebf1bfc10082388cd7007482b41038206441a29bc1c902a90ea69368a6e85a701440a5428580aa1bf46ec42818dfa41420c6c0590295026663b866b1571025e04b862f0c62355204bcd1f0c5a3452011c339067e263404b80990046351c6a7848b197205d6027807680470cf419c8097013250c436e86db0dc21a5435e86430046350c243848b1a9232c4463816f031a0e4a011c099067a0ce4a1886fd067e0cb40118455216214340ba418d9d663ac41744175831a05d47b7418d8dc21bec37e86df0b6a2ffc1698e5310b105d636d86e10df61bf436f80e5093e122c06d8d5102ba2ffc729839081331bec37f8339067a02640ba87c68133026404b898d0e561bf434a86c11972351c8428455134e264a0bac6dd0d2a1af43af832d01ca218435e8099012e0cfc34a82bf050232c429b887902c201640c6817485030cb40728861012e0a0443c90c31996351414287608503071404c80970aae059c1d4828102a90a1619680e510c2026404b833f057e443c0ee83a905020a148738cf48ec3127c19680e510c21af404c8097067e1a5415f87611a9a357c43c816703191d8601a80df00be039443081c50dfa13b43b08873095e115428b8d491a72181c3998d4a8ec31b841808d391a7e21e42b78cb4812f125c37d86ff06720cf43e3849308fa263436e86db0dc20ce434a80971a9e32cc6a886bd269a231c0b7864307263acc174409781ca263436e832d0d2a026465c86bd10c21d840ae809728951d8636e875f85b21a12142c03501be071437e8455085614dc257905500b6016442d85570ec24e2487c8cdb050a01c21d4cce70a6e01647a28cd4850341743ac8099131a127c14083a905b6269c6848039050a01c40738d00850341743ac828087530cfc34a82bf199e334435e818c812f07142ab80990752055404b92068753125c65240978082026437d86fd0dfe0ce419e82bf0efe1d7c04b8447089231649628b58812f025c42d80e1194d06360e28f45031a155c2d48517095e1ddc29b8059194633041d48cd48eef332c6588ce70753216c1d48154831b1b74a254099931a0ce419f832d057e231c03b804b002e007402780991a8e332c66f886120aa057c67383a71a01026615f832d0672263419f80770d2a231c9a682e900361b6c37086fb0dfe0cf424980990d82356c9ac816f07261f1a04cc077003a005c02588c70dba1b6c35e886120ae41540e2815f0c8a4fdc04c8cd119c233b41d38d06813301dc00e90550aae00cc00c804b118e4d3439586db0dc216a41c881c30a2e2fa4257809919b6330466c8cd70506189c0d289f281331bfc662818d0ec20264664828306de27920c6c77721f64e24672818d19c526362478339131a231c4c889a7093a32c24d3c0550a6d2646241849d1965263634a84f50d821cac37e8339067e264422a898d1327136c33f82e893231cac37f8ccb093a32c49a680771a12012c68082830386337c1b781a913c9263639586fd08aa016c26d8985885a116a4adc3d52201250635289b692470a0c1468d9e921b0f140ee83be91fb1bac33e8fe491db0f8c5c448af8d1a4e4c35386c29153123c7ff48998b6616ac2f4488780361d56017845a8ce3264c329898c87ef14a494340e581ca19a41fb41c1828e07021fbc0e507ee23b4338839912b519c633883f7121a005c0138887068608ec3aa8e2d124519c61fb88ed01ca0e6c45743f781ca226445783f7073a256a1fbc017004e0fdc4548670913324343d088fd1246355c4a08355214622640c1895b1282034c06883fd10b20f8c97f8990838317340e0497783d6456a3aac0e50eaa19744e449278112021c27e490d81ca19a433789ce91fb269c07248a9846e13420d5c083010e06aa3b5c08727361baca0a818a8eab19a407243f781ca221c47e83f68ce3355c28dc0e50336235c44383f787ee22bc33889ce87ef0fdc072c51b0e5a0394014876b20ad146e454851b01ca00a400b90550a5216943aa48a98a3624342e588a90dfa032474f851c921b172c48680890106136c4eb869328c1146e454890d01ca03442f680290a36186c82b451b938626c42ec89d7130a03240448029002e021c0c592ef09a6278c28d897708ba14142278ff6921b0394014907b20ad22a607280291152169c82a48a99152021ca0a945c920f1a443b545c18d2e40d225ad0790b81039625a90a101ca243246bcd5711fa066a25ad45f124e039683d80e5096a24ca467c6e70dd6190a45dc253053922a64f1866513ad204606980890106021c04287a11d9a21f2407c48b1f2d03960728811101d22467ce86c89023428414688a8901f039414688ba9013149c2de45739b122b2a072c0e50ae51e0619a819a8ae715cc49946198dce432a2b9c7210e16248c32989268a931c940b884a5919e)))) (q (q (ReplayFast.packedGroup 6 0x43ec8738de90e663dba6c3c1dd03ca37a4700807d1b0e13cc1498df305ea1acc07684111dfa1d2c1924d8783ca380427981dd1bd22cbc0e28d6101ce3c5c6c34f7b80fa441a26cc4d9140201fc0058df108da18ac7594f6f83be38027b1c6b306493d0e9b290549e4705340b94f17860237d40f081729b0f01f487847fb80be0bfc317823d0f671ffc00290608eaf01b407280db16620bb418883071be237bc6f981fb0eae090c3dc87fb0f6515c603b8d6084ff08246f882011bda009c01085710c7e09fc6c38df88ae308246f882011bda155c0178027004211dc6fc855f0aba38046ff91fd03ca15c47d180fe9da318fc23b4ecd83c205a2715c48b1ac1358e1778df301fa464265fc0f905260c1412e8077009e37dc00e8cc102ee11f46fc863f20aa18e47018569139e38041bf8a6e8fe303aca2243b58c6207dc6f580ef0392019c12287b520ba0ed40aa90c91ac610442af8b2f05fe37cc70080851c0603e48fe446783ee18c412240c7818e120c6fe43b59bd603bc0e48cbf20ba1e943f190e703da0e7c1ec8e2a86db001c86440c79bd607241b68def03ee09a417e8241018e1ed46f4905d02aa155c2af8e0103be3e8a1b6cdeb07ba11f46fb90b104ca0a4c6f9841508ce0b8e07682f3081608540e482bf05c6453c15087d10f9a1f4c87d87e10fe21e94873839f07ce07b41b683b488cf0994205846717361994334886707461f8c3e9446781da099420583dd0392053412984671be21fcc1d2835d06460e443fb870f0fa6417c433446780ca0b04860846715f53ade14984149d4734c46f64e898e66380a52ece892071074e0e98a5c9d3f121c6fc4e89803a01da6f2c0e50622036a27fc4ff02a937762468dfa9573125c420d057085637da3abc0e50c5e1d5c70140f19c061ad427380f10c560bb42ab8ab91bce01840ea800d1bde0c2c6f888411d4500360ea80611bb244340ab9125001a09226ecc00700123d0a55cc46f1571099e03f81fb04ce3c746f6826504e234c46b04d9185da0c146f781fb020f09248698106966f380c2788df908de186c59b4be98936358259dc51d1bf923360e481cb1bce0e146fa427f80fe18fc6fc806501ba033406780c9119a358407d8dbd1bfa37ac6f984e30d6e0bbc160827f205e363c50bc4811bfd233631f85fa90db0e140b4811526d115c607c8d61007237ac07e8dfd01ba033c0e488cd1bde21b427084e30ae237ec6fc825d27ea09942ab8071219e0552436c0dd01f235846f588cd1bde072401c807f019e330450b8df913b60974131826500e221b43a982f921ee37d40aa837f070e155c9744a1781f2358407e84851bf9276e01790568ae3330427084e309ca37ec6fc8e010ae24fd2466c1c922f91cfe2428d6082a70c44660802b0232054c37793650e22098a0a9c101005a00ac0428557062201ac660863704ba098c132873f1be2054c3c2874b20ae45dc8fe920301ba1abca0b8df31b2237aa39fc1dd06fe0eec33e93650e4517ee2458df88aef07942f844238776233403681e51662037466084231be603e46b0857722f637ba2bbc7f3066e4fdc759871306fe18e43774423877623340f28cc1084637ec86185770e461a0483e4423942e0eec46681e5166203740308cc1010213843b888150bf637fc90a8df71676108c25345fb81ba018427080810eda1e9404385fb0e7e07cc0d0840317d2276c00c802d0c364dc250bc061091a415c50b8dfb005a37fc5f481a10e7d37462ab8ffd0c5e0bfc1234acb84ca03ec6988aca9b7b019c8d74dbb870a439c6f34db7890a12246fe86071bfd36d607e8dad1bf936ce0e582f30ffd36ae03f82f92219367e6cf8dab1bfe127c6b04dab9b3e35840b08dab1bfa138c6fc8daf90f236b62488df69b57367c6b080b7018a05840ae87f51bf213bc7d18e008feb330443c847520aa37dc3158713031200ec1c18def04ea1fd26cfc16f1b3d369617882f71be6466c6f84d9f82c233046d28dfd1b3e37d41c083891b4e37e42788ce599ca0c547014da7831241526d2c16109c613846fc90c31bf5367e6cf80fb02f9367e0be8deb02c205640ae8069018637fc2058acf1bf213a427784f11bf63804701808901b60c4c18783091bde37c46f981fb04de21ec6c9d1c903422ccc6f44acf959e415443c84751e2e2ff48728fb695df10bc5774d9188224ff26c7c1c91b1b05bc6f34d8b870a37ba2acc5591c01362620881f28ab3157c2ac8de702de37fa106c2011bda08345154a5d9be237b46f982e30582362a106ccc1005e08341058d890412085407d80f91be60b8c52e4d8b84fe297a52ec2091be20b046ff8dfd1bd617ec0178cc120aa15c4308827f14b936264e790549b0f47f49334d8584020a4412e4ce589de33947004d81801a09026bfcf2300ed35f623e8df69af70a4c93280769ae705bc6b04a8d951a37d26b8d0e71bd135b60318771047a205400884a89ac7100c2088df31ac637a46b5c07d0e8d358e1838d5f1be20eec8f84d5f80fe3dea6aac1c5039a07247008de70c0e15ac2f74d3f80fe2cc46f84d1f848e1d1c870800120c108fe13982ff0c6613c434c823f08c2191c22f84871bfe05bc6f58de701da07243a34d1581da07343514cf581ca47f2672c4e909c637ec6fe80891211338e2608df699c31a4c36146a38d6618bc13982f119c2) (ReplayFast.packedGroup 6 0x37bc26c81dd1bea0bf411e862b08ea12342ab8dfb0102280226cc1631bde119c6b084d905e237cc8228ded03ee37a40028dfd1bd617e427280e71bf2071487382690f0a1e1c8628843048a18ac23a848d0aae37ec2dc85e489b337a403e8b2f000a37f4272820b038a441a233c00507cf12746fe43b58816467a171c40b03e508f60b18def000a37f4105823d038a0bf40738df9001a1d1c2ab82651afd08f60028dfd0416039c6fc81631bde020403e80bd1bf637a421981db03ba379c6fa800d0aae4152105c0ef1bd5039e0028dfd0e7e039c6f3816f000a285c6fe40e7800a37f427181631bde07146f580ef01ce157c70081e503be37d46f48b2f05fa3dea073c0051bfa37ac07784e301ce37d40ee8de91aea058c6f782f11be6039c6fa80051bfa138c2428d6102c637bc8228ded04d20ed2073c0051bfa37ac27180ef02c637bc17e8631001900160b18def04ee039c1058df3000a35840b18def047a379c0f08df51ff641146f6423d847a0a0e0a68176847b039c1058df3000a35840b18def019a41146f681f70482091423382ff0c5637e470184750d7a16a428e40e79bd6058c6f781c519821ed482e87e30fee08f46f380e721ce38046f490c902aa077408085570abe37d41c68df905fa102c1f3847520aa0e7c1d2802f086a1ccc1b483670446380a11ec1e11bea0a0c11e8dfe850700146b9423d8f6a1f8c6f5840b0f05082e6f580ed02c637bc13981c5019a08f428e85f304160a0c1718df5081a07cc3d187e125ea195c1d142e38be637ac07681e103ba379c5978411233d0a0e6f580ed038a1ed43d28d88847b1abc105c1631bde00146b082731bd603b40b18def05e2071420883250fa21f4c87d91250f4a07cc0738e010bee37fc0b78de71b024322073c1e50ff237d2002c005016f039c6f540338d7a1472002c5fb041637ec04081631bde09e41718e01016e071406a80d119821fec701849f1bfe0a0c24b918300e237dc6f68033000a21e4215903d0e22159c31586350dde08f478e92b305ee37cc5f08df0850702040b18def0ea643e487b81d91bea07840ee82828417082c24b8df68417430c260938f1d06115205bc1631bde09e406680b70416380c1718e0109de13ac6fc8dfb092e12346fb84c10d4a1462171c1631bde07140f181e51bce45d46fa420b816e03140b18def038a13cc70081e3199105d639686c882c7058c0e2820b1be60a4c6b08175121e017c1718df51c021d6487c87a51bd6039c20581f31e461fc42f98de71bfa076c6f4807d05de1af47018f1709e64432177c0cd0a39082e105827f81da37aa0bac4d921ee05d40b181c503c2077431e8de7165e37e46c381511c0609fc4b7420b97fe136487b8163038a082c3e887d321f21e941718d61052237ac6f681f30eb60bbc6fc475b8c7a37d43fc875b1c011fe60f181df1bce2cbc7c6475b9bd617dc6ff80c71b190bbe0b1817505de18fc7018d8715190bbe06c89db04c5082e18b817502c6082c177875b1bf20a7c100896f0706380a3adce2b05df136487b817502c6082c1488deb1bda0e0c70182ef1be2408c6fc80650c7a37d433f8dfb010213a46d9463d838a07840ee81e51bce2cbc9058e0089b305d40b1820b038a1d4c3cf87cd05c6358414982911bd637cc6f6841101da07cc2f984d9203237c4177c2ef0582438a26cc20b02c60a4c6f98deb082203b41c18e030c5618fc31e8df909b2219c9fe8df51be207840ee81e51e3e379c6f48e011bf6157c40144d9819a1abc35b8b3a87070bd47b142e382c6082c1718df3051e37b401c8fdb1bd50b8e0ba816301b203a424b94091bee127c2458ded1bfe37e47e3863f10f2380c2b78d871bcd05d60b1825302ea0a966b08497091637dc81e8df8850735c46f3417582c6094c0e28293052205746f58ded1bce05dc0ba878521ce05546f4855703ba11d46fa80c71bf105d60b18d871c0637cc20880ed1bda094c125820b0ff21d2c0ba8df505c60c8c84c8df1074a1fca0bacdf307ea480c357832722260afc837416382ea058c6b0815d14c9058e0b181751bd6039c02f81e31c02076c6f481e11bea082c0e280cd01b201c43a9875b21f244ac3a5828304b64fdc0fa82011be237b484c8dab054a37cc27984e5057e0d2c70186bd1bf90a0e0ae817482c705d406c80d501a2330401c803b1bda37dc100825d04b61c4c1c1816315dd05d6141817509b237e20baca651bd605d47018de7041607141068cbf1be603b417a86b31f2e10440aa83250e961e1226cca651bd605d47018de7038a13c45158cbf1be603b417a8f9709b128ae0668a2a82eb05d4066801b00ee0a0a7cbc14d02ee29940a6855701b235fc6fc855f1c0207946fa93c3018e37b41008d8502ea491a6bfc0cd1f7601da532c0cd01b235fa105c26514ca379c0f08df51f2e05bc1054a659fee29947cb4ff784ca036412d801b019a01dc7cb4a6594ca095c0a68cbf1f6f0a246f94a6584ca033406c8a64951b379c0f081e315193e5e1468d6082eb4d640ba8df8921f078c141cf231bcd05d671580cd02ea35f2105c3dd1bfe03640ed8de902ba243c130825b27ee37b41058df1078e43941d582830e3a2a4a7b7c4f109e613b46fc8efd9c0250a46fd4d8784ca3bf46c38dea9dfb09946fa83011e460a4c6f58df3081a1acc07683250fa2)) (q (ReplayFast.packedGroup 6 0x4041c4840107fe0e9420190711be60c943e790df031e38042bd857685f733040028113022a045c0088df5008a37ec315822305f637e2022c67b0cfe011437742fb84ba009400f800501b603740608def022637a405a84e91ad60be60e38dea84f3186c2548477084a37e212ec025018209e46f7404587123f92008c0110212044c6f481d1018237bc03e8117022a02d401280051982011431582231bf209e417c8df104ba19fc7008dfb09de16e46b642f9816a07ec1d58f7305ef1ec4141d117055909e6002827304f237cc6de8d6084bb19f414186ee808b00b4008825d0212044c6f480c11bde045408b8025003e001406d827500c6001466082830dde19f402242838af617c212ec0110212044c6f4807d016a07440608def00c600b408a8117004a007c00280db04ea1dc440a825d21de04046608e01050637ec2dc818f075637c433e86ef095210946fc857d08ed0a0e6f480630cfe01160228df084eb330413a8e0109de13ac6fc8dfb08ee19ec4c94275800a33048ed8df909c637f413a84e91bf509d635685130cf61bbc2bd85ee84bb004408481131bd207440608def00c601f408b8115016a00b4660876d04ea380412e84e309c237e46fd857904464fd212ec02d022a045c00881131bd2074403e80b5018237bc03181090eda009400f800501b61f4c3da8dfd235a03ec6f58df31ac2103413883250d5e09746fc84e91bf61ab43158f730cfe37c212eccc104b909d666084ef1bf2097611190568213007c01280052199004600f8025000a433470181131bd207440608def00c601f405a825d05061dbc88690c5100a04242ab8aa11bf218cc2368011049104260608def00c6044c6f4807d016a0744141876f218a00b423b8df90c663f8c084827304ea37b46f990451ac10a0e08a811309e613c42768e011bf237ec7aa93f484bb09743888e030e6609b670080050be1097608b81151982186c3774153822a044c01684f309e238046fc8f5520a903060ac8117022a00ac6608263018237e4062c6390c821bba060c117022a00ac131825b022637a405a8cc105ee38ac70184f100ca1184132807d050637ac6f981c7082203b43b7874b070502d601282ed003e001406d80b51bf2120c6fe80fb1c5502d60628cc1016a37ec0a98e03060203046fa4153805a00ac4b7863f0cf60d842ac40c1804a0bb400f8005016a37ec06d80c5005a00640158cc105f60bd41368df11be61a04060826304b6190419b82bd230221b40b940c1816a37ec17d8df10d0200b466083611e8502d606280c1016a0bb4080802b0942126c1b082f91bea0e142118de702a6380c17d82f51be237cc8378be10d2237b4170825d197e09946b08039220a43220a9cde7005a18fc23b853102a6047217cc361018a00b4660830105f2380c6f8863f0cfa15669b284768847108c6b080c5005a00941368e030c7e415a26cc01f004a03ec06d4423893603141c28361005a0094002849d1bfa108c6f883bb023a14c482a449b818a0bb4012802b000a096c4b78e0305ea37cc43082930903335c6fe42ff890637e217bc637277903166f782f71be20bf46fa8481077600b4012801f00324acc17f8e030056330433e80c51c0215dc29891810af60472062cdef05ee37c417f8e030cfe37ec17e8df509020eec6f483a5003e37ac2338dfd018a0304080802d0bf216e40c78793102a210c25485e5084a155c82a8df8890337bc1788df3000a009417682fd1bea007c06d82f71be200ac837833b0f21119e0028da48847358c17b8dee820f0bfc2af8633020d0ed603080631b16379a1b6c49b1bfd0b8e002830901ca36f2007cdef03ee37e478c87b50f72431482e880b001e15646f78df903ee3c643da905d224a13c417f80631bd6074c6fe820b05c637fc0b78d8f1bce0db488642e3890237e2007c4f105fe18cc0318deb08da002c00782e31c02074c6fe820b09021dbc6c78dfe85c73e6c5c68de685070a4c32341d381f6074c6ff86070a3a039c6fc8deb00ce001407280db0506380c31682e31be646447298333066237bc3238df504ee1dda171c28301f6074c6ff86070a3a2364349924c8507019c07d800501ca036c0e98dff0c0e37ac6c780e71bf20c4c1878def1be217bc0aa86311ee6155c2b58ffd1bcd074e74f80e781ce10ac6fb81d3091e37f20e9c0e7086a00b46f58067000a33040e98dff0506379c34e857902d22b3c56c840b070237d2141c0050506074e2b48fa281cf019c002905720aa15a46ff80e71bde039424c8dfd01f6463c0e9426d800a0bb417a83b483a70394033800501f642c469888ef2322074a073c26d01ce37f46f5800501ca055417182ed05e20ed66de8df285c7415c31590550aae15e46f381c9047a37d41058d5f1aea37c42118de884db37ac82a85791bce07242ab90570c5603140aa84fe847b3ff497a415584da09cc6f690451be5039e6f590550af2379c0e4855720ae18ac033800501f6039c70180e501b6055418787851be2058e8628ef481cf37ac6f381c915963742002c1c502c637bc0028dfd041637ac0738e0103c607940ef8de71bea37a459782fd00fa441c27d83b481cf00146fe8deb0bf2139410581631bde018c0e280e71bce07840ed8df51bd20bf403e876d0f4a0b8a073c0051bfa13942338d611bd6082c0738df902c6) (q (ReplayFast.packedGroup 6 0x31c5c5418f9bea37ac0e4814d04ca37bc1c6863112023f8c232823c82cb37ac0e4801f1bfa03ec13f826500ce001469f81651bde119c318823f19ca1d1a0b2c00500ce03ec6f2401f84ca37ac0b28def082207e46f381c905fe1adc13f8deb031e07cc3d187a721f61d2c9fe8867064e0e0c6f88df5057e380c10490231372007a0c7cdeb0bf2063a0b2c1651bce07e60b784991bfd073e13f8cc482cb0bfc6f581c905e2018c35b827f04ca059424c8dff231213842728efc831f039c7004165810237ec6f581c905e2430c24685570c5637620b1c27f1b1105466f581cd0237074c7004107800a041c8c84109874a0c8a083c0fd07cd04066f381d51991030666a8d60816f14642e3851c816b02dc6b0406190c20f9a022c69105d5007e6dd8de8802303f4827400b800a009400f802d0022379c0228df9020e37a400584f109de13a42718e031c0237ec6fe84ad1d0a37ac2878313061237bc6f981d310ba3582005c109001601846f780451bf200446f380b50202046c7018633001a37d4183830d1be637c413984831ee637f43dc880b1d3a10840604101801601846f780451bf200446f38101016609fc6f98309060605447018df10f0a18cc0b1411b801600446f380b502020c541878df51be207548d1400b8aae002c136406180163804084830b1be201fc05a83051be609fc0088de700c20c446fa81d50ffe1e7c08080051bd610340ab81d50aae46d42f5410983f2002c7008109008a37e40088de7003e00940028dfd1bd6036c0e480fb1ac2046c2ab855d1f4637fa08dc0451bf200446f380b50202055c040847f018337ec81b8df6801703046f78165062200446f381d7008a37e42af81071bd2046c08c80b5020200ac6608f9b0f0e202c084815700fe02040058df11bf611b431582630d020e1c3774165818237bc0b2827f1be60c1408441659bea01146fc81010022379c0eb855f016a055c0c78e88818305946f980451bf2073c7018633018200446f381d70abe02d408081091bb2055a060c0451bf200446f38101060637c40608f9a839f05946f980111bce075c0228df90abe02d408083090212073a0b2c0111bce075c0228df90abe02d4080827f02ca380c0e7c157031f01fc0408df10cfe37ea0b2c27f0022379c0eb80451bf2157c05a863304e6045e21493a308d9041e0b281071c06045c6f780111bce073c05a8025000a0c240848dbd22f635820b2cdf304fe00440bf93cb008a37e4002816509de138c7008dfd0be217b42989128820f041c6f9827f031d041e12e80451bf2045c6f786330022379c00283031be207ec6c881070aae15740c78e011bfe082c7d18dfc84bb04240c74117804a001408b80dd04fe46446f9411782fe045c0b280451bf2004400f80250056001427884ef1c063804189826301b60d8408e8531270107e602282fe831f01146fc84f102cb00440b2411782fe01146fc80111bce007c0128005022e0c4c0c784e301b637f407d8f22831f0044022817f022e0c4c08481659bce073c03e8061016a04048794117a796233c32186e9023901160088de7016a00b400c800520aa415c2ab862b022e37f40228d6109b203ec6f580770392099412884ff1bdd01160228df3005a4154298855720ae00446f3810102b615a470081d702a2417413f862b0022379c05a8cc127ce37bc062863f0232380c6f484f31ae9045e0169055022e38042b48dff01ce2fa20a9ce010ad20db208bc20b005a415c31590550a62155c0088de7016a040466081d709ca055c03e8dd91bd237bc08c80c4808b00446f38101005a01141828307060637bc6fa8df120aa415c2ab862b1dda03068698ef4808b009400288611b7a1202008c011008a380c1848df3062637bc137830f1be2455c00880451c060c4c6f781131bd20c546fa830f1be20eac0fd80b505ed011600880451be60c0c1828df11bde03043d881170c563bd208bc0c10f6200440228df3060a37bc1818df108e621946fc40c1822637a400880451be60c1c6fa83031be20eac1828def03f602d41414045822e0454016802b198203046f780451bf2054c062847702ca097a0a9c0451bf203046f78011005a094482b4045818237bc0a98d61050e017c0898de900220c446fa827f008a01f405a84f10ede1d2c204827f0705054e0898de9002203046f783111bea0c2c6f883ab022a0f1c06780191a2e37d46f5840d04fe0c5c0fc8ded0522105454440c18022033c00c80c104ca09c42b840c184fe011400881131bd201f405a802d0182380427981531ac208fc6fc839504fe357c6f8830d1fc637d20a9c04500c6044c6f4807d016a1dbc86281531bf21ecc78c415b893e37fa0a9c02d02b64152060c02d018213c49118df88183011413f86a2808b044c17c8de8802337ac0088e0302a6044c6f481c7008a37e40168395018237bc0898de900fa02d4012801f000a036c06e825d0e8d01160088e0304ba009400f800501b603740608def022637a403e80b50c6613c46f581c70e8d004612e8025003e001406d80dd002237d40608def00c6044c6f4807d022e045405a802d198201146fd82fb031e09d4377867d11fa37c40b281fb22ae1ec48929117101a4434156818504f1063e17d86ad0d5e33040028113022a045c0088df5008a37ec12e8025003e036c06e8de9016a) (ReplayFast.packedGroup 6 0xe3a030c5b92355007e0ee81ba801f0c2435e834c80171a3c1704005800a379c0078f22800b001400781091bf215bc0be4005801e35842fd801f001e358443c80051b6a03fa002c00b000a05a400f80dd0196003c6b08cc101fa1fd46f9905508ea3694179861d0e26018c6f7401f803e030c6fe80611bf2003c6d78d60803f007c0618dfd00c237e40078d610182379c0eb81528183030c6fe80611bf2003c6b0856f06d9007e0618dfd001e35846d680611bf210ac0608df1010e030c6fe80611bf201b400f800520ae2cc406d90551bea0c3c07840c1818637f406080611bf2007c08d8def05e2003c6b0827104fe357c31584911081030e06080611bf201b400f811b1bde0bc40078d6104e209fc00280c301ca036c1878df101ce357c3158ab881cf030c0308df900da001407280db062a039a061c0c31bf6020470180611bf2030400f811b1bde0bc40078d6104e209fc002862f0eae1d1c073cdf5039637aa061c0611bf212343158e03018637d40308df92186030400f827f023637bc1788557001a2a846f340c380c237e421980c100da003c6b0801f023637bc13f8005166237c482a848d0c56039c1338df7092a37fc2b794291bce075c70040c180c237e406180c11c0613b46ee40c1800a01846fc806d0186380c2768dfb003e046c6f782f104fe003c6b08271018204046fa8b31166e430a061c0c31c02007c08d8def05e209fc0078d6104e203040808df500c237e40368cf48187007c08d8def05e209fc0078d6104e203040808df500c237e4036800509e613ac7018dfb062a43fa060c0611bf2003c6b0800b000a367c0b4856f02b50186005800500c2030c06081170aae367c0b4406180c237f40078d6102a212246ff8d551bd5054608d8def0c62007c178800f1ac209c413f8d1e822f045c27484ef1bf605447004117803e046c6f782f1001e3584138827f0c62045a0a8c0611bfa003c6b0847f1b6e338c28b40c1803e046c6f7800f0181046e08d830b1be20c4c701801f04fe003c6b0828b0d6605441358dec82a308040078d610236034c035800b092e37dc02d8031085617ea073d41501cd046e035800501ca036a084c00f1c55007e00f8df2820f146405b904681cf130428c40b586063cd2030c00f0e7d007e0078d6101ca007c0838dee803f007c07280050c5e18c47018df906124b4200fc01f001e358403685fa803f003c6b0828d003e380c072800f000a039c0308def0c8e466406d8df1016a0c1c03f8f731bea44940078d61092e127c6fb8dff242a3dbc0ec8e0080c3003c6b085fb001e358418280e5000a0182073c00f0549007e072800f1ac2001400883e6801f007c6fc800f0212039c6fe4109803e0bfa031c86d1be9007e00f810901f637f40319056803f007c70182e31be6042407d8dfd01ca019c005862b0c7e37bc178827302361f44892824303ea07dc6f6804d0062018e21580628237007c70182e31be618fc6f7827305e2042407d8dfd0d6e073a084c01f1c060b8c6f9800f01ca37ac033800501b60bb4189830f062a37bc6f88df504e607ec084862b048644943e890991d4504266f5801f1c060c546fa830f1be20b8c6f983131bde09cc00780c71bfa1adc433877d0fa1031e07d8a5c803f031c6fe801f1bf2003c073d0b11af9031e00f82fe80c7123c6fb401f803e3edc00f80e5000a03e48c881551bdd007e0728005003e37bc0318df301f24642031c00f003e37bc1068deb018e38040318df5039610340e98dfd09ce1acc18b8699001e37f436388b311620c82031c6b3062e1a6400780e51bd60c44484825b1bfa1b1c46683b509ce018a063c6b3062e039434c800f1bd6019c00284f3039a1ccc6fa831101b6096c07d83b51bfa1b1c031c8b308220c8200fc0e71c0229bc27980e51bd6001468a8df3060e36f2007c0e500ce001400f8df300c6082c6fe80111c06003c43083071bea1ccc08d400f84ca007c6f982951bda0a4c00280e500ce018c1058dfd0022003c701406381ca001400f8df31b7a007c6f982931bde09946f582ed06120c1c1818e031bea37c431781cb1abe139c279811b1bf9007e13280e51bd6019c002827f003e37f407d80c701b60bb40848e0302c60a446f780630c5e10440a880e7070638043e8874b09e64494213876e82c7042470186b301ca019c00f8dfd01f6001406d827f04ca37b40b18def11de09ac6f841638d660bb413f8deb0c5e07dc1219067224a0b043e88df110ce0c346fa41099bd60394033801f1bfa03ec00280db062a37d40e5840d062637bc1878df103f60bb4132800b2392090443d8de90f6a06843fb8109032d031e00f8dfd01f609fc13280e51bd6019c00580051bf2059406381631c06036c189830f062a37bc6f88df500fe07ec7b9840d03963c743da84ef0f4a38046c981f082c7031c00f8dfd04ca37ac35982f503a638040e681cf2822058a063c01f1bfa37e40b285f3018d059607d80e500ce0014318862d1bde448470140c79bf2031c6f3801f1bfa03ec13280e500ce00140c7816500fe117c6f880db11de0c3c323418f89de046a0b2cdeb02ca37d4179806501f609fc6d987cd2366073a0b2c06501f609fc0728deb00ce001469f871f1c061acc17a84f1039e1f343ff81cd27f23802063c27f062e37ac20881651bea10540c782911bda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c01888f9144a2df412992a5052610748ff4a25a0aa4a9414880730526094c12680e500ce00c447c87f50cca107413448f9825e4dca3afcb59088e2d3231bc3f108310a4682a92a504b723e433490070cea2b1a088cc870bb2324a030cc7d1f523142026c04d04020a443af807704b6033c6c280610e2603240338a4b06aa0624210406184020134148825b00ee033c6c2871301f603340649045118e1d7c0338a250c6e2aa4565836906aa428c44186ef203e2a949c08ef914d234140888a6502e2135c0308f47159e22a623e88a8959f3b547fa8e3901d929a6026807726ce29a2030c0611d952b2e0268201052208e255cd0030906402a554c291009a01dc51280cf1b0a18dc100825b0ebe08e42c5871301f60324033835511061bbc8728aa8944b0804026829104b601dc0678d850192019c5124aa9a03a4aec9c08610954b0a44026820104b605ac9cf439f80f6020470f428982360efc39140ed81da10447b582890f461f841cf4aa199223cdc6394a9f83064bfa258c0d11aae0ff2030cfc11f7a3f3c7e28fcb1e0e12c40304a95981617846074a8d8dea1bdc62c4a89a03a154a441c883279d29be53d8bbd073a2e52534c71307230d541c84a65811228ac2104a5d979e2a041ce8b9a9497013411c4a2b8872292a514cb3f17f5289638982010c8608e430e8420942f32442ee8c7294131a4431182b50d09280615b917093f708ac1be49f9a0964ce225dc087097526e6610844b1869264e31086230f3d26360338075231d096e03b80cf04b5248e033804b2455243e1e589f88d6740343598fca91fb078420c916691df067c0dd48d9a71a06ea088c6ef06f2044457748cd81fa147245ac07f00f6391a458c5c70a1a1b2426d80f5116122ce37386eb0c8922c626d8fbf09a9228690f8a3490f70ad431193c090db369c32648678e0a176439c4865a0f21eb242ec529021216943b7879f0856153217bc3e305ed216e00b940c9087176417b48418bce263240ac31507f90f861f088a0901719a454f4805a0ae3d7a17bc18305ed200e7a493870b091ffe91e8a088ff7089411680308ff3034c1fe40df81be22d23fbc52911111b461f1886f223e21fc36886a28feb19a49874603998e211c37b84470a0216647458603035212fa3f4cac918320e5c5be47e7952a0e6453447d38d021bba3e8cb1d17491f3e84693ec8f9b305c8888b7a8f730f8c89c47b58cd2293a08ac1151d99046608c819c8f53149c3d447b387961d323d8c5a520a91ea62f085608f4f19bc3348c908f3f04c409f80308f2705647f847878b1e461a3c2c70724c50fde37e83f6806703f401941d38e22074a3c1c0f91af5003e07e800e8efb172c98840438d26010a3bbc20716011dc62d48c9e8edf1694a12476d8e223d623b2c68d27b11d6e03d8a288eaf14a4a0e419f83b6067a3aac06727c91d4e37c914c8e971bfc8354747a14a406a39fc68d26c51c7e3328c888daf0f643b246bb803243b2351c3c9272d18f637f8eba8c6b19a4902462d8d0612ec34445fb96462f0a2f5c057212917962e386128af71b94863426186220982146c523100249cc41e828d0b7515c62fe85bb0ab313d4250885a8a1f177479e44f18d2a087a1dec697077a485c95944ef83063b82276c44b283113ae23484e58bba5062271c5d91e79138637b87a889b317243f344a98b5e1dd224dc183263512061f1920088e70f5443a446d87b621d2233c5c527b511962e3922888530e5480c83be884f016c3aa823a88472cac134cb9f07322f52095c2690256434c7fd442183e63e9a206c3db012240a21f3c6890d060c3c35643c78b9615321dac07f22590ec615d821287570d4c1e58372872b0c441314387a6560dda1c2c04902e50e0e1f4835d10b10db67a884d0864f21c4268813d23710c962cc844b23b90c8e30a86cd1d1e1a12190c44b1d150c4e031864486170f8c89942ff8896112461141c98392448a17dc6bb0e5d0be62c985d5213d0bde85288810fd220dc36b83b085e70bcc4fd83c913f10bce1e983cd14490b8e1ed83cf15e901b6036936c854b0a941718aa8808300d401f80411b410b8e2238aa4855b016416542a588962a9214ac0e91fb610448bf428d8962427a141c1bf00a206f213fc11123c109e675b838c84ef093c1f7935084eb058438a8253204a0e4c2c286e10dd611bc9b8807302f509ce2e281410a9e1bb4295852d261a0dea138c35514964a5a136c71104a6429c9a8816127521bb437086eb0b0616149b381e508de036c9b8830700e6073c14b426b8bb23aa42de426784ee248a12ed05f04ba19a432e8c9884bb417c64e905f264d090e01782bd061e3f52120c02b003208da11fc691056e0ba211ec693204d056e0a1815a841b1a54116927a841714a42959236841305741ae919283f71a9445141f98d4e036a0fbc4531f5907ce9f884d083e30d5409e837a83b305842d4818f04a6095c26881d90a5e11bc2c241d9839e065a0e9c61d08de190a0e7c057009a05e20cbc031025e4e7a0c7c355261105969b3910e82c71a5c175415b8462349a0aacc630bba31f20a9cc6518fd05460ef872282370d749d841178d1a502c34141098b4a21a2080c335083903fe99b817281e31a4415b868881cf00c480e84512825032e07b80a881871bdc96e40c18d2e3afa031c6eb0dc6) (ReplayFast.packedGroup 6 0x6249db471d83e2063c1c981590e372dd49db8189246d0596337871904ba1c4c30d825b04a619143558699276e1c6c38e80e5142e2a8460b816507322dea550c2530e26039468b8073167d285e2308d152186415450b8c73154210ac27a848f0a02506461b8c570d1e172c26a4d1781ca094c45d832f0682345c1f880da9a2f039414e838d0682057406d41f1845e07c268ac66f192105961aa839302ca0e3a435c35510e221ac1bb4cf5982a33961cc8b7899c734141ab8377044e08bc37f8ce184fe04bc5a6492f8a5e2d320adc35702b61f040ca892e854f0d6c153488b8d4a222a66bc219081909ce2d7827299ab1a4c8ca4cc98b421fda421c3cf1085331e28685e4854f1724163843b047a507c02482a70c1d331609c817699831a5419c82e4997f029c2e781be993f174c2324be9a7ee4e524e3cbe9014e308226ccec509b2271a64cc5c9037a067c0bb4c898b8e3b0a63fc6ab01b531f609d81c3037a01240cf817298c71bf42e6854a8a370d0419780da86ff050428d837e98a314a45a64c23828221c2194c329066e036a610c5cd03852fa62e6854f0aaa14ac5f44779827617342d781c30c26470c1a441478b9a051c3bc834920d2016c7394bffa7fe11623c5c78b01cd2fa622c8b9f80aa070a105c6e904152e3614c8dbd053521b637486ed10d92a260ee81bc802b005454444bb802a12ea441c0151105264e00a899290bb005442e45eb802a17aa3fdc0150ff51e7e00a879e8f2700543c9462d802a18b2210c0150841136600a84d8877b00541de4b8b802a4942139c01504e5076600a81d8832f00540cb4275802a09d213fc01504fd2dd600a8fe6969b0054989426d802a09b259fc015249109c600a827083f300540fc4b3b802a43fa008c0150021039e00a80e6966f0054a2b4b31802a4dc2597c015257d2cae00a8fa6964700549d74b1d802a4eaa588c01527150fae00a83ea93bf00549af49d9802a2dd24e9c01526b5272e00a9252938b005498649bf802a4aca4d6c01516611e2600a878889ef005427b4999802a47f24c0c0151ca5258e00a907090d7005443540db802a036a018c0150061257e00a901c92af17242a5492f84661cc2492c6ff06aa369a47fc6ff0479234e30d93d488e3173c23848b7a13a4b9c43848ad8d2e029c174489d84a6063a358c6b1097119c615b928901e1192e9c980f5069908ce00a82328c8304bc31ec0152645167e04d8a00864306549aa40d587aa4c6a035c693209101a622883c680cf00540a19360802b005484080670ce241ec00a4067802a18f43258014804300e40e44015915a23fc06a8641116e0cd403580670536005401089d304764b042c588ff01aa190445b833511a6167c44e83db00d2019c0b9811f02820c844c048ad91fe249432088ac924b19bc33480d50686272a48fc68f0b8e1faa456c669115923fe20e80d48c8319d4320867313bd190613286408ef3051c3bc86ed0a9d23d64618418914b0f3c24d47b18d221a122cfc06900ce167a320c0d500d6019c00a80211b523cc4133463d8b664b020b1c0a702c518963128eb88b3f04e40b940d7828e4e14a0940d581aa035c2cf40d581aa24bc06bc64101aa035c96092b10f6201a4035857b27de18f44cc8d05023e162c8519083113a26041ea87b58dee48c23d8cf2f1389167e334891e81af019c95e806900d603548ac86410b164ac492c835d07261c0438a859f0f620e644ec89990b5e11a44c080d70f6a208c41687a913591ed629092e48f6326fc47a40d780d2019c7a240d581aa247c390870b0ca6249206ac0d701aa01ac034838d0af64fbc93e83fc8c83190433489568c83258c320870f11fd19064b18ef312c62294390457985760f1228dc6fd12be0df4320851b0dda1b9c375835b0b6215e498687550f6201ac14e8649068609722bcc37d042a257c37689fb0efa15e43d08b1d0cde1bcc3da8669162230dc874840c963b21c432085b10f424cec32085b110e22f3a577c3cd079e281a567c5870d0926361a0841c86ff2634320814112be1b9c856887106fe0df437e8237003a1ec44918aa58c6a2a94330866d19352a965648653159909ee02d827a931b19042d2895f02822634438837d022a1074548d04502e526360a0895f13f61b9c85690f504b5248e37586e70dda192497088ce8a37050443890830a3519060a0864106f91b1e3418689061e375a320c41d208a05f231cc6390cd219d4548463997e619b45494579828221c42e68385a10e06f40e18a2707090dfe1ac895e869317342aa42918c72190431f829120aa0dfc07d8349009601dc9eb824d01ca248c39486c286930394148863f20aa0d24149837f01f626340af81770b52338428b4349852241541bf80fb0c7e01dc00b834902de15e40af91910d861cb4349860d0a2d0d26148905506fe03ec31f81770b52145c34983490f061b0a1a4c29120aa0dfc07d81770b52145c3498077002e18fc033825901b61b0c12c81770b52145c34986370692008c39784c30ec90dfe31f86c70f0603e4182829300ee012c552863915960dfc93f841906910dfe1bf89ce959705840bb4aa98b521842552c7290d8129a639085b48feb1fd45bd46b78d621adc7e84a65891e402a47cc66517ed0a46148825311f2292e3348a258cde2f3247cd055254a0a44039824d01ca)) (q (ReplayFast.packedGroup 6 0x1aca4fbd2ed25f1093612689f697bb03fc2e78d70945b360451683d517b936061e483cf146135c695c898d015918f6595802b0c7926a616d89a88c8319046824c6b8832308676f81e102f5282e1178e9493ef0acc10949f393e627dc1e68a0a97b747ec63d4b9d83b606cc0b9420d81420832491c6e1124527264e4829c82ab05542ec8c6a965322c46b88a3087332e741cc8b2894672f6c50283d314652f6e1ea83db15f52ce61a48eaf18412bce1e68bda80cf2bcc117822700cd2bce1bb837d0286277a56ecaf316720f3456e406793be019c1bc4b9587322e526bfc3ed0bad2b4e369862893e70f6c1e78ad2839f073c11d494f93e608ac19c894e9afb00b4595427384e60b9262ac65d0cd231524dcc447137135ee33781651799314637e8c50901f203c7c44d778b4a14a42e580690f3e04226bac9df02920de26b9c1650cd247926b8c3db15f135b62d484d89ad70f6c1eb8a0a9ac71a5448682e505ce1b8421d923e9887165c2ce8c42854f1bfc4bf8139054e4d3a6b0cd6124b530de2238c369ac31e841fc4af387960f5c5794d5f82ca479268fc98d07d533e65ba864499cb0fb44e5467582ca19d43348a80902b14c440a4c8f883a260620c860d1302184a61ac0cd06952b1e3cf93de949b144c8874a4582ba0fd41c6484387e222ca40ac71527a118d60ee881484e748fc17341758a22036a0b2c66902ca210c67c863502ea03941398c8f0cba3392501c5c50dfa04ec2d783490c263dc48e181c291630f4c1ea8a0282cb197456381750c6a19a46478165108633e46388a4518aa14842ce8a4d07aa0e645bc878f03e222c496b8c34958f197468f81750c6a19a45634d1f8cba05d431a8669191e210c0b28a4d18aa0f542ce8d15186a111c9398c829a2b16a46634c8f8cba3052458ccd50d2614344588345095602a422d904897df19a48814aeb87b2446a421c65d15d619a40ba884317de18d48418cf495d719a40ba884317de323c31a8c55246a2de42cdc59b1905210e33481750c6a305464783e3246a2de48518a4d1086320a17bc40b0bfd0bce17982f7079e0f6c5754c0d805e007411b463582ca05d431a8343130e303263dd28b18f533e60ba8634982f05dc0bd804b207505d60ba863702ca05d4606c0e513952ff64af86ee96e35054352894127d61fca578c68d0d4a1b024fcc1eb13d922ce0ae838c90af0fcc1fa80da90170f4c57846bb8e521b22148d00308fa3fe20a4c1490d7505d60b286a5052205d41aa86ff0e262dc44058da70c85202e12b80e50c3a108238dc5cb09ee153c2a684510f3d13de2e5852b12be1e7c229855487df187c374861d0f3e153a17bc3d505e505d60ba82f705220d541fd885885ef039414882f7031e095c31f8cf90a5e108217bc1d30522039417b825708410bde0c7829185ee1c6c1ce83992879096600c80a111b105d62d4816504b21aa40ba816501ca179c27b86130e5a1b246de93a082eb05d40b242598b52059414885e707de0964405440f8eae103a405c647116640423fbd41b0a9d05d635480e502ea036c0b388410b0218fc2bd4175a0c6144c0ba860c8e3719d440543ef81ca13dc360872d0c250a460b081d313f2160414893a085ef0fbc17b46258e5a1b0a2c8c7570b42103e22c87f687df094c38980e502c22cfc039829b071f015c0b942f78c4a05941c7840f0e364dac17b858b0b220fbc42b42f78c4a1c6c9b5825305ee19a45b4462582ca0e3c20783990c4a162c1f78bfc8c4b05941c783992892094c17b926e87df094c389836101ca18921c7c343117603941c7898700ea0fbc06d4b718c8a191c30e9054881f305c0b2838f0e360f749b58595081e30322cac66916e1103e2ee8595081d31ce1ea916e982f0e64606c6690e32404c1298c0905ee30323c5c13b0f152fc6039829a871f094c38980e5071e0e34459815d0d52036c5c5807511751c6e129871306c2039438d4a4f9f160b520b2c66902c91c6e37f835503e21c6a452c10d03390bde29387131a2a178437582f68e07149c2f088a48c4b082c9ef8889027e2dd491b856188564eda17bc7030e264edc32284610d32158489e8d7684eb148431241658e32097417b81650e32096c07285a904e90bde38c82f704b91aee09a803085ef19bc17b92a117e21c4c63986bb149e1c6412d82530b2e32140c18d151a3e450a17bc66f182e1c4c63986bb149e1c6412d82530b2e32142f08d1505ee0d745f84d558682105269fc3ef04b20c4c20a4d1f8d3222ca24dc5270bc2126a138c71304a60d8437f81f104e10bde1ea82f69a2b1784293838f07260f740a6911c86271c4c183830906250d861b093cc958f3054522d0a319c91aee38c825b01ca1aec36cc419083a0fbc1f8834101b51aee33790a3234a2dea0b2cd1502ca428c3378b7b0d760e6c56346bb8e3209743378b7b02ca1bcc68f870316f649c45f8835304a61c4c35d8c730db2315c2e6813b037a05fc642819f2602291236cc5210f0e221436c87850c2a450268fc66f23491aee129871301ca058459f813700e605ca328d11516c5059633781650d761944563839d1542305a35dc66f02ca1c6468f8b7b0d76097268fc7190732305c68bc3e921d60972550c71306ba0fa48e59242942f0f541ec8b448d77416c117878f0dfe0d74072871304a60e4c35d863d16ea) (q (ReplayFast.packedGroup 6 0x2c3888251060a0e541bc80570622081c1008648872b248c128c00b06fe0944113822f06220de430c90ab08390c4637f837519c1094600589c50e220df41bb86ed0dd60d6c1ac813d1522410412883352722204c4074251852e105412881e50801098e1bb8359072a0cbc131430592460dda09ac00b062213446bf88d71ea2002c18285150622134443881f31afe04d41aa86ff031e03142b38b70826b0d5438a86ff031214a409a85eb20ae216c06292570ade261246bc35500161c5437f818920ae22740054311862242040054311860a145400583111ac2235c1978d8d1afe0dfc1318227045e35c45b88da98dfe273c21b8b2a9ae3002c1ba8d7116e12a46548858884c70ddc14d835904c536366b088d7001635fc2378d8d044e08bc5954d8d91ae0df46c5c377027a277a6bfc3050a2a0dfc6b34d75801635c62b78172862335846b889c9053a0c4420a4d719ac2235c1bf83050a2a002c6b8837d06f208bc22a89df08de203a6b8c8d700161bfc14f805706ea089c6704d61860a096a548c16d0afd0c160059081001610741a1833d060a1c542688da927410c1620e833d0f4e0d1c199834301b623f4182856d95220df2182cd71083a0cf43d3837f1ac20d0c00586ff0ba20bec22a89850ada159c09e812f060a33e45524d7186fe35846b3c455101d31b6636806c9ac310741a38516860b0c1478240f38c2618442f380f297c3081c4e74b719ece484c4c2cbe1093e124c24c8dca8ae737547be8f80892315cc4c2847f09223f722b9cfd71b7e12147e941a58c363392002c5731ace11fc70d800516e206947434ce5a2f224bc0184b719d2211fc74943f78c360fda448c68d11212a9e2818aa68017002c5b88ef906f9002e09c800a98d7134482d8400987b04e40be4be9889641b25f0cdad091e125c6f04b938b9a173c22a4b71801604e46c54aff8d4a1d945f4941491a71a9446946779ae219dc32349859b8211e46e2400b86fe002a4c0cc6d011210b46ba481f8d1a1a94a2647a79aae066a111d3850aa1004e2e584dc8017207c11187a10a920974111881f130a0ddc00590c3083a0a4c30c400b84462e4c897881f130a0df437f83770dd61b9c0b8854909a2416ca0087a106b20d6c37688d70d8e1cb4347841d033a1154149832f272226042f4800b00264aec57f8b71091e38e43d34aff9eea3fd473c8aff1f612e4e080881e930b3be41114925811212ac31e438987da1052005c51505de00cc59d800a8447207c11184d120b6358440f8223053e207c505822309a2235c1bb835906b61bac82d8341066a0cbc9c88813053647bc1318c6b0b6a247c20c838928060794407860f218618fc39682e09027115458884d28447207c3d0822308390e2618880da8447207c111817b068210640f08389123e14649994389844605f41ba86ff02f610646108389055a249440992bb1ba9088e40f8813051e0d0450586ff0b6a247c20c8d8b08aa04bc1ba816d130a235c12e82331b3e1b9428c880f2186088c34583eb17c12616197828f0682210c1c992570dc6062c06d48139726207c50590a111ae18f440987210dc641ec6c68455130a1a3c1f348138a2a00cc7ea47e58fca204a40fcd91103d2dc68078c3d18be4b1c64b481f903e33941bb905b23de1b9c5b88aa499cb207c6c5812f027a1a343a2841d083235fc35e86a508ea33946db8dba99cb021c6728be09b7713f431182369b6f26144074db58d1a1b0426186829aff3fcc571481f84b6207c8f74acf8d2219fc2559452903f2b3c682835721b235fc40f4db38d5a1a126d7c4550a2a203a15ec30f05792b3e567825a95c71a14343808904652b3e390907b21421b8c20e8ae317c21a445674dad9fea12746e64d8f9df2363a6c5cd8b0831130e26185169b57021406d4d8f86fa012c3d08d8e9b233be46c84da990e20d549f9816d0725369685590b7082d367e6d386489b27443c0bd4d9186fa012c6c7d40100ed363623a880e9b170de408a81729b1300dc01a8004872b0a741ca841698db016402d837c98cb11d421e4c3598ea1784643415398ca054a5c9c41d100e16cc1c3904518d52e1e2808c3c9637047c848415398da17840a94ae3883a10644618307186912a609d84a895b32b645ba8b3095a32b445718b1a94372e4c50d8b871752060c3514af3887e12fa405c08701060ba20fbcaf30792202a0e0c1c102821df40fb897e9ad70324069834c95ef17140a093850a9d1ebe1e2890d0f5d12a62e481c30142230425485af1ce60d22579caf315ed137e4ef83768183137c58880c095a30f441e98ad0967f0c141314b3792be0acc78d42958df60a520fbc6ed03ed19061ab8640854f428c1534313860a0c4a0adcd5702b51ea638387a895530f346b5406b8a1a01aa546c5e715510e7e03e839e87031bcc5464115870204523bec52b0ef9076638881d8832f065c11c474b8e2a2cfa02fc05f21790bf60418b36852b3b8c3a54287850e0a52006c2fd0019361e348945487330e645e94945a56a2512582cb0526b92cbe95a8b2e95c70f5c5714b058b3a2c126c2c695281d165e2ce8597174d360634b809f285535c621e86e50c91296e051805c8963034c2584a5982824e149ef49c59aae338a0a4c149138a0df20fbc359029207dc4ef463d93be18f235bca5907ae0f4452d46b38d6e) (ReplayFast.packedGroup 6 0x1402580f3044e08bc05b89250e421b8c19940f386fa0ddc09e86ed0dce1bac079404b80961c940d3404b834e012c8f78227045e244c595404b834e16ac128800508aa002c37f802d003a098c057907b08ea14541fc819d009612440b8835a80970bcc02542638ba2152a128c1a7001641ec20741a7855a09440d3822f044e098c49283330c4224cc5954263855a002c9a2800504a2069c117822707f20cbc1f08262865f069c002845504a2100400582ad268a08bc11383f90cc61bac31083791656415c0b880c9065d198e156800b000a069c925845504a210049a2822f07f2249c31e802d033a2f3c37986531cae3a6c52a43e18c42198a131c4550802089c37f8333091a17441318fed1fb2123c7f442ad84a21004a2042638a2e3dfc067807513910946111800b034e00141fc8149016e0f8428a845525923f647f4866904c6141c12840b7845e089c37f89250d1e0af437586e30c420de415680b716550af634784d3057a1a0a1f0c0050b6a002c0a484550a2a0f8430d825c87c3002c1fc86ff07c20de44e7817109210f860d3924b00160fe41ba81190cd20d6e1ef8a1e834f069c1bb83590dd61b9c376837d027a04bc002835b07c21cfa3c1c447089630e239fc00b268a04f409783f9066603cc7a48b11179e1bcc7e98fd909124aec8dd8dbe8de711242258c2487c3002c1fc833301e63d24588814925923f7c23e8fd886b70df408f80050446002c17992c900d9069e1bb86eb0dce1bb41be813d01e60ddc1ac800b07f20df437686e70dd605c400285b5034e0d6c9a2845507c1198e0728b2a87c30ccc200848d152240fc197435b82e204f4097800b07f20ccc20080f3091a2c44548903f02920cba0d3c00506fa047c0d3822397aa19945e741a78016162c179806c829319a44ee40f38dfe249434786c680db1bcc43a88270cd219bc079400580160bcc1fc8141148e0de4113822f0dda1b9c1ad8005215a4d141f081490efa492c08c806d188217a46a08f111d4a39840d38a3f2402290a036c5a5044601b42c2857f02be17b22f3c1a714ad00160a0837906b61bac523822f044e002c1fc81190cc616942f485e70666249c49289812186492c002868d03ce2e2c9e28172800b05bc0b4938f0009179e17985e68cc70de437586e70dda1bfc2a782230e5a260436345e78de61d34334827b11022774852404b8dea012c88f87070e0a2ee22d0c3db07a628d20c5c6e90316257a2bac2330d4a4d222b6c92703f22b8a2b3cc950bba31da24dcf3317410bfe37a86650e920bfc4298628881f275c32989dc8803505430d87650d4a4e721cacf33067b2e6c3348ba086671a3439f8682865f145c248432b81b203341a6431183321f2a002c3f9000a286424843059b8e11fc7ef42e3a38e05ea165c3570782289c0bd404b8096054a13dc1530cc62f6a11bce8b188a28e4626849b17c907ce25584d281e7315c46e8c848097012c0aa864f23f5012e0aa864f18f5002e079800b1df21342005c00b1b1e03ca005c0f3001604046c8400b81e63be40059081083a1e9c1bb80f306fa012c4ef800b0f061db412e40f383e6428c07941f381e6002c6b681f30e8a07cc079800b06fe04e461e8173118215bc6d741f383e61072100c6e70dda17b42c441f381e625fc0f98201068630343d380f306ea277c0298963003e1062100c0f312fe07cc3d38237119a0dd413d8201101d098e61b8c5684a3313c2238c30846f0dd4005832f068205cc0af80da83e74d3c07941078e8a096a079c0f3020e002c2d493a081e7107411b800b020e07cc19e87a708320ccc1a185a902fa05ec1ba805702be293407942378016041c0f9833d08320ccc1a1837718d623f42f385a91db507ce20e800b020e07cc128823119121bfc16b832b05ba226c20c82631a0a08dc2d48b7084c70dd40838419001616a40bd815f238e3f92128c41d020e002c12885a902f909460f9810700160dd402b825108320c1c1a580cd01fa03ce7f982410b5203cc7f242518f4e10641978107131a002c2d48d92846f500c46141f3820e07cc00585a704b5081e2d08cc90856103a0f9c41d020e002c19784190b5205ec0af8c6a832f4c7c589410780164204083413591ea1072083c2070e8a041c2688207045204d434b878f00161c541aa81f30dfe0dfc16580b7032e3d4205bc083016e3b920cbc3550dfe4c140cb42078016041c0f984d1040e041c00584d1031e0a3c20e40b78112032405b84d6840f46e40c74107820e10720d2caef05c628ba083c1a506862a940d2833d0f4e0d0c4b188fd0ada06941a1833d0f4e041c005896311fa1bfc103805706ea08dc5f0817a840f002c388833d06661bfc82d83770dda375ca0a41a5883a041c1bf8135119a081c0d2837918da08066ba8984834b04d41bf8107119a081c0d28200840f005c04180892316135a100c25b091a0cbc19a929504c608bc8c584d705de21820d2c10700161bfc23788cd0402362c02b8375040e08a40d2420786ea015c37f824116ea2d344e7857502f50806083800b0e220dfc37f820106ee0ab4113822f1b522612100c00b020e11bc50589de820f0dfc103810704021e84552420786fe041c100825c820f1bfc00b80290192355c0cd943f020e116c407420180161c4410087a112460de41bb80571b4a0c4410386488403)))) (q (q (ReplayFast.packedGroup 6 0x289c662422b811210cc03342018e923a2c75c88530a71055631080af848607ca030c005015e173c03040af800a02bc4bf86eb28b61bb409c8155087a0626072806682ab11545c98384822301240e140ed8c420cca05bc309069902be00280af02721292057c00502720224033842d015e054c28b807502f902be002808900ce10b406b85b5001600144bf86e70272516c0448067085a10e400e83f900da02bc2488e65271e23bc10040af809205bc0dd8e850b11001637f80af000a011e2e387ba800b00146ab8641015e3f5402380051aae19041ab86ff016e4e645eb85ee816f002c00293dd01da02bc6ab8641008e10ac37f8a0b06ae341401681890c76055426b800f005e25bc34c80b70e0210d408f908304ca0c4406c81c50d5a1c942ba85570afa4b2408842238a7622fa088c1111dd23e547e78f5705e210448df84fe834f0f741c0874e822351045d981a7089604420aad0bb062102de1ab86ff031210dc4e78fd50c7611d2023c047123e02ba030c6ff0f75011e07680af000a355c320905b21060d5c505800b016e0554066939900c23f54023804d0e4a1a643108d05023e00b41ab8d570dfe4aec11186e50e0210f42ba843f0a3a069c13d8ab884474aec1ab86ff085e19241488c3f044631020aac02d06ae0c42030c0051a0a05c42c580b701da02bc08f905b042a355c320802f21060d5c06c93990d1e3f54310869904561b94380843d087e16d4385842907ce272435e80610a8620a4411885320421cd45ed8d1902a9018661f873511022214412884b1e9e40047c885fd0c620182115c005210629a205bc00b000a355c320802d06ae02dc188939923e902de07680051aae190450580b70dc64eb421f870d0e021bfc682802f04fe00b41ab8b4d0b1600146ab8641015e341408f90831faa1a640d38c5504472fbc32e86690b35069e5d985431046408439a8bc30bb22f22076c0af1416249205bcd571a0a00bc13f83570dfe188437740af800a4f746ab864106ae002c37f80ed086606240d38725015e02dc3b28716818b163c62c40b7a106341408f8711055a1c941c080c5016e03cc4008bb3178620ac9dd40b78b3a02da0d5c6531805031639282ad288203cc74580b6815f001484180af01da069c39283570dfe355c3208189086a00b4505800b04461c5c062822b00ea14640d5831084572dc4a03829c84470c44a018a8c834f02bc076800506ae1bfc6ab8641031210d42198d0527ba002c0b881a7018a0a743b2802d06560c420d3c5a90b661c5a076c005210602bc82d8d570c8200b468293dd06ae282c00581a71b36088c1158251208a05ac15e84550be60da4076826285970f5450340ed890e124c7dc8ecf01da3cea131c2ad1a0a047c1ab8d570dfe0b2c31282630a3e15d2165c3810c1a174c5a1911f07ba0e5215ec02d0b024e6459987ca855b2ca43298a3284c7138405b4251800a355c320802f06ae069c115842904460a745c5817b02be011a115d05b0d4a191c147868d0d85088e05781a7000a341484186ff02e2359c304854a83574e6430841a7800a420c22a8d051aae190401683570016069c2b980750a32054a0d3c171101e500c18840af800a420c37f8263015d02de5d68653175d02be0028d570c82341484183570dfe02bc05b81a703121c3423a41a78a2a359c0b8851508aa054e7f688a91fea120c7f740b784ba02be00290831a0a355c32083570dfe02bc38590e508aa14540c48171101d02be00290831aae338c95d85b50a2a115400586410c3a416c01693dd06ae1bfc18885d10bd20cac3978047009a367c33b863b0d66054c5328ff8808f30841654005800a08ac0238387000a08ac4fd93e1008e41ec05b4047800a02bc64480050456011c19c86952471011e00580050456291c4fd80af27c2282c34881ab0c7a097445282230d2248e434886eb0dda011c1708433119d011ea2883370d22052403684550be60afc1fc8acf18fe10f428c81c5151a408c14d81710b2e3f6472f8f651dba3ce402381ee8293514c17240af800a02bc0a48a0b124a1d944a74149801600141158a4713f6282c05793e10d2e06ac31e8d810dd61bb449281f31faa14740a4918b04ba10fc08f86e70dda31fc0d382230cd228b47458bac834f162c8db92ba829310f426b902305b20a62079c6f30f063162057c0050456291c34885d10fd501b60a49344800b00146cd806d000a1bfc11e80f3015e51045e740af8016001452c845501e6282c05783f9081e19a432986f31cae30ec58a809114a903ce200806d800a01b452c8a0b124a2734079863d044e188415e41199416249430d80f3044e0af2036c0051b3601b45128bce80db069c392825d000a069c57b90e508aa01b410a800b141602bc17983f904a20bfc36a82ad065e0de408c83590b3a112c72b8ea11e1619942f3432f842a0bfc36986f510ea209c08f91d1065d01b600581a721ca001457b86f505e60df41bb811f06a221d4413806d06b2167422585410a462f0a1acc00b0dea1c9c3f78a1a865f19a498e42ad8dea1c9c3f793450b3a286a036c45505e60fe403693450de63f620d3c00b000a16cc2d7858b05e6069c10a82518cd20bfc37986d31d724c720d3c00b000a16cc2d785a90b161bd4179837d023e01b43798236816f05c41ac804b853e2cfc14d4005834e) (ReplayFast.packedGroup 6 0x2164436c6e10b811f9698487e50535217e2e58eac87f71ef42d283fb26a201349d047cb80e61f2a420ca2b0ec90e4e42f83928ff3094c2d4816126a24ea481288410ff209b2434d0a901b5046e12988290276271c0b7925702364222414c5cd02760574544838c8fab1b8499a44f78d22241c63f837687fb05740b9424d8b5e01a42e582530e260d8437e83ef0ff61f5440a83fd06ba093427b86ee87fb0ff40ae87e6902b0c54893480fa77218323f3c25324ae05ec3f2c07313a51f5612991351dde0d7c56347cb814a04fc229805c8f7711442558c648bcf179c55247af81c23aaa04ec68f209a1a0c269809d09751e9e25580308f1f173c7d781bf025a4e3239fc13725f91c7601791ea8e2f4cfc1f546b38d662c8a368c2b70d8e1b4433146f38dea087481546d183e60d943fd46c7856e3f0c11f81f3010602944df82fd165d0ef615b81f327d2177c1e182fb07791b1615b822a8d670aec59746a783f21a1a33bc6970b8e273439786e1056e177c3ea83ea8cc70adc45186ab0455197617994148c8f0d5c15b87c10a9e243401681988c83341417983570f5d18f69088b008c77128448e462d942e0f44508462584964c222dbc5b70cd21c64312800509a22972312c5b71ae50e862d486ed0dd621041d094228c3b113c2a04207840e1dba308c61b166118261508c468bdf2e5459045e78c362bfa2e8c68d111510de21b841c8b6f05942d0431b8636335a0a5c0730295129692e84a48b5b0d0c71645a19496510430d87a115fd090e112824281af1bec06b424d8c3e09322cec02d1029166e0028f5083e718840f940698a5601a213ac6f704e9165e1e486d08b0303346b14395872a47da126c363049915f63f38a288a1f1c1c28743bd810a0ef217ec0f505f915d615b8d87003200742a786eb24321f022a7c4ad01e1150e1f490f48a771bf429d453d8d220adc398890d18fe36ca1dbc3b713b114ee348889a8a734e04831452f826e2e7a28ec6990b6d13fe2e28eac8763092c1d8425593a600c41d882bb04aa2434764417982c216a40bc44e1852605ea26bc5cd255912c62e68c7c886f058421b85a922a205ea252c9f315520f6448744918a52169438a816125c504460b88110887b40f4a114439852e42fc0b944378b522b2a21ac3e9057625141c6442f932a490c75991c7071910a630685770829108621083d907ae27f2210cad707b6283a06fd16501bd107e0ae8790881f1a3446943e7984a024458343e195fe096a1d0cf490c590db6002836c872b001437f920e8717169443b43878622349a1bbc61b28990cce290853c85e7001486c42e380a626a215ec17f25450ab64f883cf151d0a9e34a80cf065a0c3413982e7099a1b12117cb09012230a2076c95f27bd001637f80ed045e355c1ab80050e26094c38e427198a6113c619422f81da001444e80ed00161bfc00283550e26094c92b91cd02ba12c41fe8271062a21b2113c333146a0f3c5ef4189819e147208ec5ad213903b60c48005023a097407682271aae190420f800509a208bc49288ff04424aec25782a704ca0da42f48c410b6a11d4804900309d2129c3f283a0846f0adc3d74227800a1e3c07682bd055a089c117812f01ca02ba076c23701d90ae68f881be846f428c00241a7900e0972076c0ed023a0012076c0ed0313428400240ed81da416c1ab8d050f5e0ae46ab86ff034e062422a85d1000a0974320823705c60fd44ec933285c7416c85a91c705c601341c642378c421cb4304816d0d8211d433f843d0af60a3c44841a78dfe152c12e4189a10603b20a9c7070e0a31c2076c005023a001485082bd055a08bc1138377000a1e3c00582f3054e1bfc1c0825d070e1a34097842101da10e439781530ba20134147838b112205ea0a9c6ff000a0d5400582a70f1e0bcc1bb82ad04ba089c1c08387057a1a340c4842101da10e4117812f04661bbc3808455114a1cbc2e88237072a2b8c34c86a70596054c2898b3b02ba069c0f3439584ba22bc5ec4237800a1e3c00582a705e60e0408f858b01e608da1c3c94912ca267424089b0870b1bd482c437782820af21adc5e120c90d663298c9486670f541e48a2e865f1a14343862109590c466c38051047d0c163898253128100a600b802885ff0e4c0b5829a83e307e4342411d86aa002c675818f02c207c4258824f005a04bc298811d0c8247c2014c02908b64f4a057c233015e00c20f8c1f106aa002c37f8ceb031e12c4125823311050b2e9c085f1133222ca15ec87100090ab62688004854f0594002429181961352110c68f044109ee4768b9884c7168457e85a1059509462e288890fee474a121c61f049908ae1df890d07fd062e2a788690dca4c520c4c48d20ae04ce01780ec823303cc62a865d1371019e08c8067060904667e98dbf09123f62033c49508f63702030c18b0aa500160028061054e019c1ab897f0009019e0338061000a04e42d98c9880cf097400292d900c2019c00285c928b604e416381bd144e05cc08c804880cf001437f81891aae0d5c82d8d0500ce08bc099892e8313018400281390b523262030c00525b2018206bc52f24d501860028189000a0184115802f086e035ca2d833281af018406b907b210211d206bc0050272516c37f8061045610dc21a897f0dce1b1c39681bd0856035c12e846f0b6a)) (q (ReplayFast.packedGroup 6 0x39e42f899301ce14ac3dd404580c2017403180a302ca067400290a123520ce409f8181092203341fd80ab00890676030819c83cf403c5c38c96829308440a440e7826204fc3cf87fb13a621ea030c0a302ca018c030805c813f1c4c37e835d04862ff2030c6f500c20d7411b4061a55e00148d481330d22094c437902110ea1f64620871306ee0b2c3558699026204fc08f86fd114a09b40738ad906a20dcc10a829b171a05ac97881e680bb0aac3be85cb00c6017414882550672428405186fd02ca018422989d3013e194c52a8c95183631dc5fa8c8b03d6164c293818304d5027e34a83bd056e1f0450081dd013e3c4c35342ab80c6017414882552142028c00281652352060214bc2ab02e50a4619c86950e26094c1b0829911761fec03a877d26f10176031820b00b90a26112824b166e107a030c77d0b963eb4376852d0ff61f2c43d80608417172c37e904680bb06740b292af014600148d4871304a60d8408d80630dea1a4430d83770d32082c02e82890a561b943fd8b36851331042a8858b20ca1c1c51f8c6f18e6302a02ec691003a08b4039805d095a0a5c16c86888417094c08d861b0416158422c420b8c36007491b4105827e1bf4228854713a61e4c21440138b960a440094063820a1114031410582ca028c0828062833b4aac12e4105a556097437e800502364abc10582cf020a1df47d68777246d04ce312876f08de1e7a031d2ab01460594002806305120b3c0ce87150c4a1dbc248879f0866082409942cf826204fc37e800502362dd41059237005e08ec082428980c605940518005060a067412ac5290b4a10f41c5419d941a060637a865303023252082cc410bd2001450686f510de4084389825306c2099414d829900e601d418b831316ea48dc91780db033a1204073815d043a1bcc7608f5b23be3bea031c0a302ca018c12e8131027e001408d8b75020a08ec101c02f246d04160028b750dfa04141ae8ad90a560952031c0a302ca0014101863d04ba001450686f510de40841c58c410e26094c03190eb07ba0a2439683770d321cea144c20b0aa5018e129871307161bf41368395003a01cc14e92370656457c031426d8a561b92101c25d02ca028c37e80050e26094c1b0811b020a0d74105829b00e62b6208dc5a504d9041650686f510de41d48108c410bd2145424080e7043a3ddc8078a57192e31e45fb8f871919039e5bb8b4916ce0c2c59e40a38146039c09d85cd0dfa3ed40e140e7a53e028c0738c6304b9039e09d85cd0dfa094c08d82970e5e0b7c0e140a38276080c3be810509ae028c4e987a1253e039c0ac842904b9080e08284d70406014c21a4203820a173409d81bd09ae01245ce87a1253e10e41a08eaf251a345c9da4181991630ec63b850105f104160b2810505120b3c9558005259e421c620820303010b3e95590870c3e0d62101c21502764aac37a874927c621bc429884720ea4bcc81984a104064a341a4820b0b1609743498570840700143bb8b010406134a144c13b020a1df49558165000a4b3c843882909c2274c2f48c4103020a241ac82cf0dd2257c1d8841e859f04ec3be908708ee1dd42c586f52136427c167821d09063db2167cb4916ce102c9004289a10e187a0c0d2ab210e194c30f8c8a820b4aac0b28005259e04ec84386f50302041410a8c410e9221bc429907525e60b3c3768289182631bc64092010b7a0f741f1817f07822fb2144c005059e14b483a816525564b3c9f18881108e421c62085e90276173417d9377037a05fc2de8b6f181e319c89983dd08120a2415086f285f70014167852b255604ec84386e50c7a115a167c13b0c7a504a0c0d087096104169558165000a4b3c09d908703421bd42f4852f18820bec28f874910de30cc5bb8c13137a31bc64087b720ea480410e90150b7a102474c82cf05aa128c082808f03010bee29786ed0dd2147c09d90870b9a1bf400286f5259e31042a283b112be01cc14f8757062e0bec34686830d0a128415090330de62dba2a2c005259e14bc20f895f00e60a6c1298073053e4f8c4239087027609741a2854508af0d242c5865308ad151609d8545167114be09d85cd0eea504c08881c30a5e02b407a829e88af30ec2b3845689032bf45848b0b09022bd2270d087000a059437a84e115fa4b3c5868b090b26177458592d324011b9637686e90dca094c8129135102a4efa414c13b00e6114c52d441f84963c6c777841f0af513862d892790e361ba4376824b1e3620a477783b10f2112c657e92cf16162c34584920110de0f741f1907515ea458c1ae919c8853094c92b42798c1a184c214816104ee4e844848278885310a42f8884302ba13820d1c1a322c510d626b84b1015a0fa46aa40e782761df439f85cd037a039c12588430e4610d44ca48918e26094c67c488b831e0c9e00283268c4b0d7c31242e18d320b8243bc5cb0b5e4cf23c5c299053605ac03a81e907191d861ae8ad8881f1d94861840e8c3f04ec3be871304a6082c91b83610c3e1e2a3abc29b053e093c8d0834c8c0b05843b093a0861b092c88c42578eae17143a5825710b90ae62e387130b5e01a41f792a704ae1c6a106d25513321814370885882c708b43e540c1922e0304127830d26a1030619c8163044a083438a82b904122c740ba802d01810ae605385cf0572) (q (ReplayFast.packedGroup 6 0x1c1c1ad408fa44a11642a8401381ca00140b280b7100e004c04781012542039a047c08f002602dc403800502ca028a047c013016e201c0028165011e040493880e6811f004c05b8807000a059496791a9011e1a5419c86c90faa1b0c2898429226a1aa4887408f82ca001405b880701da004e00987a1016e004c0d38253108634fc28d92cb01b5004e04780b70026061419c80af8d2a0d74364851310ae177a009c0af011e0d7405b8807002600140b280dd02c216a442c90a910ad0376103844b0dea194c63b932d01b906160c280af811e02bc05b87f904a6186c07890c3276d02be18281a4811f023c0c383390d2a02dc05788070026059412286c90d86144c34c81cf0b5208320e7c653183631dc5fa83e30e0e3b1c8984187815e06160d380b6815f0c1405b87f9100e004c0028165015e23e440386651706094463c40af900e4c72047c1f5016e201c0028165080249840b28013016e07d42008245100e001412a855702c218942d481cf1a2a115407980af0dea1d2440d886f10fe194c24c845f18362fd458a932d191630ec25c84bf0f720d4c6238ebd030e0614251808f0546055a12ac65318ee2fd4128c7070b1e0d4c13a4245900e081a121c25319aa2e2c0ae838d03ca11920fac0b7100e09740d2c165002602dc3fc8665100e4c7400286f5034a31e499080dd8b1e080205bc0b701ba42841218165048a07d42a1825c83eb00140fa4245848600140b280e724ba0972121c00502ca49c483d81f581ce1d1400288f907964c3a073c0e715c20f3459e40e787ae0f2c57a40dd82ca02dc009800501ce428406e8625048609143a281f4848b189412190a1040d090e1a180050e8a16b445d8073047503760b2801301ce428405b80dd040e1d1400281f58ca6094206ec343000a1c4c3a2825301ba16b2073c0e7210209743328165002602dc073908104ee0584129884310d2162c0fa931c8407148457541f5800a2e0c0d280ae81cf039c850825c81cf004c0b280050dea41ec95d931d10ea209c898844b015e2d9a022c51508aa16d402240b782ca001485080e7016e091c05140b782ca001400980e7016e42840fa92cf067216d495d82430147194c05140e78ca6039a060c3390181039e122844b02ca080c8508247000a32540738b8084a31bd464a932d08961664100424782c2094c3a5876d00e60e3c3f2424582ca004c12280b6845b0ce4129874b045a0a62122d0a1060a081e3298c5c8407081c225820284870994315871304a622ec1b0807300ea22445ba86a90c92036c8c5815d148a3e0c7de8ed5071a0bc43b391f11e2908461ae85de840f004c10190a1000a059495d86f5015e20045bb878716cd080e00990a102ca30140b28c53188a4aec37a810483eb112c04f41e98a420dac3da40b7a14202dc00981650cca06962258c5e831716640c0c70509d5055641188252042211c2ee82f7226504ce861887909b9045e2c981048213188440240b7a14202da082c7070bba4b7c91640b7800a059405b80ed8cca018a05bc665016d039e2cc80ae816f059464b801318be16640028b83015f1bd4745836f0401028e60d83d11701027e60283d116bd018e60e83d1170501862cc85211491017684e825c808b03cc95d81e71fe9004e00985c50b5e09e4009804510ee004c0228807000a059450191a90b5e1714103805d0d2a0ce403082530c1a174c36186990dea4cc4832406186720c3414e807300c203b202ec0130b5e1714103805d0496018c295895f0f3e01cc1fe8b1680c70594009804500ba094c12582070b5e280c2e28807000a46a437a93df11121fdc0988b110c1a174c99890650d32045a02ec2070b5e001402e806100c6222431e829a80c716bc2e2857b02ba2c5a030c2070b5e17140b5860d0aee0e3202ec0050b5e17149ef85550a5618f45f88458808b004c022805d0b5e1c6c3128807049a097202ec013008a069c2e285af07de094c3fc805d027e027c1368251276d01762e285af04a6062a022c013008a069c2d7871b0c4a0ae2022c013034e011409f813116ea094c3fc87130b5e1bf402e88bb02d640941ca878a80bb1c4c29c81e9016e3bbc128864c808b3a0c403804505720972022d3df0a5616bc2e2855508b201cc0be401382ca028c022806100261d1402e86930686261c09f81311326018c03a8415135a15b2031d25d015e092c4d9405d81ce00142528343130e4aac24881808027018402292ab02ca099420183a30fbe4384009805d04ba0cd445d817102d601a43f3405da556097419a92ab04ca18ac12981330a2a079c031401380c20114051816500ba4aac37a825d0d1e04fc95586fd24e204cc08281a502aa004c620886f13a61844250902120ea44d428f85bb07ba4d5c64040e78686261c002871304a616b424880dd86c20a74039823b16ea080a031c5e918823e447e682f1048d01860228165014601843a285d1088a001425292ab04aa0602030d2ab00c209742e581090efa186c91b4061808a017495581650a2a079c12e8335130e4aac132840307461f8c3ac871304a6124462084f70bd23ad406e80751db2378a02ec045255614540b281e704ba099420183a30fbe4384315825324e2210c2488c410bd23e4497a9157048a3fac7d981f520dd0116031805d00c2039c022419d827e1e7c4e9824b05fd) (ReplayFast.packedGroup 6 0x2ce01e811d0202093401e811d0b5e1c6c112824b06be01a40b180130202201c3e691f905124f7c0ce86e304260acc059865719e9047600981092142047409487cd04ba141c2c9850f0cde059a0bcca5112b63062094c65118e904766088c928213040401e40b398ea29445f98703190d025632c8c9a80bb177428380b2807b059401e8095021210dc02e8713012a00f408482092542103c12d41098026201c3f4405d807a0824552403d8db2025400989f7007a169c8fc85a70026321c312811d18b2148c2d4816121521fe42ab805d1a2a30e4079880125ae20ac2a0868d0212047c09483a102f201cc441405d8ff216a402e411d8b8a217201ec0130db227dc04a811d022e08245be801318ea3164290858f007a06c464d824301e63ae20d8cc590b1e14844378eb9105a03cc64f8f52807b004c63a8b13193a004c60c89d113aa00f20b3c01302cd047604a8779002604748508b7d18ea29440d88c590b1e080a0d8c01321421b645be8a5118ea2c4c8fc8c19012a27dc2e285af10ee30e438380910e4e1e7411981b106de10346438409240108ce20592fb0c19047600986d913ee047408b820918322df44ea89d1162631d464e803d18b108264038094823b004c36c89f7012a047460c91f9162631d45288c9d04120ae461c80910a0611cc25f8831092611f43d48c868413025408e825c82cf0f7487589e282370ea41ce839b168902560b290a10026324c0b3801321420254132823523f22df45898c87042e0e5c1eb85d91832082462c8223211e30e4349823307062fcc0ff811b14a107fe09281fe846717a42da8f788413004c1048c7525021ef481f860484132c4c1eb81f5088a30e20ffc7ab09dd059e0b390a1002632720fac593274d02568508013012a2df208dc52324e6427c819843f0ab10256850801315921be40fa90a1259e004c64380950b26088c63a84910e2a046c104922113c6487204ad0a1259e004c60c874d020a211c63a8095048e48820fac1672142004c3d08c9c82cf19cc0b281672142004c649416782ca059c8508013159107c69818c0083d329448438c5882cf05940b390a10026141c8fc8c191626196435c8c9b0d321c4c12989b682cf4284009816702ca2df20b3c1e9214247e4009905f24e2094c56e81670922004c11185070cde427c2ec8c8683d3428400991f90a0e07c42c981e924e22b749d241e983e2164c28381e907ae4e920f8c66f18e907a60908b0e83b30b147cc40618b3217743c380611e52221441788310a1213ec3c29133104a21243508a8b0bfe049478641218bba02ce2fe8da3232d025690e840b1ab100f62c7852115d61c1c18e92d71d7220043a4872703d21ed4226844110661edc3fe812106de214416a81ff0e821cf43bf875d012a00f425b80b308261ae4864873308fa15920aec5031921045e37b86f916b1026658884da8027039408b8013013213440ec859a8133045c136815d10d621041194013822e1bfc0fa824110e213441188229002609fc435816119d6063c2cd846f245e454c67b4013822e09041198013108221aa009c11710e2047c0fa90a1002605940a081f10caa026460d8c95039e3172120c1171116057608b82330dfe004c136871302ba0904606827504a2341429985ea84eb308c08b426d8026095e8508aa484a31c4c20741f195862a8c55981cf15750576268811781ca42840b281170026511a08bc2510026428408b825b154a095c0ae85a903e1057634a85c90c26305c289815d01b61e24a19425782ca004c850811704b6280c2e482350436095c07984551a12152a12bc0132142045c12d8d1503e109460b280132142094445091a9022e1bd412d8257268e0494136857d10ea209c30e8523158109b6663858b0b521ed454c42578026428412d8117154a095c0f842558a4e40ca128d0a1002618dc4e5825a84674284009825a822f42840098165288e428400981f514da045c128825b0cda4284009816515460f440b0835d196a0f749d486f527c61a3443a8881109a209c1198acd26f63acc5f3862326fd09463368013214207d45368a99022e0954850801302ca2a8c1e886f510dd07c65528713282a07c43b24117802642840fa8a6d022e059437a91ed04a2421c3368ab3152643f443a8853104e0c92128c66d03ea42840098a99002642840fa8a6d0bba1c1c0b291ed0dea094455141f5a54207d2106c68d03f21b0208bd0a102ca08348d4826d06ba045c3368013214229b437a816510ea209c4268aa504670fdc1194117a14208340b291a90cda004c8508a6d1532059437a8117154509b600990a104b6059410691a9154a5054150866d0dea2a8c1d78a92841b07d400983e9041907d6850801304b61d1400990a103ea096a135d3e3110109561ae90a100260594810907522660f741e0817f22c62b02128d3c71525091609287b484670c94559420d954210ba103d08b253508060928ab283eb2a9438994150fe625020f8d0c31e3d069e0d3816d20fd073e694840b1441069e1aa8393072106562c68194834b0f4408b4195820a101457641878dea08020b3c3f102ce0e32073c35d06721a5450085df0f820adc04d83f501ce07c20c2c35d0bbe1f041f980e70a7a0cdc2cf40ed87920f2c5a440e78c42065411987fb014208fa06ec44b169502de225818a8147))))) (q (q (q (ReplayFast.packedGroup 6 0x4a142188d8504ea19640b0871101e22ffa1bcca3717f607ac619408f9d0614a42d2838b02fa05dc027815f011e10ac2f6857f23aa1b9c1bc839182c2194c0eecd5f03ba2df21c7d16b05d506768d4866903390e3619c8178870300c44df942686ef02243d343758032016ca09819886df008c35d436d9c1a1574736436b8e122a0a1b0c53121aa160a1afc58f0f690c36002830c8693173484f858b03860d240458af286b729e42258a80804b05a40158025003235f21acc69524650d56573866915d10d060098bce865b004c5e043278b264e92192c72d24ed068e0d192b68647176496a431b80262a1218bc0130ffd0c4e29d867685a30f4c168430d802629ba126c0132551077600991fe821f043c126411b83ba046a185c0130bf50c068e08812854f0c5415342ff80262d5a0a4c3e302910bee2f3825a85f306dc5004183830612d43a142f780264f22178cb730b2a41ec5bb42cf859e0b9e0098a7e859f004c5cc8397164907f61e487270fde165c35187430bc607f41da4245865a0912165c6f924e90ae60098bd4856709d41b4812e855f004c5c4422f845e28fa155c3ab00262e3a096c12d15d10a8e9ff8e96853b171c823429987ce0244802429180263b32144c213165909fe00987d084f31cbc37083be825b04b45e742778df61bfc0bc412f80262f3c0098b2d002604ba0e5cc7f1145040e590800514f503be38385dd0a42163437b922d0f6a4e944009065223e072c077883309ce0c040818562818b03147ee848b1b8909d6009842284db1bd481940b5816a030212bca730cda2772129c0131755094620e8419060e0d2a127c01906ca1f04054424d86ea425a125c2c901bd091e8858b82848b0abc173424380262f4a120c6f5063508ce2ec918d0a3a4192116c44b2775056e36285df062a056a112c01314b9088e37c87b284370d5c11540c186ae030210bc01323cd084e51181251765082600985ef1779045e37a8116840f199432c8b78840b25bc0178ed08407004c5e641e5883220440f2851a83ff2f543348bcc83e3197c0f8821704362b820f8cac9042e2c4a0f4c207211628520cac6f7032906c62d984d8834f1c7425641a58b562b2a0c7c01307f105e600987c682cf004c0b4416595460f8c549416388861d820b0c0130731041e083847d092e36620a5c7c10dd603c20a4c6d50c120c8a09ec535259104be002866d150d04b610e8219165a0014543412985d63dfc466411b87722c6206cc0d9019a0d3a083cf3b0916365a062c49d09063702060c22b060e175a04acef70959011e37a86f7155d00f6067851680270394009803d06aa1bfc0239305031e21ac193404780260db401e4013807a1bfc023871300260254927811b02820d548518381025e04f45ba8da70c86059434c8c1918ea031464388b10145011e01e90a3007a0d5400980950182011c4388165018b294463a8c87046e278c54f8bf2808f0594009803d000a0304062811b023e04b404a8129020e0e0437f8a5118320c640a48215081a011c61c414989a200f2096c165159104a6009816518ea306462c81cf1925046e438803c82130014530410795f2297c1ce8b12818b308c01e40c1807a1c3c0028871034e134204ac00b007b030404a8013007a046c83d87e8807b025401e90a1020d02be56280af16f1030604a8256816708140a440af872e305204ac03d0166025419c8695018203143d085c90faa16a49848859015e093c40740c5818200f405981010b521fe42ce84ff029503060b280c5012a42840098c930f4202548508013016600f40608c390a0206840f48599045a039c4f1922109c6321a062d0a10026324c5288109183207ac5be91f9235202cc0948c3902c204b411180f3018905868508013187214040bc412980260254850803d016608b46498c1903d62df442f812d0446049464381a51ab1042601e809506724284059801324ba324c5be8167044604a204ac0b3012a169c08487f904b902560b28094818b1f3c4bb40958166031404a816300262df460c83d102c21f346498c390a0a47e401e82bf0a2a06c40f485350b321e0c22a8ed31d1612fc1d38fa48363004c5be8c1907a230e48fc81eb02f2180c09641798f7a174c3004095818a058c00980b302f200f40b087cd10da10a404a4179802603140b180b30c4a35dc8fc87cd1926088c2838178829705849d0814b02ed069684688dc833b285c3168a30818b02cc2ab82650026100c0628163193a324c61c8505033a05841d1851501e611543ef8ed31e7e43dc29b419d807a0cd40598167930e12420b1d08101650316009803d066a02cc8408c9316fa03141c182230252029c3c7841a82532fcc62c8a5103fe321a062c6251aed02ce0b280b32142004c5be810918320f4401e812918ea361409680c50a42058c96b8c3882c70ce466a4129816642840098b7d007a31d48fc90a10026324c3a281a5183104762ee85931b8503b607691ed167902ce01e811d0202201c0b180b3002604a40968521018a059461c8b7d18320f4496b4163823a00f440381010952004c094825d02ca004c8fc816723524804643412d83e23162059c0b3007a0474460812d0d2e171c05381330e7e201c12e871304a62dd432440b3802600f408e8101100e04a405980c502ca2df452891a9048a3162062cc430189) (ReplayFast.packedGroup 6 0x1ec73a86351cb6001c38685a3001216242988723271e38c473885f9014100262ab808100f60e7c0cf8e0900fe3924004867d20ae035c2d58eda801302c405f808100f618ac31f800d1c79001e04d807b010202e404a839f0c6a396c0cf8e09023639d4053855f1cd211d403d80810012001c05d80bd0c5618fc71e8127049104a604080b900f6026c04a839f033e382408d8e7500fe39242e78697253a136c15493b31cb6090473b830f0d5a04a405388790abe39a2094c70b0c56020403d8e090df602c405f85570b46003471e863f1f0a2e1409442418136020403d80b9012a01fc72485cf2766396c0c8c11b048102e608d8095013602e4194875b00f601fc03c86351c8a0c4c456891706da06441c9431380fe01ec3ad819f1c0a39347a48313116a157c0534393a53a12ac3fd80d886db1c8c016810d118212b2194c09b0eb60254194916122e10ca604d811b072502e608d8095013601ec33f80b90e1a1c3c38583f908be4fd480c836d028e067c19440b9812a19fc37d80b90f220db458c8fe10fa50db608d809b00fa01ec90440b98cfe02e465f929d1faa2824066809b00f206447d7803100b24572194c39d06e102e608d8095013601ec7a48f0f095a00b4194819f271a0c4c1b880a7073a39b4733836d074202e44aa43a186ce21148c2439d814e01ec3998e6f0abe383a1b8c07b1cc23964703855f131617644c443298236025404d807d00f638947138733031e386208dc09b00fa01ec82985ed019a077c0f1839f197e06ec0df8f491c3a17a44018171098635942428e20812b11c41b882b701361d6c0c9832902361bec04a8a010e1e4c921c9c07b00fe393c72687331c890ca603c823f14020adc9f485db0eb619ec0c9854f06521c721b8c09b00f6020403f82b71c9109063998e7483fb0dc439740c392c20f8c4a140b987c60aba053c95107c624ea04dc241014e026c2789459037202e406183931209030e061807d010201ec0fe899f04a60e0e231844f1af107f637a808100f607f44a9897b089e12f440d874907a21f0c47441fd80fa020403d87ad1076206c25e844f0f820d7448540c380fa26d44ac89a512fa24842ec887101860f4447540b9813613c405380a106ce208c05c8953127a25ec1e486f710dd02e603e80810f5a20fc3f780b9126a2534292852311be22dc48040b980fa02043d6883f0fde01fc3a18937259a24e2050c07d010201fc4aa899f055e094c8e787428137090405382bf016202e405d80bd00fa020403f839d013602844aa899f055e1d0c0fe87ed0d961afa050c07d010201ec03f8367102e13e41c1894a8137090404d80a107421f041ae891a874301e403e807f0f821a440a582b706ca3a045718f010786266477585f91e050e764dd838712560e4e1ae87c0870724dc1c1896a870f01f4040807f12c2250c4d5838390ca1d0a1b3c07d00fe21fc1b389530e8624f21b3d07500fa02043d64313833e3d2437d870d1f0a0252120c1b70ef505069fd8140828f390473f86331cd9050698c8141028e16cc16384cf0bc9051e2d98241028e11541b380490b920c4c87285730c2619ac9be436782820b1a189c5c924be184a0a0c139048104fe0a08d9b027d09061b89318827f04fc44f8141062623541b388f7000a247c45c897507061a344f0824113a90e0e18988d502820d9c47b813f113e0f6c03e80810fd617144d7898308c61bdc818436786d20dc418988d506ce04fc44f814100fa020403d872f0b8a26bc4c18463106a1b5a1b3c07b00fe1bfc37e88f7130627541b387c910310c4e09f81410a76260c1b387ed0706251c1898975113e01f4040807b135e118c41f879d0dae23dc32383870c2a08544ea844f12590e0e09f889f00fa01ec03f83a5079e14941d988f707ba24c42688871114a105c8a482d71c290d9e03e8081107a118c4d7413f80f201f403f841906ce002c47b813f06ff1a4415b871686cf235420c807900f601fc4ea83671172001447b88190f8a21fc2928d1f128d0d9e33689d482830e4c1b38141128e0dfc4cd838312610dfe1c98367073a020403e89af06fe260c23188391062209c2c68f4d22d211e43d44141810201f41c98367135e0dfc4c18463107e1fbc2928140873b0e4c1b385d9135d0dfe1c9836706fe23dc37c89af00fa02043d69075073a227c1ec886e873b0e4c1b3837f11ee26bc03e80810f5a20fc3f78525128e20f444285d9210e318c4cd89e122860b2c8cb869911aa228c22f436780160d9c47487250b6225ec84089890f0e1fb4292893d254224521b3c7250b620dc4840858b0df601f4040807b072a20fc3ce8399073a25e483b86d706ce40d444a439d80fa451497f4399872a20e441388e711c6149c74688ea872b01f40408463202e25e21c9c9c10717267c1c5908113150e2e392807d0102170c41c88270b62094c89889b486cf42042238968854701ec31786311cde19fc45a415b802624c20a0c00b11ed04fe34f89468247004c44740f186ae056a068c1ad111902ce043808901a621f2047d087011e05040ce91f904fe0e2c17b81dd100220742808449097212840478141071607748438131027e169432980d101660582068c0f10dd608da059c711210e004c29486fd0546153439680b306ce3144068812325c50e2e0478141002604fc37e8cc90b22)) (q (ReplayFast.packedGroup 6 0x8c474a40a1877623ba04dc44901b902062c98155226101f6040826500fa19d4097407d873601f204ac9712159020683d80130cda19845e5407f978e19945e2407d802619b45e740618002018203dc2c305923d7203cc20114e101560098bc2807b07742258216801b0d0c0b0400987da064c1c481bd037e24a45f583c2800f1bdc39340018026000433489208003002409f8901027e00240ad803d0002003400288ab20f6117c32a89588003056c04a813f000e002446283db00fa01ec4038955007a06bc08f81a5000216c40bb817d0bd2301c8e3912f1c4900f63ca9075027e00240ad880712aa01f404087ad12a500260038009002622f2004c09502b601f403d807f007a0014004805505a21f243cd81ad05e21b5c12992ab12350156004803d000a056c000805521b60bc447980d10e4a1e5c840858b10c6239a02ac15b00120e2c0098095035a1e643db807f00f62064490403d807a004c453403d802600f410c8920807b025418c83d500f601fc16687c90f3606b4009815b1b36246a006c001027e01f403d889311be1b5c4a64007807a056c03e8081012a001c4cf800d04a601543ca90750b8601e202ac03d000e02540068253133e04fc4aa815b00fa015415783e325fe01e62d1898a80ab00f40038095001a094c0ad813f12aa01f403d83d5133e16c40d7811f000201e4040809b0b8616fc4b9898b0ba648942a8870d0afe0d842c18f490856471c02a839e8137056c01e8007012a04fc4aa807d00f60f540d7811f21220bc437c9030801b267c09f895507aa056c03e808100f614d423180a1107e1e7436b81af16360bc2003c095000e269409f895307aa1a440ad86fb08d6475c2e2896b001a25ea003c15b012a1bec03e808100f601fc053800701360f54058846b0b8a25f42318523107e060c3ce893f0dae06bc58d88ea81630f54040807b0dea437204dc13f00fa020403d89590706026a003c15b0df604fc03e808100f6170c41d881b08d6171400389591a7a2532003c07d0102149c03f818325fe450c1ee869927d2001a053c69102b604fc05391d71295029e03e807b00fe0f54058883f0f3a1fbc0d78743023e1a440ad807d00f6475c05389370dae424447040b180fa020423180a78d22056c37d846b23ae17144b3409b82b604fc4a685a312a102560098001111d00f60008123000204fc01e83cf07aa0f6449a88df06ae08dc04a405580aa0e0201ec03d00fa020404d81ad0f2a41d43d680131229026e09f807d0102237c4a986f920621eb201ec13f00fa020403d803d12a61eb441f879d035e047c04ac871120100f609f8001035a1e543208366801b020403d92408013366c0ad4007900e23ea000c15b027e050400989150012376c0098001000e020448d8ad111b624442ec86f904a9002600086fb001217340fe40098b16000400380810b5611c4004800d12f62624199896a801b0e541cc883d0df2263c400400980fa02044cf825315aa25b2000d093002623ec000890107f202041f18d3b00fa01fc3a187ef07921c9a000c013120200042e9801300fa01fc47d8a9d0e021c82000c001002623ea000c00d00fe01f40008707153a004c480400180fe0034004800100f639340d9803d12a20694480403d801a01fc00483e3031e3e82006c00d210200f404a807d00fe1774382893b0e6e254201ec62b27ea0024000803d031e1ccc03f8f2d1a42026c7cf85f9016100f603d807f116a18cc71d873322aa3912004c001017a001c33f8679001200f436080a7000247cc03d8e611cf6141c061403d8012001c33f87f300f6026c83d845f091a051a004c0070002002405d80b9007a0bbc37d8fe1017e1c2c0c48dd6817f3f8434091f30df6067c58c86ef0e1a1ccc9fa8370807b001c05f929d007a47a205fd29d271d02e633c867f0d8202ec0048681000e000437d80a7017e4e44195820f1fc21bbc386870b01721a6c22f40bf800e029c8f9807b017e035c2fc80f70d6a38a207bc0a70b5602e206bc07b017e17d472a8e5f0d6a030a05fc07b0e66397205dc67901760002004c67900021bec9c18001001201ec04a867f1c6619fc03d85f70b5639f2004c07b000e025400480bd20f6117c9fa82a2817b19e405dc6fb270502e62ee8996801319fc3f98e4301363cac2fc8f928003002433f8009000e01f403d86790d0200047128cfb1e4a02c404d8f210d82192c78486b5070d000600480070fe601f403d80b900024e4400d907b08be02ec709862f1c4d02ee2628e648003068403e807b0136384c70b8e11037600046618e230bee02c2000c001017601f403d81711aca104413791228163001c05840b9801219e400380b9136a1bd405840b981721b041c340b9817a02e42ec8952817b176446440b980f601fc16883670f89029e03e807b00fe02f2004c07d00fe1d6c78180a70172002478040bd92aa0abc46589bb0e861dcc168400980fe01f46788007001202c205cce81098a1a34197400980fa01fc00440b180fa01fc4aa81f7055e1d443a140a780fa01fc78186990eb601f403f8eeb012a17e4780809b898a03dc28b409580fa01fc4aa82af0e6e1c14006d07b08bd00262fc8eea800f026c05c839f00f6020403f8e49012a001c8f98e5a800f020405c807b0136001c0c88e76800f04a404a809b01720e7c0cf811b0102) (q (ReplayFast.packedGroup 6 0x1b7c02180591976160c30692ba80b300fc02c803b001a1bec37e85b50a1a1154658805b883a003a02cc0431f56329c0068cad0df61bf437f8411083a05cc07781dd089601646584043997a00fc39586fb0dfe010c65d8011194e18342fb82f6808700340b6841d0085012e33489c280871bfc37d81dd0dfa085c006944319461cac334844b138632c482881c2807f00ec00686ba807b18fc4ed896e80771bec37f8011034900ce02d800d0dfa1ca437f82350e3a0c7c22e84cb071d008e37d86fd0dfe00f2008c00d0839003e37d86fd0dfe077410b844f04fd003639587290dfe036c072803b00460c240ab800d0022415443c800f1962046443086bd280604cc14d82db1041003e0ab80110066003c19a80230d7a063a019d0450022036c43c847521861184006803b0e561bec37e872909aa00cc3788d0d0c4e03cc0218d7a8067036c011801101f2411443c800d01ca1cac37d86fd0932123c6a48d131a1216d40b8816f0c1e337c6738999025634e2008c00d0222055a006c157004600ec00680e501b61bf437f887305260a3c65981611952120c22a91c1197212bc2658011006632840e285f3194e00fc0f78f8b03420634651404381b61b6c06840238df601ac552806b0dfa008c75882930086058400988870095008e03580db08ea01ac00686fb04ba025c01182430cd22c3a035c0db0dba1ca4a25926880871ca436e80db289500ee035872b01b61ca40378133218600ec16c86dd0d1100ee03580db0e52430c395806f0266269c26a90550116010c37f8821007501be37e845500de030ca03849d0232351a061c0db00d60266861876508e9010e03580db0dba1b6c04c80fd20aa11d401780430a321af43228013228d010e03580db0df6430c37e8879093e06242da804304b502a67a58b0280d701f402786fd08aa12bc006849d0916353c26580df1999013e0378160801b036c36e86db0dfa1bfc15f800d104208d48229173051e4a9c23b8160801b0afc06d806b01860034027815520aa21e400e803b194232a465880db0df61bf43138493197616d4303937d197a35ec61a403b81b6055482a801d08ea21e4132803b092e1bf406d86fb093e06242da860701fa332c6808d4b01524df40e681a10322100c8914189892e352201dc03b007234220aac04f02aa470c0b0c1611f1e32ca0b0c47d091632c20aacccd09163282027c6dd0db61bec149800f0c92097437d86ff06861af404b8160801f0a4c07e80e501b61b7436d872920aa430c23a802f0c8a0c2435e800f08321e341f59390801b030c03582bf01b61cac394804f02aa06a414980490312346c36e86db0df61bfc6a786490c62003412e41a982aa01ac02782bf035232e42458d4e82ab01ac061804f057e05544c881a981ea036c39587292186269c26a8fbb0159055606d872b0e5201240aa8189a186269c26a41558526044636e86db0df61bfc324825d06860e42027c0db0e561bf43948ccf091e332c22a813309b63334216848508b6013c65040c381320afc37d81110186096a088c6fb154a03f4181834b0d7a036c36e926921862f8a035c2bf0df6022c0c4830300d6044407e81b306961af49348aa4822301ac04cc6fb04b62bc4552406b8312022c15f80db0e561bf439481a900d602640998455022204640aa8cb08233125c2478cb882231bf439580db0e52022c15f8189035201ac04c813308aa430c37d81ad057e1cac37d86fd0dfe351c6a284990966352408881710b6e28dc14c8cde81331cac37e87291a9e123c24e8d43013232ca035c0db0dba1b6c37d86fd036606bc6a18497092632cc6a882930b6a192412e806b023106ce18180e501b61cac39481332186218423a8765280506a6245808b0e561bf4394847d090606a46a38cb9013311548e08887009e02620d4c48708fa1184045872b0dba1b6c37f81af196234246a4829302e219246898cdf0386340431881a9142506be07e80e50dba1bf43948455110e13049c88683001e065e1f584188313022c06d872b0dba1bf4394818908aa04cc0cb848b110e06bc0278300835f32ac1628ca88313022c06d872b0e5206240d7813308fa065a0d7c6fb0dfa06b62db80f2832f342c1628d24831334241628d22830707c468740db81b6055c1a181830cd235ea0c1c0db02ae0d0c0c481832871062637d83408307036c0ab83350df60d0c0c181890dfe112c0cb93170cca16643fa932107ae061a0abc6fb0026055c36e83e08307004c06d86e127361e0479340db84ee063c0118331068a039406d86fb0dfa1bfc0ee821703061dc496782ff089649cc18541ab8df62ba20d2c1dd033f199413a4191865635ac36e86db01fa00449b7834c831f1bfc37d82750df61bfc33281dc83131cac2d48c8e82af1bec0ab825c83071bec37f866903b9055e37d815706862a920adc67503e1055e37d86ff0721055624e8d4680b301648c5414785624e4c8b8414186c615e209fc5c7005104a60f2841c81bb075c06e41278b26143a091c013177103be0778c0082371d3443140ef835603bc002807d152d03be83d821680030004077405f8002017a07bc0011dfd0376000815681af00043b440d18c36207a061d415154902fe2018369041102f65e48593177902ee03e8013150d02e6a16824281633b340b940a7814e137c1148b2a814f) (ReplayFast.packedGroup 6 0xea071c36909b24a6407182c702fa022c02440e38022136409d8217023e1bd443a88270459037e2938785228622040bf88370c76052a06ec5d9243a21bc36792da81b71be48f140d181a241ec60480d78ca6048a068c30d0411000e00181628187000c23540bb80064d0205cc00319c902de0019306813b000c8bc40998006255a04bc0030875022e00189188103000c5a640758006152a039c0030ea901be0018f7080d7000c81a406180063e7202fc0031f690166001872e80ab000c99a404fa736066a01fc6690b421c646af8005044900f623381e30b5e05da01dc7a10b92263409485190c1d008e00185c08023004401e8013172d00460118011007641ec6428659190500ee008807d0f422afa008c03b00fa004401f80550f422af4280804e80ab1c7c011404f804601f4556908117d22ad2008c0230362004201fc023002206c4001803b0046004448c8c2b183e30b4225803f184e062c83d8c2e809b0adc34883bf04560c54197404b8d2e1b4439881470d59010e40680d6807f4204011403d8046366c009803b1752008c1968bbf210202045da403b95b6008e02a8013004500de34c869b017100ce001823c8023004c008402b80060a72014c44f15a61872008c011004719a45e0401197861c942d9802915b642045df801116c22d5483d8b69016e2daa008cbbf0022008c8408c61134641ec0308c8280472b6c624401195b6004483d8653189500460088bbf08964204015889714760184011402b8e4a162c0928e8a8053004c002807d14f90046014807d0022001454d83d513dd00a6005801180220f645b4801107b200a43328b6c805300441ec83d516821e843368a6a804741ec520401180262872007c02b05760d8c90c8140801b113c1c240038006003439486c30df61bfc20e81a48007003437d86ff083a077433480030dfe1bec006800f083a05e403a80730dfa085c01180130e561b6c36f8029002205c40b5860d133200cc8c585850412163c24d4011801e0044006841d00461cac16380370c1e0a040194037806e003c008872b037a0b1c37e800d083a008c36e860703be00cc22a8285013900de00780110e5606f437d86ff0dfa003420e82170052000c0bc80750e5218340bb899903be044c25d827902a1004637e86ff0df6004c14486fd0dfe1bec006841d006e47040c6801319ba004466c4037801a1074011803280531bf4394813f1d8a216c14a400f801a1b7437d86ff083a07743328275124e1bf437d800f0b6a000c0b780291f561bfc006841d03ba19a40bc80750026266401b8d2b19fa102c5d040378df6004c5d08409082233fa019c013001a1bec01940298dfe1bec006841d03ba19a40118013005200ce6968d01002310445d0400f801a1bec37e86ff001e107417f400f8df61bfc007866900220772007c00f0022008c0198d492386269c6ad84831aa100ce37d86fd0dfe008c0ee8d490cca115413a84cb06dd003e0068003006601cc36e86db0df61bf439486ff19a2003c175804d0022008c0ee8d490ca6462c3248242801f003469a8013001e343c16481aa801f1bf437f882108b6003c6a4403380fa000c00686fb0dfa1ca437f88c7269a19d41759375030500a600186fd0c15000e014849f005200ec37d86fd0dfe00fc001850d00220bfa001c033194a00a4001803b0dfa1154658847b19661a7466d876480670534014858b02f500a60198cbb006e05840198cbb00061bf48e08029194a078c2b58166805300cc37e87290e5611540148cbb006e32cc032800d195a000c01d86af0d921b0c26084cb0a2232dc650899909d2038c65781d501ed00ce00686fd0066125c01b8d351a9211544d3842b095e33448b9828b0496343a01bc0030076003401b86070d7500de37d86fd0ad216d2019c6fd006611540274033809e12bc00686fd0dfe122c697803f0996333401980df057e0b242138d0a80670034697826504fa00cc685400380221bf40218003001e00f422a800d1a5a352c39586fb0dfa1bfc68081cd082200dc66f816d0c1a0bfc6a440378dfe1bec0ee807d0dfa00dc89181a1009500f601d803f0006003c006872b0df61bf437f850d05fe00f469b8d2d1a6a05b48e084c1099616d469981c302be0c2c0cc85b919e500f637e86fb0dfe00fc01d850d05fe010c001800f00fa00f4085816d1a92357468384cb031a07342088cd10342435a01ec03f0086000c01d800f0a1a1bf437d8013286a05f42da856f02be05d401e80371b12132c66f403d85da1abc143848b1a05003e008802280070034001841d0045000e021800f1f5601642ab800d00d634b4074807d0026339c0eb902d1a2600f46a682f509e60374001805e80d7003c7d5800d0df61bf42159173053e016e33a80ba80b3003437e8d3700fa016425784971a96269c215917319a6092c6884059801a1bf422a805b1a95003e021803f0076003c02c8d5d0132354c37d86fd0b6a11fc28684551a95016600780430912354c43c84951a95003e0218059001e01ac2448ce880d721e424a8ce6801f016401f803b001e33b202cc043007e00ec006872903ae01642ad855f0026003c69a8d51205a347410286c2801f1bec37e85b5001a1bec37e86ff0a1a107422a800f03ba34b468084110cd22a5202cc00d083a1bec37f820880871cac36d86fb0dfa)))) (q (q (ReplayFast.packedGroup 6 0xbe2ec82f6805b07740c686f5030a200442582f705fe42ca001c14b0116002403181dd02ee186c96c818501d21a3404c939b00061acc1ee802d0172027404083f70282147c008817f00de03cc75c8599031500b604c939b00c6000c35983dd00124b640ee86f5027a0042001c0992736018c0a580e900124b640c281770116077437a802f005a02dc022801112be060c0018801107a0824404817f1341011604c8177016e052c074868d0116011204cc01100121bb496c8063029603a43968185011603fc0ee86f510ea2004413883d02ea02643699087030a1bd40c1931b02fe42220bac27f05ee085c7708523057a1872006c6cd030a077410b812d001903a6031800925b206140bb861b011603fc0ee86f50022200441e827f02f2087c06d807901be113c10e80e90465037e0a5800903ba03fc0ba80df05e102661a8835d25060552004c05b0132016c408872d083a002428d414b80264b6401d8154827b0614900820881ff018c07140f180c6038c06fc01301bd039e30a86cd0465037e045821d07a605ac2278187007604f206dc01302a102fe2ec918d06461d1c05dc4a105c1026604c898d032d02663b580b281130bfc1464085817e50ea031c0bb00c501e6002812680c700440ee86f500f2021415b814b0f820f0c04486eb06ae0f74011873106fe018c09d86990645021604581dd0d5e01e437a8691056e052c3e080b3078600dc375835706ba0f74398837f024e12b418a88d1255210cc7e480df06463e141e880d080f3021404c807900fa04fc19a837f082901e603c80990276077406d8127000a199c09f40db813205d4954839701ce04fa04cc099024e004c2ec819302fe1a4415b80f10ce24fa425086990f5a33bc41e80db110a1cd438281ab067a4cfc0b740f18026064c07880c3264a0be2078c08506fd0266009808506ae03c41bf85de80f305fc3a2807902ea176401181fb0ce24fa40d584a10d321c148ec87ac80f31d14011806127d208440938699255233bc06d40558896077201ecd9b00f2001401e80550f4203f40d64079807a01540058d9b00fa01e40ab40558b92026489d8013023e0b1c2e480990c1e025c02a84cf009203fa04cc129023e026416385c900b100f6233811f1d0600f42f84059883a016407a82df04a106260918653176d05de0d5865303b9051e348814680af015c1ba416f920e072a073c44301cd059e03e817681471bdc051414f8e0a06aa093c01302a903f633281dc813f16bc38d407b813e01ec72382c11ca101ee03d81d881f70c5c8b640618046176a023c07d01f9006e030801301f613d400d908100fa1c8439286e702e216c42d98d31008e0dec35b82cf064e29ea06eca79000229fa063c92703f102be2c693a48037006c35e841c803701f40578725002603ec03b801b20f6097c06385b10b66231c2d5816f02e242c406e84af150601f453d8469166a0d6c79d8ea7029e398a06ed38f026902be07d8077002e065a030c7452102004c392907b018e1a545c880fb1a62037446382eb0d7a13d40308171212216c4008889900fa0b3c9a580af1e82048a057c5d51e8201f40578be91561037600980fb09ea01dc8408017003a1c942d980a700fa0b3c539812714f502a61a9812a813f3d7471b82c31ec1023e0b3821d015100ae3a2808e8047004c01182210e8a4cbc0158c63009b48fc2ba402b80461d1415b82210d2a0914500823f043608ac19c86eb034e13f200ac00f011202942638031002a04341274023856e1d1434a804d00460e341724023809a008c15b802b07ba50540d581dd0c2e08543a28705013e03740b080ef089e18a4427902103121ce204fc617033e0bc4314884f2042027a06ed4150356185c10a83d101b60e14810819b013f219c008406fa212094c04f80dc809b008c3a2835700260132011c1df004600ac03741df800a016a05ac07d027d01be0088745041606748fc8875104e0bdc0ee92eb042d00ae05a81df0d2a015403782a7005644dc1db86c883bf02d401582b70b0102d63a2833902f2077c1fa8339067e1d1405a905a83bf1a5402a806f054e1d1400983fe807f01f4a17403b807e00ea071c03f01c5077601f8340806f00fc01b41d7807e2f0a0eac03f051101e601f8078817b00fc05e41c5807e0ae20dfc03f06f104b601f812c837b00fc15541b3807e08ba0d8c03f056504be01f812e835f00fc10941ad807e091a0d5c03f0485059601f816481db00fc07641a9807e47b2022c03f0089018e01f8062813f00fc04f41a5807e07a20cfc03f286d066e01f8270832300fc113418f807e098a0c6c03f03cd03ce01f80f2831700fc98b4189807e4d0a0c2c03f259d060e01f929282fb00fc8d84177807e0e8a0bac03f182505ae01f8ba482cf00fc5a94163807e30a20b0c03f17f5057e01f8c3282af00fc4fa4155807e2cb20a8c03f176504fe01f8ac2827700fc64b4133807e2f22095c03f171d046601f8be4822700fc5494111807e2aaa085c03f157503f601f8aa281ef2c14225821d2475039e0738184807f004c01f40158b964f4c00a4097820206c404b825a807700ec07b87450202096a07bc36900760d0404b819e81d31b341c240e380262ba201dc3690682038c2c585af013200ec94c80e880770d0403e803b0cca0c6a074c217089649cc008403b8116) (ReplayFast.packedGroup 6 0xbdc05e8104806f164c9164027808600b200bc043001a005c0078015806e005200bc043005a001c017800d005616bc03480e3008e009c043801701060324069890304760d3482a807a808f07740038043001a063c015809f0412188c01b80150576134c25080110a4e178413640438086001c0e081268087000c01d800d03520da4003802b0026082417b806d0085011643a88310f51010e02281dc805f004c017800700860034001801300da00ac0ee8369035200ec10482f7008b09ac8994043805a049c00880070056003401682090bc2149c01b8015001e038c0ce80131686077407d833d043a019437a80d5223e1d2413681d108120f943db842509d2103416a84a7011a010a01bc00700560034016820900260e940368011153e03ea016c007001a01f40029083022605940168010806702443b2941509420a843b1924480630034023402d800e00ac0858a9f02ad00a6006800700560822011c00700560c9c0d984be801b003401f400783ba1994003400d8f42016a003c05b038a1e8402281b10096001c097817d0df20da4018800d0052003c39387dd004606f2014c00d0062001c097817d0df20da400980fb01c606bc43a831d081a1f64815816b037a0a8434781d7005200dc0518084801b0034009812c801b04bc1b4800701f604bc37c800702fa003c400882b0e4e1fbc3488031024a004c036812b244e0a8401b803303b9002608580050411001e0098003005e0da410b8045005e0da413a802f06d200b4054812b00da002419e86f906aa0c7443a874d10de1d243a987d9110241d443f87b70d46071c00384af03ae1a3c09680bf149e06f2003c12b005e0da4016806d001205ac00686f9000e23c43a787ef10361a6434d922703560a8430d868b03ba128422786b080130024061402f805e0552022c1df024e012c1e881df22120134437887f21fa214c111888100ae0114071805503b9013602b804d0096077c00a8029042e09340ca820880af003c00a81df00960f44022910910de21fc3a6888106a61a541e88c47054205e466081dd042a05241c2404d83be085c0ef804d024d015610e86290d1a0522026c04b07a201140ef910900762004415802327760042025c0130679011e009806c808b0154018c1df042d008e09280fa803b42347a64015802604aa007c00f00464ad40318061056e19c42ef83c30dda1b9c1b28015003a00c406681db008a07cc0398172808b1a5413984ad06721c72018d3e9256a01140fc401d856e101c363823f067e007200ac00f03f606ac01187050bbe4fa434c806300c2067409380150d8e0c4200ac11f06a2085408783730056361400887d7030627fa007c0130096011c9978063056e1a4405981dd002a3f0c1398053001e07cc4df80310f82198c08681ab1a0a049c3278268802b012c0238063002a0adc06082fd22924c941b286c703c20b4c14b404b808e018c00a82b7047e28049928307121a0784821810f02e5011e03182b70ce24fa41df83c30cf60d940258a010b0e015c11f8a012156051c34880b3008d012e15b83bf06c60d943388045003a02941bb401d815600742564045856e0efc1b280570785005615b8691008a1bac1b28689009a0f0c025801500af03340cc404b856e1bac3d8836306ae1bb434880b3047e28040a390ab0b0e015c023c34f0096011a02bc0cd066e015c11c40478dd60adc34880470d11013615b80450dd61ec4348868901664cbc901816f002a08fc50090ab01b2012c023cf490c31005634880150099011615b86910d8a177c48680cf264a0c541398a010d0e0056255801480671bd43a786cf23a100be00282fa8053000c01f804500660774009802f06d20694015816b03aa0544096844f00521b541c24029889e0dcc42a87db105600a2022c02b005e0da40d2801303aa054437c81dd025a200443a882b0fb203dc8e2403f81fa0712017c127005e042409383570c3602741798357243500be093865d024e0014552402b8b4a168c0ee8665002607fc01785a30026077433281ff0a52172c3fb80690056168c0bb80e507ee26fc200402f8b4605dc352876503a612b2015c5a301ca00bc12d802b0e8a01a40538178805f0394294803f1c5e0f1c034871b02621fec017403f8b4607743328013005607fa017c69710160ad44c982e9098e1a22016c0ed00c60612004c02d0b9a1724008802f001200fc884821701120bda01fc02d0b9e09fa016c0110b9a0024017802d008a00141f1803e808b428c19e402d805e002400880030b9a046437b802d008900fe02286f7007d011688f814f10de408488f86cf008d00be2e480110bb200bc00280b4805f172401780108013000c076800900060112004c3c90006002407640478e5a40cc05d873a808b001431c402da14601b2004c005008d000e07f806303ba052c004808b0006004496c8185005a01bc17b81450dea21d442692f30bb21734022406f828a07740c286f5043a023c17885d90a020d22016c06300124b640c2802d002203fc0ee80db01be02040378385043a01e40ad406f8dea01ba040c0db25b2022c00481dd033e113c078816080df200441e80e6805b000c01681431a0900b60318009030a00b40a5872d0006077437a8011030608242938045a63605fc141402d80224b64004814b0116018c34690870059)) (q (ReplayFast.packedGroup 6 0x420401280210012003c94785070df202ba00fc003002a005c08090810046009400f80208047006c01340198036002c01280190046316c3298c56804f002c0098bb08047000c84080250042005400c80170202007e0018507001600140048421001e1be4392858b274900660018015002e040400d9081004a0024392858b0e421c0400c801f14a613ac51e401f804a007c010c6590245007e00180250012003c392858b1e9a196441582cb1409006600180150e421c0400b8101003642040098025001e1be4392858b27da209441388470032141c23685fd0bba2b9200ccbd109d62eea00ac003001e0024006895d07b2002c129801521021c942c5801880371e8400b401986be3a2c2258c68802f000c03e8d9b05ce000c00b807d004a002400787250b16002c0098a791506279c1b585dd08d241cc89f4017800601f4840801314f5005601e8009001e002c129812512b90046382870702450026008808b001a1454001801b083a022c171800d208a0044009807d2102005c18d80092572000c392800502da08d40018013215601f40d082bf05ba0b5c90681b5002a024c7108e3f1c16142c72540178006107400d904501160b8c00c9081000a01f400981a100161c94201907b066a04a45ee816d08ea46f40838017003e008c6e5401f891639ac01a802e8037000c00d8011003e107419a84192102008416c8059036e06e40b981e1022a0f1414881590269008600187250832007c00d802702da00440458097083a0cd40d0807d0016115428a84030041009e0e181bb02e60284192401b8006107400f833b066a10643928171118e01dc00d81c304b20eec192401f8006022c20c841d060e1c94013804901f205c40dd801f1b55009e00980030022106420e808b004e366c8408029280e0c1c1a5800b08aa068420190b906423b3403e802186360a940048020805300a4008808b001a145420c841d004e002c22a800302524204006907b04ca0684392840300262f740b6802b091e125c016402fa24607240e68ee6805b378c6b78d9d039a03840f687a30fc2059a015c00f080600840158d691b42373c6cb8041039a17e41d687af043a0572015c02b007200d471a402b81d6121403887590f4a00ac23a8f3a805707243f88ed68043372c79f8ed300423da2014c08b0832107401380198006006420c9081026e05cc46c92a11d99009e07a80ad003201440098003210202c2008c011000642043d0801d802601f453d401b918e4d4a008c0031b36428420c841d0e8a1c84371834700361e8483d8261000a08d400882670016196c06e401b87da01d40638db48023000c20e8347083242843d087450e421b9c0278725118e05c400d801f0419003e001800f000a00ac83d87a10022048c32c8b648023000c002801100561e8483d801d16a219645a7401d800600146cd82f1004e41ec00587250b1600745ae818116fd00760018d9b000a0bc42808003000a366c178802720f6002c392858b0bba04842fe801d16b5009e00880050016026c3af401180060014008907b040d00460018011000a4a740138b7a8023000c83d802d000a002c5ac8003005a003c0028b6314222de40a984690052000c29087250b161774472882f1062209441b88490a7e068c008402d804e1e84015c005002601f453140299b360bc2013c003000a194c332907b16fd008e23e8dd2802f127424784831b9100566dc8db11b06142c6ca400b95b6000a004c507154d001600980032102009c0018025012a0024513814d00fa005c00680150052002c23a806702da0df401182ef271e1a4c778800500a6133402f80ca8047005400b802508ea0312002c017001a00141ef802313da50844f54029800602540048029238205a2014c003004a4ca400a8095002e00a422a8693018a000c04a845509921faa014c0252652005400b800d05de0312012d07b0005002e0128009805200242c5801502f50026001800d000a01f404a800b002e002400a8173023e04e40158ab704a60ab43da402b800a00ac69489f901a100ae07781eb13d500a6006800500fa005c0148003000a01f404a800d14f629fc2c68a78805329fc6ef8a7a804f002c00483f88047004c005800907f2001413d83df00fa27c200bc0090016004c0028256802b1524001400fa102000a004c0032102003400180951a0a047c004400d9b36000a004c07d0016004c002836914ea040c53f81cf14f1001e39280038052005400b800d000e00ac001802f0012058c0df870702390026004802e80070774336800d002a00b40ee866d002e000c0888005004d0026004800383be000c0ee800d0dea001c01580ed03ea0822004c1dd0cda1bd40068007005600bc011800f032207d4004402f83ba19b40068015005b04fc00282f6805300b4014800d0062000c0c78015002e077437a80070056058c0af81bf006d00b60148031000605dc0ee866d0cca0054011813b027e0c140994029801a003c018402383ba1124006818f002e1bd42808022804f005c006827e802b0054001802d024e00340078003031e005c01f81dd004e087413f80fb089200cc0bb4027801a003c071401583be049c01d8014802f00bc0ee86f5001a001c0158043002e0044013819d0052034480980448053009c014800d0086009c0ce80070056005c0ee86f50026) (q (ReplayFast.packedGroup 4 0x1774002805d08d250642258bcc800b2f2c003858b08961efc2838bd08003003c012800700060044006800b0012162c000802f000a006400a844b00561a4c4318825227e01ac01340158bba1efc961941909ea0f5c234835900350016003858b000a0bc4011801f0bba11a427640018012003c01280070006004400680050002112c00a82f101ae001c2c580050bba1efc961941909ea0f4c234835915bd00561e88007001e00042258003004a162c96180d68003003c0038003001a00145db8bc5164e0f44000400f800e000c006800b04a600540168005022e001c2c58ba7163e0f4408d81f50d26003a00ac00b001a094c01280070006162c5d38baf00ba2ec2004c02500420034003807d0066000c00e846906d6022c00280070006007400b80150012162c018844709c900860038017000e162c002807d002a00a4010800325ee0072019c07d150500c603e8a76805301f45404021805200841ea89e480530f441ec8028805700b422584470055002600482ce800716ac001402f80120342016c00901dd00ae0048bf8805300244f44027801228c2011c009168d00860048a66803f00245a2401b80122bea00cc0091731005e2d88002802b01f40098a78801f000c8508ba28013006c00c801f0896080c0018019003e112c00a80170202) (ReplayFast.packedGroup 0 0x98007004a000c0c4800d0002003c01280070006004403f80070b16)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34860 : (runProg 6 (evenMask 217) (s34860,get4 s34860 0) p34860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h52 h54 h63 h64 h76 h80 h94 h100 h103 h109 h114 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34860 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3627,Z7824,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1605 u127 127),(R Z5611 u114 114),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6898,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3882,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),(R (R Z5096 u27 27) u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u36 Z1823 36),(R Z5821 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u117 Z2764 117),Z7047,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z387,(R Z4319 u27 27),Z387,Z387⟩,⟨(R u7 Z1149 7),Z5263,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),(R Z6318 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3018,Z7338,Z3018,Z3018⟩⟩,⟨⟨Z605,Z4582,Z605,Z605⟩,⟨Z1379,Z5410,Z1379,Z1379⟩,⟨Z2237,Z6758,Z2237,Z2237⟩,⟨Z3425,Z7606,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z4961 u27 27),Z887,Z887⟩,⟨(R u1 Z1663 1),Z5712,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6927,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z290,Z4116,Z290,Z290⟩,⟨Z1023,Z5122,Z1023,Z1023⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R u63 Z2843 63),Z7137,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z450,(R (R Z4347 u27 27) u114 114),Z450,Z450⟩,⟨Z1203,(R Z5318 u27 27),Z1203,Z1203⟩,⟨(R u57 Z2086 57),Z6457,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z7389,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z652,(R Z4624 u109 109),Z652,Z652⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),(R Z5441 u27 27),(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨Z2269,Z6798,Z2269,Z2269⟩,⟨Z3470,Z7657,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u27 27),(R Z5031 u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u36 Z1714 36),Z5754,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2659,Z6968,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z314 7),Z4198,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1077,(R Z5170 u109 109),Z1077,Z1077⟩,⟨Z1951,Z6030,Z1951,Z1951⟩,⟨(R (R Z2925 u116 116) u128 128),Z7212,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4400 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1225,(R Z5344 u109 109),Z1225,Z1225⟩,⟨(R Z2161 u46 46),Z6589,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3319,(R Z7464 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z703 u94 94),Z4667,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5482 u27 27) u109 109) u114 114),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6849,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3522,Z7714,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3830,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,Z5071,Z968,Z968⟩,⟨Z1765,(R (R Z5790 u109 109) u114 114),Z1765,Z1765⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7006,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩⟩,⟨⟨(R u7 Z336 7),Z4271,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1121,Z5206,Z1121,Z1121⟩,⟨(R u7 Z1981 7),Z6154,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7279,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z529 76),Z4459,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1277 121),(R Z5382 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6713,Z2210,Z2210⟩,⟨Z3375,Z7515,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),Z4723,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1556,(R Z5545 u114 114),Z1556,Z1556⟩,⟨(R u63 Z2413 63),Z6874,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3583,Z7782,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,Z7837,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z4937 u27 27),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1611 28),(R Z5619 u114 114),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2491,Z6911,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3955,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u52 (R u28 Z988 28) 52),Z5102,(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u36 Z1827 36),(R Z5829 u109 109),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7061,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4330 u27 27),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1165 71),Z5283,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2048 36),Z6370,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z3032 57),Z7350,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z620,(R Z4591 u109 109),Z620,Z620⟩,⟨Z1386,(R Z5424 u27 27),Z1386,Z1386⟩,⟨Z2241,(R Z6764 u80 80),Z2241,Z2241⟩,⟨Z3441,Z7618,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3712,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,Z4970,Z895,Z895⟩,⟨Z1680,Z5723,Z1680,Z1680⟩,⟨(R Z2585 u54 54),(R Z6935 u80 80),(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z294,(R Z4132 u27 27),Z294,Z294⟩,⟨(R Z1047 u53 53),(R Z5142 u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1897 u53 53),Z5974,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2858,Z7146,Z2858,Z2858⟩⟩,⟨⟨(R Z462 u12 12),(R Z4358 u27 27),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1209,(R Z5322 u27 27),Z1209,Z1209⟩,⟨(R u121 Z2112 121),Z6470,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3204 126),(R Z7417 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z663,(R Z4631 u109 109),Z663,Z663⟩,⟨Z1455,(R (R Z5465 u27 27) u109 109),Z1455,Z1455⟩,⟨(R u76 Z2275 76),Z6807,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3489,Z7673,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z943 u27 27),Z5039,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u36 Z1724 36),(R (R Z5762 u109 109) u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2663 u116 116),Z6976,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4223 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R Z5181 u114 114),Z1088,Z1088⟩,⟨Z1961,Z6046,Z1961,Z1961⟩,⟨(R (R Z2930 u116 116) u128 128),Z7242,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z486,Z4416,Z486,Z486⟩,⟨Z1229,Z5350,Z1229,Z1229⟩,⟨Z2177,Z6614,Z2177,Z2177⟩,⟨Z3323,(R Z7470 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),(R Z4676 u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 Z1504 62),(R Z5492 u27 27),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),Z6856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3533,Z7722,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z972 28),Z5077,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u36 Z1773 36),(R Z5796 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7016,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4283 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u94 94),(R Z5220 u27 27),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1990 7),Z6206,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7287,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z545,Z4519,Z545,Z545⟩,⟨Z1288,(R (R Z5391 u109 109) u114 114),Z1288,Z1288⟩,⟨Z2220,Z6723,Z2220,Z2220⟩,⟨Z3384,Z7541,Z3384,Z3384⟩⟩,⟨⟨Z772,Z4908,Z772,Z772⟩,⟨Z1580,Z5556,Z1580,Z1580⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6885,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3591,Z7787,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z4946 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u28 Z1623 28),(R Z5632 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z6917 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z267,(R Z4064 u27 27),Z267,Z267⟩,⟨Z999,(R Z5109 u114 114),Z999,Z999⟩,⟨(R u36 Z1831 36),(R Z5840 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7074 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4335 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1172 71),(R Z5300 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,Z6390,Z2072,Z2072⟩,⟨(R u121 Z3058 121),Z7367,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z626,(R Z4600 u114 114),Z626,Z626⟩,⟨(R Z1390 u92 92),(R Z5432 u27 27),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2245,Z6772,Z2245,Z2245⟩,⟨Z3447,Z7624,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R Z4985 u114 114),Z907,Z907⟩,⟨(R u65 Z1695 65),(R Z5732 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2623 52),(R Z6940 u80 80),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4177,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1053 117),Z5152,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,Z5998,Z1925,Z1925⟩,⟨(R u52 Z2884 52),Z7160,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4363 u27 27),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1215,Z5330,Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z6509,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u63 Z3228 63),(R Z7438 u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4644 u109 109),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1470 u61 61),(R Z5470 u27 27),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u76 Z2284 76),Z6813,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3500,Z7678,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R Z5045 u114 114),Z950,Z950⟩,⟨Z1743,Z5769,Z1743,Z1743⟩,⟨(R u52 Z2668 52),Z6985,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z324 71),Z4243,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1100 u54 54),(R Z5193 u27 27),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z1968,Z6086,Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z7266,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4435,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1235,Z5370,Z1235,Z1235⟩,⟨Z2186,Z6638,Z2186,Z2186⟩,⟨Z3341,(R Z7476 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),(R Z4685 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 Z1513 62),(R Z5500 u27 27),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R Z2396 u109 109),Z6863,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3547,Z7729,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z976,Z5086,Z976,Z976⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5802 u114 114),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u52 Z2684 52),Z7022,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z344 7),Z4295,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5228,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6245,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2965,(R Z7300 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u76 Z587 76),Z4535,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1305,(R Z5397 u114 114),Z1305,Z1305⟩,⟨Z2226,Z6728,Z2226,Z2226⟩,⟨Z3390,Z7553,Z3390,Z3390⟩⟩,⟨⟨Z782,Z4914,Z782,Z782⟩,⟨Z1585,(R Z5574 u114 114),Z1585,Z1585⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6889,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3606,Z7803,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,(R Z4953 u27 27),Z877,Z877⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5641 u114 114),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2521 57),Z6923,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z272,(R Z4100 u114 114),Z272,Z272⟩,⟨(R (R Z1018 u92 92) u116 116),Z5118,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1835 36) 52),(R Z5854 u114 114),(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2825,Z7092,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R Z4342 u27 27),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1193,(R Z5313 u27 27),Z1193,Z1193⟩,⟨(R (R Z2079 u100 100) u103 103),Z6426,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3071,Z7380,Z3071,Z3071⟩⟩,⟨⟨(R Z647 u109 109),Z4614,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1407 28),(R Z5436 u27 27),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u36 Z2253 36),(R Z6786 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3455,Z7636,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z914 u114 114),Z5019,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u65 Z1703 65),(R Z5741 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2655,Z6953,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z307 7),Z4183,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u117 Z1064 117),Z5160,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6010,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7185,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z478 76),Z4383,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1221,(R Z5334 u114 114),Z1221,Z1221⟩,⟨Z2145,Z6570,Z2145,Z2145⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7457 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,Z4655,Z696,Z696⟩,⟨Z1485,(R Z5476 u27 27),Z1485,Z1485⟩,⟨Z2310,Z6824,Z2310,Z2310⟩,⟨Z3506,Z7705,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,Z5057,Z961,Z961⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5777 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7002,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4254 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1105,Z5199,Z1105,Z1105⟩,⟨Z1973,(R Z6110 u80 80),Z1973,Z1973⟩,⟨(R (R u57 Z2948 57) u61 61),Z7272,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4447 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z1270 121),(R Z5376 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,Z6662,Z2194,Z2194⟩,⟨Z3355,Z7495,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4702,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 Z1519 62),Z5512,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u63 Z2404 63),Z6869,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3566,Z7772,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z194,Z3878,Z194,Z194⟩,⟨(R u52 Z980 52),(R Z5092 u27 27),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u36 Z1819 36),Z5814,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u117 Z2755 117),Z7027,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4308,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),(R Z5241 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2033,Z6270,Z2033,Z2033⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7314,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4555,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5403 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2233,Z6742,Z2233,Z2233⟩,⟨Z3417,Z7561,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),Z4923,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1601 u127 127),(R Z5602 u114 114),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2463,Z6894,Z2463,Z2463⟩,⟨Z3611,Z7812,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7827,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4931 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1606,Z5612,Z1606,Z1606⟩,⟨(R (R Z2480 u46 46) u64 64),Z6900,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3883,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u52 (R u28 Z985 28) 52),(R Z5097 u27 27),(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R (R Z5823 u109 109) u114 114),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7053 u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4320 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2042 36),(R Z6322 u80 80),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7340,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z609,Z4583,Z609,Z609⟩,⟨Z1381,Z5415,Z1381,Z1381⟩,⟨Z2238,Z6759,Z2238,Z2238⟩,⟨Z3427,Z7608,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,(R Z4964 u27 27),Z888,Z888⟩,⟨(R u1 Z1666 1),Z5714,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6928,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z4126,Z291,Z291⟩,⟨Z1025,Z5125,Z1025,Z1025⟩,⟨Z1873,Z5958,Z1873,Z1873⟩,⟨(R Z2848 u53 53),Z7139,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z458,(R (R Z4348 u27 27) u114 114),Z458,Z458⟩,⟨Z1205,(R (R Z5319 u27 27) u109 109),Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z6462,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7392,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z653,(R (R Z4625 u109 109) u114 114),Z653,Z653⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5454 u27 27),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨Z2271,Z6800,Z2271,Z2271⟩,⟨Z3471,Z7661,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,(R Z5034 u109 109),Z940,Z940⟩,⟨Z1717,(R Z5755 u114 114),Z1717,Z1717⟩,⟨(R Z2660 u116 116),Z6970,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4200,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1079,Z5176,Z1079,Z1079⟩,⟨Z1952,Z6037,Z1952,Z1952⟩,⟨(R (R Z2926 u116 116) u128 128),Z7220,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z483,Z4411,Z483,Z483⟩,⟨Z1226,Z5345,Z1226,Z1226⟩,⟨(R Z2162 u46 46),Z6602,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3320,(R Z7465 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4668,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5486 u27 27) u109 109),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2321 u61 61),Z6850,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z7718,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R Z5073 u27 27),Z969,Z969⟩,⟨(R u36 Z1768 36),(R Z5791 u109 109),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u52 Z2677 52),Z7009,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4275,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1123 u94 94),(R Z5209 u27 27),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1984 7),Z6170,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),Z7280,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z531,Z4462,Z531,Z531⟩,⟨(R u121 Z1279 121),(R Z5384 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6714,Z2212,Z2212⟩,⟨Z3376,Z7533,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),Z4724,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1557 63),Z5548,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2415 63),Z6875,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3585,Z7783,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,Z7843,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4938,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u28 Z1612 28),Z5623,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2501 u128 128),Z6912,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨(R u52 Z989 52),Z5105,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5830 u109 109),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7062,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4331 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1167 71),(R Z5290 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,Z6374,Z2054,Z2054⟩,⟨(R u121 Z3046 121),Z7362,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,Z4595,Z621,Z621⟩,⟨Z1387,(R (R Z5425 u27 27) u114 114),Z1387,Z1387⟩,⟨Z2242,Z6766,Z2242,Z2242⟩,⟨Z3443,Z7619,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z901,Z4972,Z901,Z901⟩,⟨(R u65 Z1689 65),(R Z5725 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6937 u80 80),Z2613,Z2613⟩⟩,⟨⟨Z295,Z4139,Z295,Z295⟩,⟨(R Z1048 u53 53),Z5146,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u117 Z1903 117),Z5982,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2864 117),Z7152,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4359 u27 27),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1210,(R Z5324 u27 27),Z1210,Z1210⟩,⟨(R u121 Z2117 121),Z6498,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),(R Z7422 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4639 u109 109),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1461,(R Z5466 u27 27),Z1461,Z1461⟩,⟨(R u76 Z2278 76),Z6809,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3491,Z7674,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,Z5040,Z945,Z945⟩,⟨(R u36 Z1726 36),(R Z5763 u109 109),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2664 u116 116),Z6977,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4227,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1090,Z5184,Z1090,Z1090⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨(R u57 Z2936 57),Z7244,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z491,Z4427,Z491,Z491⟩,⟨Z1231,Z5363,Z1231,Z1231⟩,⟨Z2180,Z6618,Z2180,Z2180⟩,⟨Z3326,(R Z7471 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R Z4682 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 Z1507 62),(R (R Z5494 u27 27) u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 Z2391 126),Z6858,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,Z7723,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3866,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z5080 u109 109),Z973,Z973⟩,⟨Z1777,Z5797,Z1777,Z1777⟩,⟨(R u52 Z2681 52),Z7017,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4291 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u94 94),Z5222,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),Z6210,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7295 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4523 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1291 28),(R Z5392 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2222,Z6724,Z2222,Z2222⟩,⟨Z3385,Z7546,Z3385,Z3385⟩⟩,⟨⟨Z774,Z4911,Z774,Z774⟩,⟨Z1581,Z5569,Z1581,Z1581⟩,⟨(R (R Z2449 u103 103) u109 109),(R Z6886 u80 80),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3594,Z7788,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z4947,Z859,Z859⟩,⟨(R Z1630 u64 64),Z5636,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6919,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z268,Z4071,Z268,Z268⟩,⟨Z1002,Z5113,Z1002,Z1002⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5841 u114 114),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u126 Z2812 126),(R Z7075 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4336 u27 27),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1174 71),(R Z5301 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2076,Z6418,Z2076,Z2076⟩,⟨(R u121 Z3059 121),Z7371,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z628,Z4602,Z628,Z628⟩,⟨(R Z1391 u92 92),(R Z5433 u27 27),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u36 Z2247 36),Z6773,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3449,Z7626,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z911,Z4986,Z911,Z911⟩,⟨(R u65 Z1698 65),Z5736,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R Z6945 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z304 7),Z4179,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,Z5155,Z1054,Z1054⟩,⟨Z1928,Z6002,Z1928,Z1928⟩,⟨(R u52 Z2885 52),Z7162,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z472,(R Z4364 u27 27),Z472,Z472⟩,⟨Z1217,Z5331,Z1217,Z1217⟩,⟨(R Z2131 u109 109),Z6510,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u63 Z3231 63),(R Z7440 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z683,(R Z4650 u114 114),Z683,Z683⟩,⟨(R Z1471 u61 61),(R Z5471 u27 27),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u76 Z2287 76),Z6814,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3501,Z7679,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,Z5048,Z952,Z952⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6986,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨(R u71 Z325 71),Z4246,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1101 u54 54),Z5194,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1969,Z6090,Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z7267,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R Z4439 u109 109),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u57 Z1242 57),Z5371,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6642,Z2187,Z2187⟩,⟨Z3351,(R Z7478 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R Z4686 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 Z1515 62),(R Z5501 u27 27),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,⟨Z3548,Z7769,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3875,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u52 Z977 52),(R Z5088 u27 27),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5804 u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2685 36) 52),Z7023,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u71 Z361 71),Z4303,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5229 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6250,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7301 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4543,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1313,Z5398,Z1313,Z1313⟩,⟨Z2228,Z6731,Z2228,Z2228⟩,⟨Z3412,Z7554,Z3412,Z3412⟩⟩,⟨⟨(R Z783 u12 12),(R Z4915 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1590,(R Z5575 u114 114),Z1590,Z1590⟩,⟨Z2454,Z6890,Z2454,Z2454⟩,⟨Z3608,Z7804,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z879,(R Z4956 u27 27),Z879,Z879⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5645,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6924,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5119 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u36 Z1836 36),(R Z5855 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2830 63),Z7101,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4343 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1195,(R Z5314 u27 27),Z1195,Z1195⟩,⟨(R Z2080 u103 103),Z6430,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u52 (R u28 Z3080 28) 52),Z7383,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩,⟨⟨(R Z649 u109 109),Z4615,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1409 28),(R (R Z5437 u27 27) u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2254,(R Z6787 u80 80),Z2254,Z2254⟩,⟨Z3456,Z7637,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u114 114),(R Z5021 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u65 Z1704 65),Z5745,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2656,Z6959,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),Z4184,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),Z5163,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6014,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2908,(R Z7196 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z479 76),Z4387,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1222,Z5337,Z1222,Z1222⟩,⟨Z2151,Z6577,Z2151,Z2151⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7461 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4663,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1487,(R Z5478 u27 27),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z6826,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3517,Z7706,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,Z5060,Z964,Z964⟩,⟨(R (R Z1762 u100 100) u114 114),Z5780,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u52 Z2673 52),Z7003,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4255 u27 27),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1114,Z5201,Z1114,Z1114⟩,⟨Z1974,Z6114,Z1974,Z1974⟩,⟨(R u121 Z2949 121),Z7275,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4448 u114 114),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z1271 121),Z5377,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6674,Z2196,Z2196⟩,⟨Z3357,Z7498,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),Z4703,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 Z1520 62),Z5514,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2406,Z6870,Z2406,Z2406⟩,⟨Z3569,Z7776,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3879,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z981 28),(R Z5093 u27 27),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u36 Z1820 36),(R (R Z5817 u109 109) u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u117 Z2757 117),Z7028,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4315 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1145 7),Z5242,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2035 36),Z6281,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7317,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z4559 u109 109),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R Z1339 u94 94),(R Z5405 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2234,Z6748,Z2234,Z2234⟩,⟨Z3418,Z7572,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z823 1),Z4924,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u127 127),Z5606,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2472,Z6895,Z2472,Z2472⟩,⟨Z3613,Z7818,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z7831,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),Z4932,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u28 Z1607 28),Z5615,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2482,Z6905,Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3885,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u52 Z986 52),(R Z5099 u27 27),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u36 Z1825 36),(R (R Z5825 u109 109) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7059,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4327 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),Z5270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2044,(R Z6326 u80 80),Z2044,Z2044⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7347,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z615,Z4584,Z615,Z615⟩,⟨Z1384,(R Z5418 u27 27),Z1384,Z1384⟩,⟨Z2239,Z6760,Z2239,Z2239⟩,⟨Z3428,Z7612,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3708,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z891,Z4966,Z891,Z891⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2563 52),Z6929,(R u52 Z2563 52),(R u52 Z2563 52)⟩⟩,⟨⟨Z292,(R Z4130 u27 27),Z292,Z292⟩,⟨Z1044,Z5138,Z1044,Z1044⟩,⟨Z1893,Z5962,Z1893,Z1893⟩,⟨(R u117 Z2852 117),Z7142,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z459,(R Z4350 u27 27),Z459,Z459⟩,⟨Z1207,(R Z5320 u27 27),Z1207,Z1207⟩,⟨(R u57 Z2091 57),Z6466,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z7396,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z654,(R (R Z4627 u109 109) u114 114),Z654,Z654⟩,⟨Z1447,(R Z5462 u27 27),Z1447,Z1447⟩,⟨(R u76 Z2272 76),Z6803,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3472,Z7667,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u27 27),(R Z5036 u114 114),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1720,Z5759,Z1720,Z1720⟩,⟨(R Z2661 u116 116),Z6973,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4203,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z5178 u114 114),Z1082,Z1082⟩,⟨Z1954,Z6038,Z1954,Z1954⟩,⟨(R Z2928 u128 128),Z7221,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z484,Z4414,Z484,Z484⟩,⟨Z1227,(R Z5346 u114 114),Z1227,Z1227⟩,⟨Z2164,Z6606,Z2164,Z2164⟩,⟨Z3321,(R Z7468 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z705,(R Z4674 u114 114),Z705,Z705⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5488 u27 27) u114 114),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z6851,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3527,Z7719,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,Z5074,Z970,Z970⟩,⟨(R u36 Z1770 36),(R Z5793 u109 109),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7010,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4278,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u94 94),(R Z5213 u27 27),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1986 7),Z6178,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7282,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z535,Z4464,Z535,Z535⟩,⟨(R u121 Z1280 121),Z5387,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2214,Z6715,Z2214,Z2214⟩,⟨Z3378,Z7535,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),Z4905,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1562 63),Z5549,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2423,Z6878,Z2423,Z2423⟩,⟨Z3586,Z7784,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7845,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z4939,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1614,(R (R Z5626 u109 109) u114 114),Z1614,Z1614⟩,⟨(R (R Z2503 u80 80) u128 128),Z6914,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z261,Z4059,Z261,Z261⟩,⟨(R u52 (R u28 Z990 28) 52),Z5106,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨(R u36 Z1829 36),(R Z5835 u109 109),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7064,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4332 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2070,Z6382,Z2070,Z2070⟩,⟨(R u121 Z3047 121),Z7364,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z623,(R Z4598 u114 114),Z623,Z623⟩,⟨(R Z1388 u92 92),(R Z5426 u27 27),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2243,Z6767,Z2243,Z2243⟩,⟨Z3445,Z7620,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,(R Z4973 u114 114),Z902,Z902⟩,⟨(R u65 Z1692 65),(R (R Z5726 u109 109) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2619 52),(R Z6938 u80 80),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z296,(R Z4166 u114 114),Z296,Z296⟩,⟨(R Z1049 u53 53),(R Z5149 u109 109),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1919 u103 103) u109 109),Z5986,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7158,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4360 u27 27),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1212,(R Z5325 u27 27),Z1212,Z1212⟩,⟨(R u121 Z2119 121),Z6502,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),(R Z7425 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4642 u109 109),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1464,(R (R Z5467 u27 27) u114 114),Z1464,Z1464⟩,⟨Z2280,Z6810,Z2280,Z2280⟩,⟨Z3495,Z7675,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z947,(R Z5042 u114 114),Z947,Z947⟩,⟨(R u36 Z1727 36),(R Z5766 u109 109),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2665,Z6979,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z320 71),(R Z4231 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1097,Z5185,Z1097,Z1097⟩,⟨Z1965,Z6074,Z1965,Z1965⟩,⟨(R u57 Z2939 57),Z7259,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,Z4431,Z493,Z493⟩,⟨Z1232,(R Z5367 u114 114),Z1232,Z1232⟩,⟨Z2183,Z6626,Z2183,Z2183⟩,⟨Z3331,(R Z7474 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z714 7),(R Z4683 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1509 62),(R (R Z5496 u27 27) u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6859,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,Z7724,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3868,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z974 52),Z5081,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1791,Z5799,Z1791,Z1791⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7019,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4292 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z5225,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6218,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7298 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4527,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1299 28),(R Z5394 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2223,Z6725,Z2223,Z2223⟩,⟨Z3386,Z7549,Z3386,Z3386⟩⟩,⟨⟨(R Z779 u12 12),Z4912,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1582,Z5570,Z1582,Z1582⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6887,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3595,Z7798,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z4950,Z864,Z864⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5638 u114 114),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2507,Z6920,Z2507,Z2507⟩⟩,⟨⟨Z269,Z4087,Z269,Z269⟩,⟨Z1008,Z5116,Z1008,Z1008⟩,⟨(R u36 Z1833 36),Z5845,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2813 126),(R Z7076 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4339 u27 27) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1175 71),Z5305,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6422,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u121 Z3060 121),Z7373,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z631,Z4603,Z631,Z631⟩,⟨(R Z1392 u92 92),(R Z5434 u27 27),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2248,Z6774,Z2248,Z2248⟩,⟨Z3451,Z7627,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z912 u114 114),Z4989,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1700 65),(R Z5738 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6951,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z305 7),Z4180,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1056 117),(R Z5157 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1931,Z6005,Z1931,Z1931⟩,⟨Z2888,Z7164,Z2888,Z2888⟩⟩,⟨⟨Z476,Z4371,Z476,Z476⟩,⟨Z1219,(R Z5332 u109 109),Z1219,Z1219⟩,⟨Z2136,Z6518,Z2136,Z2136⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7453 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z685,(R Z4651 u114 114),Z685,Z685⟩,⟨(R Z1472 u61 61),(R (R Z5473 u27 27) u109 109),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2289 u100 100),Z6815,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3503,Z7699,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,Z5049,Z954,Z954⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5774 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u52 Z2670 52),Z6988,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1102 u54 54),Z5195,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1971,Z6102,Z1971,Z1971⟩,⟨(R u57 Z2946 57),Z7268,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z4443,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u121 Z1265 121),(R Z5374 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2188,Z6650,Z2188,Z2188⟩,⟨Z3352,(R Z7479 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),(R Z4687 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 Z1516 62),(R Z5506 u27 27),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z6865,Z2402,Z2402⟩,⟨Z3550,Z7770,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3876,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z978 28),(R Z5089 u27 27),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5805 u114 114),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z7024,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u71 Z363 71),Z4306,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5233,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6262,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7303 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4547,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1322,Z5400,Z1322,Z1322⟩,⟨Z2230,Z6732,Z2230,Z2230⟩,⟨Z3413,Z7557,Z3413,Z3413⟩⟩,⟨⟨Z811,Z4919,Z811,Z811⟩,⟨Z1591,Z5579,Z1591,Z1591⟩,⟨Z2459,Z6892,Z2459,Z2459⟩,⟨Z3609,Z7808,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,(R (R Z4958 u27 27) u109 109),Z882,Z882⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5650,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z4114,Z288,Z288⟩,⟨(R (R Z1021 u92 92) u116 116),Z5120,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R Z5860 u114 114),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2831,Z7112,Z2831,Z2831⟩⟩,⟨⟨Z436,(R Z4344 u27 27),Z436,Z436⟩,⟨Z1197,(R Z5316 u27 27),Z1197,Z1197⟩,⟨(R (R Z2081 u100 100) u103 103),Z6434,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u52 (R u28 Z3091 28) 52),Z7384,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨(R Z650 u109 109),Z4616,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1412 28),(R Z5438 u27 27),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u36 Z2256 36),(R Z6788 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3458,Z7654,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z916 u114 114),Z5026,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1706,Z5750,Z1706,Z1706⟩,⟨Z2657,Z6965,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z309 7),(R Z4195 u27 27),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R Z5165 u109 109),Z1070,Z1070⟩,⟨(R (R Z1949 u46 46) u54 54),Z6018,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2914,Z7207,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z480 76),(R Z4391 u109 109),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1223,Z5338,Z1223,Z1223⟩,⟨(R Z2157 u46 46),Z6578,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3317,(R Z7462 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4665,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1490,(R Z5479 u27 27),Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),Z6833,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3519,Z7708,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨Z966,Z5066,Z966,Z966⟩,⟨(R Z1763 u114 114),Z5781,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7004,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨Z334,(R Z4256 u27 27),Z334,Z334⟩,⟨Z1115,(R Z5202 u114 114),Z1115,Z1115⟩,⟨Z1975,Z6126,Z1975,Z1975⟩,⟨(R u121 Z2951 121),Z7277,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z525 76),Z4450,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1274 121),Z5379,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6690,Z2198,Z2198⟩,⟨Z3372,Z7505,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),Z4704,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R Z5515 u114 114),Z1553,Z1553⟩,⟨(R u63 Z2407 63),Z6871,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3570,Z7777,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3880,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R (R Z5094 u27 27) u109 109),Z982,Z982⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5818 u109 109),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u117 Z2758 117),Z7033,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4316 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5245,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2036 36),(R Z6306 u80 80),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7326,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z4567 u114 114),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5406 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2235,Z6752,Z2235,Z2235⟩,⟨Z3422,Z7582,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z828 1),Z4927,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1603 u127 127),Z5608,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6896,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3619,Z7819,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7833,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4935,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1609,(R Z5617 u109 109),Z1609,Z1609⟩,⟨Z2485,Z6908,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3914 u27 27),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R Z5100 u27 27),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R (R Z5826 u109 109) u114 114),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7060,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4328 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5275,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2047 36),(R Z6334 u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7349,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z618,(R Z4590 u109 109),Z618,Z618⟩,⟨Z1385,(R Z5421 u27 27),Z1385,Z1385⟩,⟨Z2240,Z6761,Z2240,Z2240⟩,⟨Z3430,Z7615,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3710,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z892,Z4969,Z892,Z892⟩,⟨(R u1 Z1675 1),(R Z5717 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u52 Z2576 52),Z6931,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z293,(R Z4131 u27 27),Z293,Z293⟩,⟨(R Z1046 u53 53),Z5141,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1894 u53 53),(R Z5970 u80 80),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2855 117),Z7145,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4352 u27 27),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1208,(R (R Z5321 u27 27) u114 114),Z1208,Z1208⟩,⟨(R u57 Z2095 57),Z6469,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7405 u80 80),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4628 u109 109) u114 114),Z657,Z657⟩,⟨Z1450,(R Z5464 u27 27),Z1450,Z1450⟩,⟨Z2274,Z6806,Z2274,Z2274⟩,⟨Z3473,Z7670,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u27 27),Z5037,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u36 Z1723 36),(R Z5761 u109 109),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2662 u116 116),Z6975,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4215,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1084,(R Z5180 u114 114),Z1084,Z1084⟩,⟨Z1957,(R Z6042 u80 80),Z1957,Z1957⟩,⟨(R (R Z2929 u116 116) u128 128),Z7232,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z485,Z4415,Z485,Z485⟩,⟨Z1228,Z5347,Z1228,Z1228⟩,⟨Z2171,Z6610,Z2171,Z2171⟩,⟨Z3322,(R Z7469 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),(R Z4675 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1499 u125 125),(R Z5491 u27 27),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6852,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,Z7720,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z5075,Z971,Z971⟩,⟨(R u36 Z1771 36),(R Z5794 u109 109),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u52 Z2679 52),Z7013,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4279,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u94 94),(R (R Z5216 u27 27) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1987 7),Z6202,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7284,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z538,Z4515,Z538,Z538⟩,⟨Z1282,Z5388,Z1282,Z1282⟩,⟨Z2217,(R Z6716 u80 80),Z2217,Z2217⟩,⟨Z3382,Z7540,Z3382,Z3382⟩⟩,⟨⟨(R Z754 u80 80),(R Z4906 u27 27),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1574 u27 27),(R Z5553 u114 114),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2434,Z6884,Z2434,Z2434⟩,⟨Z3589,Z7786,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z4942,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u28 Z1618 28),(R Z5630 u109 109),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6916,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z263,(R Z4063 u27 27),Z263,Z263⟩,⟨Z997,Z5108,Z997,Z997⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5838 u114 114),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7073 u80 80),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4334 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1171 71),(R Z5298 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,Z6386,Z2071,Z2071⟩,⟨(R u121 Z3048 121),Z7366,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R Z4599 u114 114),Z625,Z625⟩,⟨(R Z1389 u92 92),(R Z5429 u27 27),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z2244 36),Z6771,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3446,Z7622,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3718,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z904,Z4977,Z904,Z904⟩,⟨(R u65 Z1694 65),(R Z5727 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2620 52),(R Z6939 u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨Z298,(R Z4168 u114 114),Z298,Z298⟩,⟨Z1051,(R Z5151 u114 114),Z1051,Z1051⟩,⟨Z1924,Z5994,Z1924,Z1924⟩,⟨Z2878,Z7159,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z469 76),(R Z4362 u27 27),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1213,Z5329,Z1213,Z1213⟩,⟨(R u121 Z2123 121),Z6506,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7428 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4643 u109 109),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1469 u61 61),(R Z5468 u27 27),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u76 Z2281 76),Z6812,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3498,Z7677,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,(R Z5044 u114 114),Z948,Z948⟩,⟨Z1729,(R Z5768 u114 114),Z1729,Z1729⟩,⟨(R u52 Z2667 52),Z6981,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z321 71),Z4235,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1098 u54 54),Z5190,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1966,Z6082,Z1966,Z1966⟩,⟨(R u57 Z2940 57),Z7265,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4434,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1233,Z5368,Z1233,Z1233⟩,⟨Z2185,Z6634,Z2185,Z2185⟩,⟨Z3335,(R Z7475 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z716 7),(R Z4684 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1510 62),(R (R Z5497 u27 27) u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6860,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,Z7727,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u28 Z975 28),(R Z5082 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1805,Z5800,Z1805,Z1805⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7021,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4294,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z5226,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z6234 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7299 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4531 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1302 28),(R Z5395 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2224,Z6726,Z2224,Z2224⟩,⟨Z3388,Z7552,Z3388,Z3388⟩⟩,⟨⟨(R Z780 u12 12),(R Z4913 u109 109),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1584,(R Z5572 u114 114),Z1584,Z1584⟩,⟨(R (R Z2452 u103 103) u127 127),Z6888,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3596,Z7799,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z875,(R Z4952 u27 27),Z875,Z875⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5640 u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z6921,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,(R Z4089 u109 109),Z270,Z270⟩,⟨(R Z1017 u92 92),Z5117,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5850,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u126 Z2818 126),Z7089,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4340 u27 27) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1182,Z5310,Z1182,Z1182⟩,⟨(R (R Z2078 u100 100) u103 103),Z6425,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R Z3069 u127 127),Z7377,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z646,Z4611,Z646,Z646⟩,⟨(R u28 Z1405 28),(R (R Z5435 u27 27) u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u36 Z2250 36),(R Z6785 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3452,Z7631,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z913 u114 114),Z5010,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1701 65),(R Z5740 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2652,Z6952,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),Z4182,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1058 117),Z5158,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u52 Z2897 52),Z7182,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z477 76),Z4379,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1220,Z5333,Z1220,Z1220⟩,⟨Z2140,Z6522,Z2140,Z2140⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7455 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4654,Z687,Z687⟩,⟨Z1484,(R (R Z5475 u27 27) u114 114),Z1484,Z1484⟩,⟨Z2308,Z6823,Z2308,Z2308⟩,⟨Z3505,Z7701,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,Z5054,Z958,Z958⟩,⟨(R Z1760 u100 100),(R Z5776 u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2671 52),Z7001,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5198,Z1103,Z1103⟩,⟨Z1972,Z6106,Z1972,Z1972⟩,⟨(R u57 Z2947 57),Z7269,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4446 u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1268 121),Z5375,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨Z3353,(R Z7483 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4688 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 Z1518 62),Z5511,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2403,Z6866,Z2403,Z2403⟩,⟨Z3563,Z7771,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3877,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5091 u27 27),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R Z1817 u103 103),Z5809,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2748 117),Z7026,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4307,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5240,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2032,Z6269,Z2032,Z2032⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7304 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4548,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5401,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2232,(R Z6733 u80 80),Z2232,Z2232⟩,⟨Z3415,Z7558,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),Z4921,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1600,Z5584,Z1600,Z1600⟩,⟨Z2461,Z6893,Z2461,Z2461⟩,⟨Z3610,Z7809,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R (R Z4960 u27 27) u114 114),Z885,Z885⟩,⟨Z1659,(R Z5709 u109 109),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z4115,Z289,Z289⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5121 u114 114),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5866,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u63 Z2842 63),Z7122,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z440,(R (R Z4346 u27 27) u114 114),Z440,Z440⟩,⟨Z1198,(R Z5317 u27 27),Z1198,Z1198⟩,⟨Z2083,Z6446,Z2083,Z2083⟩,⟨(R (R Z3118 u116 116) u128 128),Z7385,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4623 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),(R Z5440 u27 27),(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨(R u36 Z2259 36),Z6793,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3469,Z7655,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,Z5027,Z917,Z917⟩,⟨Z1712,(R Z5753 u109 109),Z1712,Z1712⟩,⟨Z2658,Z6966,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z310 7),(R Z4196 u27 27),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,(R (R Z5166 u109 109) u114 114),Z1076,Z1076⟩,⟨(R (R Z1950 u46 46) u54 54),Z6029,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2920,Z7209,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z481 76),(R Z4399 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1224,Z5341,Z1224,Z1224⟩,⟨(R Z2159 u46 46),Z6586,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3318,(R Z7463 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4666,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5481 u27 27) u109 109),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6848,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3521,Z7712,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,(R Z5067 u114 114),Z967,Z967⟩,⟨(R (R Z1764 u100 100) u114 114),Z5786,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u52 Z2675 52),Z7005,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u7 Z335 7),Z4263,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,Z5203,Z1118,Z1118⟩,⟨Z1976,Z6138,Z1976,Z1976⟩,⟨(R u121 Z2952 121),Z7278,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z526 76),Z4451,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1276 121),Z5380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,Z6698,Z2207,Z2207⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),Z4722,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1555,Z5519,Z1555,Z1555⟩,⟨Z2412,Z6873,Z2412,Z2412⟩,⟨Z3581,Z7778,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3881,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z983 52),(R Z5095 u27 27),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u36 Z1822 36),(R Z5820 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u117 Z2761 117),Z7035,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4318 u27 27),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u7 Z1148 7),(R Z5262 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,(R Z6314 u80 80),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7337,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,Z4571,Z599,Z599⟩,⟨Z1378,Z5409,Z1378,Z1378⟩,⟨Z2236,Z6756,Z2236,Z2236⟩,⟨Z3424,Z7599,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z830 1),Z4928,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1604 u127 127),Z5610,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6897,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3620,Z7823,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34860 ok34860)
