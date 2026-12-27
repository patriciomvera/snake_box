import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s43857 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 14966579351) (lf 100067101294636) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309471) (lf 7969876220142187741192) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 7969876238833885413418) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 918820095555379338) (lf 3416479) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 127004935774371) (lf 131953475846196) (lf 127004935774371) (lf 127004935774371)) (node (lf 120410416455883) (lf 8781442889593360089100) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957033566376) (lf 8191291226307494019142) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 29139004497941) (lf 12483387450) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167038635) (lf 1053962166686400598) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670284) (lf 7969741119849947774998) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 958547)) (node (node (lf 7969714099905612644488) (lf 981868287690981400) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030833321) (lf 5682272789415183171592) (lf 132503030833321) (lf 132503030833321)) (node (lf 12765570287405265141786) (lf 8191210140623480274976) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293463))) (node (node (node (lf 89070240874630) (lf 3440987) (lf 89070240874630) (lf 89070240874630)) (node (lf 123705863905425) (lf 128654404042796) (lf 123705863905425) (lf 123705863905425)) (node (lf 5704818755) (lf 8781623031379431981064) (lf 5704818755) (lf 5704818755)) (node (lf 1892455) (lf 8560145030894435418160) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 810731504870522904) (lf 1302673) (lf 1302673)) (node (lf 3288670247) (lf 8412670162993851039802) (lf 3288670247) (lf 3288670247)) (node (lf 1495239061920104460) (lf 6272586620770541846548) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207784521898) (lf 8560289168072744091736) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117110136348821) (lf 128652189450326) (lf 117110136348821) (lf 117110136348821)) (node (lf 1351104630041640972) (lf 131956025983066) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48933972254741) (lf 8560145016600784257046) (lf 48933972254741) (lf 48933972254741)) (lf 2023543)) (node (node (lf 120407060603027) (lf 7822230220953321111580) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557187605) (lf 7305604282303086018568) (lf 3557187605) (lf 3557187605)) (node (lf 6376054863) (lf 8560262115688654241824) (lf 6376054863) (lf 6376054863)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 8412634130898297126964) (lf 15235113123) (lf 15235113123)) (node (lf 13826056326) (lf 8191020978444014092300) (lf 13826056326) (lf 13826056326)) (node (lf 131407143526599) (lf 8781695110963702595632) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473613) (lf 1053928083772227612) (lf 3288473613) (lf 3288473613)) (node (lf 97318121824421) (lf 8412670172889455689804) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449747535) (lf 6494019607249497178132) (lf 7449747535) (lf 7449747535)) (lf 132507192058063)) (node (node (lf 100615985504407) (lf 1053967666459263076) (lf 100615985504407) (lf 100615985504407)) (node (lf 3154468903) (lf 855760902866583564) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 6272613645666841002010) (lf 48934106488855) (lf 48934106488855)) (lf 3162371)) (node (node (lf 1279039888305635348) (lf 8486484144393913319452) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 104465886920854) (lf 8191093033839028895752) (lf 104465886920854) (lf 104465886920854)) (node (lf 1585320401457315920) (lf 8191291207615796346916) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522861))) (node (node (node (lf 1400971) (lf 3408241) (lf 1400971) (lf 1400971)) (node (lf 99517413531813) (lf 8265123228703135580212) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159877) (lf 7010501415318493364236) (lf 7047159877) (lf 7047159877)) (node (lf 57731273498665) (lf 7674737355146901635140) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 1008905281637974068) (lf 14027071633) (lf 14027071633)) (node (lf 1400875) (lf 8412697198885266473044) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8191291198819703324692) (lf 16040845519) (lf 16040845519)) (lf 1657386792662138928)) (node (node (lf 1677893641) (lf 16107233392) (lf 1677893641) (lf 1677893641)) (node (lf 8781505959783715651750) (lf 1071965570817966150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385241) (lf 7010510433512864399392) (lf 5973385241) (lf 5973385241)) (lf 3244301)) (node (node (lf 4228128799) (lf 112161460944936) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814563866) (lf 7010555456314998652936) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913040483) (lf 8191246172719034187814) (lf 6913040483) (lf 6913040483)) (lf 3440961)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 112161729380396) (lf 18143888220177) (lf 18143888220177)) (node (lf 105015844126878) (lf 7674737322161552801800) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678058756990325784612) (lf 7969885246033140170794) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 253969) (lf 3539325) (lf 253969) (lf 253969)) (node (lf 100617059360931) (lf 8855392018564662329398) (lf 100617059360931) (lf 100617059360931)) (node (lf 981897982156300426) (lf 7969885229540465754124) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1630363545429098570) (lf 8781623065464292442182) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 46732801187861) (lf 116557561380948) (lf 46732801187861) (lf 46732801187861)) (node (lf 6862972516324592599178) (lf 1035953265466703958) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1080987069898653840) (lf 7010555464011580047382) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 974899)) (node (node (lf 972865490711117960) (lf 8486484142194890063896) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1080961229026328744) (lf 7231799291609604079624) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 120410684874907) (lf 7969876233336327274528) (lf 120410684874907) (lf 120410684874907)) (lf 3244315))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821472912) (lf 8412535051706494795828) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5704818693) (lf 5682263784414951669772) (lf 5704818693) (lf 5704818693)) (node (lf 61029808136231) (lf 7969876242132420296752) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 83571944112152) (lf 1433739) (lf 1433739)) (node (lf 7046766631) (lf 116560715481146) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082829) (lf 8559982885914686996500) (lf 114912724082829) (lf 114912724082829)) (lf 7584211051)) (node (node (lf 954862087519248530) (lf 1008926172627337306) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 95119232770189) (lf 126458870415456) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 8781532967083465801750) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 7986798679)) (node (node (lf 120409073901723) (lf 100066027552796) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482900) (lf 6493974564656153624584) (lf 1482900) (lf 1482900)) (node (lf 123710025195679) (lf 8560036937906308562980) (lf 123710025195679) (lf 123710025195679)) (lf 3260711))) (node (node (node (lf 92919001391241) (lf 3424615) (lf 92919001391241) (lf 92919001391241)) (node (lf 55528357437477) (lf 8265096207105371308084) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270597) (lf 7231799293808627335180) (lf 5973270597) (lf 5973270597)) (node (lf 135805726941351) (lf 7674737351848366751806) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5435957257) (lf 810740300963545128) (lf 5435957257) (lf 5435957257)) (node (lf 128104984289447) (lf 116561923440716) (lf 128104984289447) (lf 128104984289447)) (node (lf 6375989319) (lf 7231916391796985692180) (lf 6375989319) (lf 6375989319)) (lf 1080995317913796814)) (node (node (lf 819738705199775878) (lf 15301640203) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 7449468967) (lf 936838890298933284) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 7305676349792728727578) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3252619)) (node (node (lf 88521223397525) (lf 123155772080156) (lf 88521223397525) (lf 88521223397525)) (node (lf 1107989974220062870) (lf 7010510420318724866056) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123710025179345) (lf 8781695104366632828964) (lf 123710025179345) (lf 123710025179345)) (lf 3391797))) (node (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (node (lf 810742502202319010) (lf 119858847760436) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5973352457) (lf 6494001588452941152268) (lf 5973352457) (lf 5973352457)) (node (lf 7584161893) (lf 8781541999571487998020) (lf 7584161893) (lf 7584161893))) (node (node (lf 1543675923) (lf 12080701492) (lf 1543675923) (lf 1543675923)) (node (lf 58826892337187) (lf 8634085149367948017748) (lf 58826892337187) (lf 58826892337187)) (node (lf 6510223437) (lf 8781623037976501747732) (lf 6510223437) (lf 6510223437)) (lf 132507192074449)) (node (node (lf 5972893705) (lf 8412417942723020161048) (lf 5972893705) (lf 5972893705)) (node (lf 3288703017) (lf 5460866824533992112136) (lf 3288703017) (lf 3288703017)) (node (lf 123159866671256) (lf 8781415878990712094752) (lf 123159866671256) (lf 123159866671256)) (lf 3211535)) (node (node (lf 6375596059) (lf 1035920280117755944) (lf 6375596059) (lf 6375596059)) (node (lf 12752216218) (lf 7674638242969750470664) (lf 12752216218) (lf 12752216218)) (node (lf 7181459523) (lf 8781623047872106397734) (lf 7181459523) (lf 7181459523)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3473749) (lf 548899) (lf 548899)) (node (lf 6509830169) (lf 8855392013067104190508) (lf 6509830169) (lf 6509830169)) (node (lf 516129) (lf 8781541966586139164680) (lf 516129) (lf 516129)) (node (lf 128108474425509) (lf 8560262121186212380714) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 385035) (lf 3441023) (lf 385035) (lf 385035)) (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173398212746) (lf 8560226075896518934540) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13355938164155175485482) (lf 8191291228506517274698) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 99516071190675) (lf 1035944471588290644) (lf 99516071190675) (lf 99516071190675)) (node (lf 8633913991695749628042) (lf 15435874390) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107619411) (lf 7969786155846221561878) (lf 6107619411) (lf 6107619411)) (lf 13651122103079349665842)) (node (node (lf 50031738740763) (lf 125354526933016) (lf 50031738740763) (lf 50031738740763)) (node (lf 1080961228892078224) (lf 7969669054559328321544) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 120410617757850) (lf 7969885240535582031904) (lf 120410617757850) (lf 120410617757850)) (lf 3375389))) (node (node (node (lf 73735) (lf 3408225) (lf 73735) (lf 73735)) (node (lf 2885984291) (lf 8264979113515059462196) (lf 2885984291) (lf 2885984291)) (node (lf 15302492357) (lf 6272559594774731063308) (lf 15302492357) (lf 15302492357)) (node (lf 131407277777123) (lf 8781541988576371720240) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695879) (lf 1008889888743620632) (lf 1695879) (lf 1695879)) (node (lf 57727649128485) (lf 8486511182484352008250) (lf 57727649128485) (lf 57727649128485)) (node (lf 936861435992506508) (lf 7010483405318030360596) (lf 936861435992506508) (lf 936861435992506508)) (lf 7449960551)) (node (node (lf 30238650343447) (lf 14630871130) (lf 30238650343447) (lf 30238650343447)) (node (lf 96768634470540) (lf 128658162139236) (lf 96768634470540) (lf 96768634470540)) (node (lf 117112149942421) (lf 8781541974282720559126) (lf 117112149942421) (lf 117112149942421)) (lf 3113076)) (node (node (lf 8043618172539944263818) (lf 102265050841116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228309031) (lf 7674566185375712411656) (lf 4228309031) (lf 4228309031)) (node (lf 1008928926708908190) (lf 7010555471708161441828) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331))) (node (node (node (lf 92369178402950) (lf 3441003) (lf 92369178402950) (lf 92369178402950)) (node (lf 55528894275589) (lf 8855392017465150701620) (lf 55528894275589) (lf 55528894275589)) (node (lf 7047094343) (lf 7010456379322219577356) (lf 7047094343) (lf 7047094343)) (node (lf 9076870068535266394278) (lf 8781541996272953114686) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9731940489) (lf 1053934681110429736) (lf 9731940489) (lf 9731940489)) (node (lf 128104447385737) (lf 123158993305676) (lf 128104447385737) (lf 128104447385737)) (node (lf 14027448519) (lf 8560081965106489327636) (lf 14027448519) (lf 14027448519)) (lf 1080995317645164718)) (node (node (lf 18143619768341) (lf 15435874311) (lf 18143619768341) (lf 18143619768341)) (node (lf 12819243183) (lf 855780694075883568) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348821) (lf 7969849208440028119066) (lf 53332287348821) (lf 53332287348821)) (lf 3482023)) (node (node (lf 720662262378037388) (lf 128653330300956) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 434217) (lf 8560036922513145774088) (lf 434217) (lf 434217)) (node (lf 123710025113761) (lf 8560081975002093977638) (lf 123710025113761) (lf 123710025113761)) (lf 3309881))) (node (node (node (lf 81000833945388945089052676) (lf 3506547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026919682631073957) (lf 123157382692916) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12101532535097922191368) (lf 7969759128750899150860) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 132506789404901) (lf 8560226106682844512324) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403094675) (lf 100064886964278) (lf 10403094675) (lf 10403094675)) (node (lf 90067113590792198824411146) (lf 125358553464916) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7583965201) (lf 6493974572352735019030) (lf 7583965201) (lf 7583965201)) (lf 132507191877809)) (node (node (lf 88520954929289) (lf 92369177608216) (lf 88520954929289) (lf 88520954929289)) (node (lf 62125695672337) (lf 7305541231908302716936) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 7674638256163890004000) (lf 1794139) (lf 1794139)) (lf 3326223)) (node (node (lf 10805829787) (lf 123156577386536) (lf 10805829787) (lf 10805829787)) (node (lf 1564735) (lf 7231979435594699227144) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 7674638261661448142890) (lf 15369789603) (lf 15369789603)) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 1335431) (lf 1335431)) (node (lf 123705863954585) (lf 119858310889516) (lf 123705863954585) (lf 123705863954585)) (node (lf 4765294659) (lf 8191291192222633558024) (lf 4765294659) (lf 4765294659)) (node (lf 127558718603428) (lf 7453340386469849055280) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 647215) (lf 1138695) (lf 647215) (lf 647215)) (node (lf 26940786663461) (lf 131953610063926) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 8781623033578455236620) (lf 42336231399437) (lf 42336231399437)) (node (lf 129207851638955) (lf 8191327260602071187536) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (node (lf 24741897609229) (lf 123159932829786) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860996235410) (lf 7305766419586253045782) (lf 119860996235410) (lf 119860996235410)) (lf 16510632146)) (node (node (lf 87421711769747) (lf 6862945485923151052828) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187603) (lf 6125012661583527231496) (lf 3557187603) (lf 3557187603)) (node (lf 6510338139) (lf 8191291205416773091360) (lf 6510338139) (lf 6510338139)) (lf 3490077))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 11476967587) (lf 8855274923874838855732) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 7305577262904345001996) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 8781587024572645507120) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7600842271574581133446) (lf 810733703893778460) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288670217) (lf 126456320278586) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 7969714097152671875092) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422)) (node (node (lf 84023517546408279848181766) (lf 15033491552) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3288719403) (lf 131957099724906) (lf 3288719403) (lf 3288719403)) (node (lf 117112082825364) (lf 8191327228716233981974) (lf 117112082825364) (lf 117112082825364)) (lf 210014640521278)) (node (node (lf 18143888236565) (lf 116558702215196) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 6125057697579801018376) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690018385) (lf 7969849213937586257956) (lf 53332690018385) (lf 53332690018385)) (lf 3375405))) (node (node (node (lf 352267) (lf 3285391) (lf 352267) (lf 352267)) (node (lf 125905424130211) (lf 1026919677798563892) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047012361) (lf 7231844329804901122060) (lf 7047012361) (lf 7047012361)) (node (lf 9076870067985174806694) (lf 8191327250706466537534) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715081) (lf 94567328825388) (lf 10805715081) (lf 10805715081)) (node (lf 8560081976655523119240) (lf 131955086458956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 14966972619) (lf 7674737328758622568468) (lf 14966972619) (lf 14966972619)) (lf 62129856913457)) (node (node (lf 1677910025) (lf 1080992562758418538) (lf 1677910025) (lf 1677910025)) (node (lf 16040452267) (lf 1071953476190060592) (lf 16040452267) (lf 16040452267)) (node (lf 53332287348761) (lf 8560262112390119358490) (lf 53332287348761) (lf 53332287348761)) (lf 3260681)) (node (node (lf 87971467526284) (lf 98967321215016) (lf 87971467526284) (lf 87971467526284)) (node (lf 1531963) (lf 7305676339897124077576) (lf 1531963) (lf 1531963)) (node (lf 15101272225) (lf 8560145025396877279270) (lf 15101272225) (lf 15101272225)) (lf 3506491))) (node (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 88859811120682653817520134) (lf 125356405981236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 7305703363693911605260) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131957033582820) (lf 8781623064364780814404) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 14161240211) (lf 12214951990) (lf 14161240211) (lf 14161240211)) (node (lf 102816082665643) (lf 8855491114249139077204) (lf 102816082665643) (lf 102816082665643)) (node (lf 132506252353741) (lf 7969714098252183502870) (lf 132506252353741) (lf 132506252353741)) (lf 16174948529)) (node (node (lf 119307817394325) (lf 100065759117336) (lf 119307817394325) (lf 119307817394325)) (node (lf 97318524526761) (lf 8781280757807751200776) (lf 97318524526761) (lf 97318524526761)) (node (lf 1558297154224275530) (lf 7231979448788838760480) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162391)) (node (node (lf 10671579287) (lf 131952670539816) (lf 10671579287) (lf 10671579287)) (node (lf 516143) (lf 7969849198544423469064) (lf 516143) (lf 516143)) (node (lf 1053968771944571042) (lf 7305766430581369323562) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195211))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 14966841503) (lf 8486340038001930223660) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 8191237149027105013768) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 57731139018789) (lf 8560172049193664806954) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828891648401546) (lf 3441021) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 100617059377319) (lf 8633913996089433210934) (lf 100617059377319) (lf 100617059377319)) (node (lf 129206509478091) (lf 7969849200743446724620) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 8560226107782356140102) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 1035940073810214988) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816082649251) (lf 14630469718) (lf 102816082649251) (lf 102816082649251)) (node (lf 1008921229322190992) (lf 6494019608349008805910) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 958515)) (node (node (lf 972865490711134356) (lf 1008889885857857560) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 132503030833297) (lf 5903633718300100444168) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 8560145022098342395936) (lf 122610245066955) (lf 122610245066955)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3473755) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 131952938975276) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5704884293) (lf 8560289124092278980616) (lf 5704884293) (lf 5704884293)) (node (lf 61029942616135) (lf 8781505959779352690736) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 819738704393715736) (lf 1433745) (lf 1433745)) (node (lf 26940786663433) (lf 8486457139288823463994) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495237412451287052) (lf 7010456383720266088468) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071985919098699946) (lf 8781650096957661364312) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 810733705035423890) (lf 131950724382806) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1351106279510409228) (lf 8486529217773582450784) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 12544308436063486623812) (lf 7305793441184017317910) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 974951)) (node (node (lf 120409073885339) (lf 8412526031313100505116) (lf 120409073885339) (lf 120409073885339)) (node (lf 3557072917) (lf 7453178234893030866952) (lf 3557072917) (lf 3557072917)) (node (lf 6376054815) (lf 8781623044573571514400) (lf 6376054815) (lf 6376054815)) (lf 3162407))) (node (node (node (lf 2751602697) (lf 3539301) (lf 2751602697) (lf 2751602697)) (node (lf 1017906985415508131) (lf 8486421107193269551156) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 126457663250566) (lf 8559955859918876213260) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407143526567) (lf 7305793463174249873470) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 1053928084040663068) (lf 5435957261) (lf 5435957261)) (node (lf 92919941079177) (lf 8486457149184428113996) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302214727) (lf 7305676346494193844244) (lf 5302214727) (lf 5302214727)) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 1080989264223535204) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243499) (lf 936825696159399948) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 7010483408616565243930) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 1279039888305635340) (lf 119857237147676) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 135252682399910) (lf 8560027915313891016712) (lf 135252682399910) (lf 135252682399910)) (node (lf 1585320401457315872) (lf 8191327236412815376420) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178801))) (node (node (node (lf 1663115) (lf 3441009) (lf 1663115) (lf 1663115)) (node (lf 125905692598437) (lf 8412697181293080428596) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973254153) (lf 7305649320498383061004) (lf 5973254153) (lf 5973254153)) (node (lf 7584161895) (lf 7969885260326791331908) (lf 7584161895) (lf 7584161895))) (node (node (lf 14027202705) (lf 1026919680147488820) (lf 14027202705) (lf 14027202705)) (node (lf 32438747504683) (lf 119860995244116) (lf 32438747504683) (lf 32438747504683)) (node (lf 8781650092566125297862) (lf 8781587009179482718228) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1657386792661942320)) (node (node (lf 5972893717) (lf 16107044875) (lf 5972893717) (lf 5972893717)) (node (lf 1450033) (lf 1044949470611832912) (lf 1450033) (lf 1450033)) (node (lf 6510288921) (lf 7969741125347505913888) (lf 6510288921) (lf 6510288921)) (lf 3260685)) (node (node (lf 6375612447) (lf 8412670153098246389800) (lf 6375612447) (lf 6375612447)) (node (lf 1414162721943142426) (lf 7231916385199915925512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181475939) (lf 8560181054193896308774) (lf 7181475939) (lf 7181475939)) (lf 3522881)))) (node (node (node (node (lf 548875) (lf 3375445) (lf 548875) (lf 548875)) (node (lf 2214830105) (lf 8412670155297269645356) (lf 2214830105) (lf 2214830105)) (node (lf 105015575691422) (lf 7969885227341442498568) (lf 105015575691422) (lf 105015575691422)) (node (lf 13134604253569890156580) (lf 8560181056392919564330) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 385041) (lf 3359103) (lf 385041) (lf 385041)) (node (lf 127005875298467) (lf 116560447045686) (lf 127005875298467) (lf 127005875298467)) (node (lf 1053955576194228362) (lf 8191246158425383026700) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1630363545429098538) (lf 8560289158177139441734) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 83418980732527781374738436) (lf 1008922873824018516) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8633859947400709554314) (lf 1053967664244621398) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728595) (lf 7231916392896497319958) (lf 1728595) (lf 1728595)) (lf 811091)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 7305586267904576503816) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122060489244874) (lf 8191237162221244547104) (lf 122060489244874) (lf 122060489244874)) (lf 3277083))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837687255184) (lf 8633895980591412068404) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 55531042086981) (lf 5903624713299868942348) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798918) (lf 7674737344151785357360) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695883) (lf 981868290710913048) (lf 1695883) (lf 1695883)) (node (lf 57727112241161) (lf 12482953274) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713566560397) (lf 6125039689778361270292) (lf 112713566560397) (lf 112713566560397)) (lf 7584211047)) (node (node (lf 954862087519273109) (lf 1026940571136852058) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 97318390243469) (lf 128657893703776) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486509076) (lf 7674737329858134196246) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 7986667575)) (node (node (lf 120409073868947) (lf 8264979100320919928860) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148048020) (lf 7010483398720960593928) (lf 12148048020) (lf 12148048020)) (node (lf 123160269373646) (lf 7010528450110397169700) (lf 123160269373646) (lf 123160269373646)) (lf 3309863))) (node (node (node (lf 756688309946753158) (lf 3457383) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 55528894308389) (lf 8412670159695316156468) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047012421) (lf 7453160222693544607756) (lf 7047012421) (lf 7047012421)) (node (lf 131407143297191) (lf 7969885257028256448574) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288604689) (lf 92368305569832) (lf 3288604689) (lf 3288604689)) (node (lf 128104447402121) (lf 13690912844) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449731143) (lf 7305703368091958116372) (lf 7449731143) (lf 7449731143)) (lf 1080995317913796782)) (node (node (lf 819742003801809030) (lf 15301959780) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7449600047) (lf 882798993305272362) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 7010555466210603302938) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260675)) (node (node (lf 88521223397517) (lf 8486529180390187106332) (lf 88521223397517) (lf 88521223397517)) (node (lf 450613) (lf 7231871349203642138632) (lf 450613) (lf 450613)) (node (lf 15101321433) (lf 7305676356389798494246) (lf 15101321433) (lf 15101321433)) (lf 3424565))) (node (node (node (lf 42333143932933) (lf 3391859) (lf 42333143932933) (lf 42333143932933)) (node (lf 1026915284316102818) (lf 8412724202890844700724) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7047094281) (lf 6494019602851450667020) (lf 7047094281) (lf 7047094281)) (node (lf 62129454227497) (lf 8560199085085080240196) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1812111379) (lf 12080021515) (lf 1812111379) (lf 1812111379)) (node (lf 58827831877675) (lf 123159530176596) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965261) (lf 8781695095570539806740) (lf 7583965261) (lf 7583965261)) (lf 132507192074417)) (node (node (lf 88520954929301) (lf 85772107743256) (lf 88520954929301) (lf 88520954929301)) (node (lf 26941055115281) (lf 5534653800828964536328) (lf 26941055115281) (lf 26941055115281)) (node (lf 14564360344) (lf 7010555469509138186272) (lf 14564360344) (lf 14564360344)) (lf 3244303)) (node (node (lf 4228112407) (lf 11274993704) (lf 4228112407) (lf 4228112407)) (node (lf 104466155389082) (lf 7969786148149640167432) (lf 104466155389082) (lf 104466155389082)) (node (lf 7181459491) (lf 7010555475006696325162) (lf 7181459491) (lf 7181459491)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 116559775957036) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228259873) (lf 7674755336560062316552) (lf 4228259873) (lf 4228259873)) (node (lf 125909316706469) (lf 8781623050071129653290) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385031) (lf 3473791) (lf 385031) (lf 385031)) (node (lf 8486322024707362447494) (lf 125356540198966) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679437) (lf 8781587004781436207116) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 8191327257303536304202) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 117108257235091) (lf 1053958870097805396) (lf 117108257235091) (lf 117108257235091)) (node (lf 1417261) (lf 15704342614) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 8560081966206000955414) (lf 14698586323) (lf 14698586323)) (lf 2023651)) (node (node (lf 85231410240267290920763402) (lf 126454038577176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3691421747) (lf 8191029983444245594120) (lf 3691421747) (lf 3691421747)) (node (lf 999919527894007962) (lf 8191246169420499304480) (lf 999919527894007962) (lf 999919527894007962)) (lf 3391773))) (node (node (node (lf 188423) (lf 3440993) (lf 188423) (lf 188423)) (node (lf 2886000675) (lf 8412553066105004310580) (lf 2886000675) (lf 2886000675)) (node (lf 15302557893) (lf 6493920523659648335884) (lf 15302557893) (lf 15302557893)) (node (lf 128108608643271) (lf 8781560002974881234992) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433759) (lf 1035911486239457304) (lf 1433759) (lf 1433759)) (node (lf 2751766537) (lf 8634085135074296856634) (lf 2751766537) (lf 2751766537)) (node (lf 114362968260748) (lf 7231844334202947633172) (lf 114362968260748) (lf 114362968260748)) (lf 61030076833839)) (node (node (lf 84022336846697872777953286) (lf 1026943869671735392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 95119165653132) (lf 131956697071716) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307415701) (lf 7674755344256643710998) (lf 119311307415701) (lf 119311307415701)) (lf 7449862207)) (node (node (lf 8043618171440365453450) (lf 112160655638556) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228309015) (lf 7969714090555602108424) (lf 4228309015) (lf 4228309015)) (node (lf 123160269275294) (lf 7305703376888051138596) (lf 123160269275294) (lf 123160269275294)) (lf 3260715))) (node (node (node (lf 1138699) (lf 3457387) (lf 1138699) (lf 1138699)) (node (lf 88253503491431971867082756) (lf 116560312827956) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436399625) (lf 7305604284502109274124) (lf 5436399625) (lf 5436399625)) (node (lf 8781695141208057757862) (lf 7969903271426765963326) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10805715085) (lf 11275395112) (lf 10805715085) (lf 10805715085)) (node (lf 128104984289417) (lf 125358016593996) (lf 128104984289417) (lf 128104984289417)) (node (lf 14966989007) (lf 8781442893991406600212) (lf 14966989007) (lf 14966989007)) (lf 1076488969238724782)) (node (node (lf 1677910037) (lf 15436144742) (lf 1677910037) (lf 1677910037)) (node (lf 16040468655) (lf 936845487368699952) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 8191210137324945391642) (lf 5973401685) (lf 5973401685)) (lf 3383707)) (node (node (lf 87971467575444) (lf 131951865233436) (lf 87971467575444) (lf 87971467575444)) (node (lf 434201) (lf 8781397851398063046664) (lf 434201) (lf 434201)) (node (lf 15101321377) (lf 8781442903887011250214) (lf 15101321377) (lf 15101321377)) (lf 3359035))) (node (node (node (lf 81000834017446539126980612) (lf 3539315) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 8486529193584326639668) (lf 1368103) (lf 1368103)) (node (lf 12101532535098593280008) (lf 8781415867995595816972) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 128108608659625) (lf 8781587035567761784900) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161191059) (lf 12214255623) (lf 14161191059) (lf 14161191059)) (node (lf 90068884478223274941366282) (lf 8634112170965712289876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 7010483406417541988374) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 16175145169)) (node (node (lf 119307817394327) (lf 94568200896536) (lf 119307817394327) (lf 119307817394327)) (node (lf 7583703081) (lf 7453115184498247565320) (lf 7583703081) (lf 7583703081)) (node (lf 52232909905995) (lf 7969786161343779700768) (lf 52232909905995) (lf 52232909905995)) (lf 3178773)) (node (node (lf 10805829783) (lf 125355600674856) (lf 10805829783) (lf 10805829783)) (node (lf 4228341815) (lf 7305766411889671651336) (lf 4228341815) (lf 4228341815)) (node (lf 15772475619) (lf 7969786166841337839658) (lf 15772475619) (lf 15772475619)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 1204363) (lf 1204363)) (node (lf 88521223381137) (lf 123156845821996) (lf 88521223381137) (lf 88521223381137)) (node (lf 5033730115) (lf 8560226073697495678984) (lf 5033730115) (lf 5033730115)) (node (lf 1044961022799544484) (lf 7674701315354766327856) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81605370723245044590002182) (lf 702645113813434392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 2751782949) (lf 112162668904506) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 8781695091172493295628) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857656139978) (lf 8560262142076933308496) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 99516339658901) (lf 14228217940) (lf 99516339658901) (lf 99516339658901)) (node (lf 26941055082509) (lf 125358956118106) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 7674701301061115166742) (lf 1744981) (lf 1744981)) (lf 958565)) (node (node (lf 102815008792731) (lf 8264898035527627112476) (lf 102815008792731) (lf 102815008792731)) (node (lf 3959873587) (lf 6272586614173472079880) (lf 3959873587) (lf 3959873587)) (node (lf 6510338135) (lf 8560226086891635212320) (lf 6510338135) (lf 6510338135)) (lf 3522845))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 15235063971) (lf 102266661453876) (lf 15235063971) (lf 15235063971)) (node (lf 6912860231) (lf 7453151215494289850380) (lf 6912860231) (lf 6912860231)) (node (lf 131407277777063) (lf 8191327243009885143088) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1187857) (lf 954848891969896476) (lf 1187857) (lf 1187857)) (node (lf 7046832169) (lf 128655343566906) (lf 7046832169) (lf 7046832169)) (node (lf 5436465227) (lf 8191075026037589147668) (lf 5436465227) (lf 5436465227)) (lf 132507192090855)) (node (node (lf 84023517546408279781031942) (lf 15033171979) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288719399) (lf 666609718516678668) (lf 3288719399) (lf 3288719399)) (node (lf 118761551593620) (lf 8560262110191096102934) (lf 118761551593620) (lf 118761551593620)) (lf 210014103650366)) (node (node (lf 18143888236557) (lf 1026906483659030556) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322663) (lf 6272631650169745866760) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690018337) (lf 8781505953182282924068) (lf 53332690018337) (lf 53332690018337)) (lf 3391789))) (node (node (node (lf 614411) (lf 3309935) (lf 614411) (lf 614411)) (node (lf 99517413499043) (lf 1053941275965440052) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352517) (lf 7305631306099873546252) (lf 5973352517) (lf 5973352517)) (node (lf 1908841) (lf 8560262132181328658494) (lf 1908841) (lf 1908841))) (node (node (lf 11879456905) (lf 11543830572) (lf 11879456905) (lf 11879456905)) (node (lf 1044928033423917192) (lf 1053958868151484500) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16040714443) (lf 8191246162823429537812) (lf 16040714443) (lf 16040714443)) (lf 62129856716849)) (node (node (lf 48929945346057) (lf 15704342535) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226791) (lf 972881980969123902) (lf 12819226791) (lf 12819226791)) (node (lf 5973401625) (lf 7010501426313609642016) (lf 5973401625) (lf 5973401625)) (lf 3293449)) (node (node (lf 1302559) (lf 100066832859176) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 7453250292487068925960) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101206689) (lf 8781505954281794551846) (lf 15101206689) (lf 15101206689)) (lf 3522875))) (node (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 88859811120685952419553286) (lf 8855473082258443518004) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 7674638245168773726220) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1080992019110461608) (lf 8781695121958818873412) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 945840594210685075) (lf 102263910219834) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085556881) (lf 8191075027137100775446) (lf 123709085556881) (lf 123709085556881)) (lf 1085498367650955440)) (node (node (lf 119307280490633) (lf 102264782405656) (lf 119307280490633) (lf 119307280490633)) (node (lf 132503030849709) (lf 5534689829625983565832) (lf 132503030849709) (lf 132503030849709)) (node (lf 1558297154224275482) (lf 7305766425083811184672) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211543)) (node (node (lf 12819095707) (lf 8264952087519248678956) (lf 12819095707) (lf 12819095707)) (node (lf 516127) (lf 8560145008904202862600) (lf 516127) (lf 516127)) (node (lf 1876069) (lf 7969849217236121141290) (lf 1876069) (lf 1876069)) (lf 3244363))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 286725) (lf 286725)) (node (lf 8191210140627843104918) (lf 8633913990591875072044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015844192430) (lf 8560172030501967134728) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134604255219359170628) (lf 8781532978078582079530) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 7527046286980976582794) (lf 3473789) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 127005338443943) (lf 102266795671606) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314784459) (lf 8560145011103226118156) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076801099) (lf 8191327255104513048646) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 46732801155093) (lf 13691314252) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167055019) (lf 1026943867054456918) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080978823360118928) (lf 7305676347593705472022) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 974947)) (node (node (lf 972861642219094152) (lf 10201251864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 132503030800529) (lf 6272568599774962565128) (lf 132503030800529) (lf 132503030800529)) (node (lf 122610245066907) (lf 8781505950983259668512) (lf 122610245066907) (lf 122610245066907)) (lf 3162395))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 1008894837821505688) (lf 7822239241346715402292) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6778626117) (lf 8781650052977196253192) (lf 6778626117) (lf 6778626117)) (node (lf 61029942616103) (lf 7305793455477668479024) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 837753102903230488) (lf 1695889) (lf 1695889)) (node (lf 57727649128487) (lf 8634031091878768312378) (lf 57727649128487) (lf 57727649128487)) (node (lf 1495239061920055308) (lf 7305604288900155785236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1957999) (lf 8781695132953935151192) (lf 1957999) (lf 1957999))) (node (node (lf 954848893111279762) (lf 1106006) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 97318390292645) (lf 8634103170363527299168) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308436063486623764) (lf 7453367393773962166294) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 974935)) (node (node (lf 102815008776339) (lf 8633886960198017777692) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363716796102272647188) (lf 7969687068957837836296) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 105784551419033653416149022) (lf 8781650066171335786528) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211559))) (node (node (node (lf 2751668233) (lf 3359079) (lf 2751668233) (lf 2751668233)) (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 15436669062) (lf 8781316788803793485836) (lf 15436669062) (lf 15436669062)) (node (lf 127008828350631) (lf 7674728344649111994430) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 2214731785) (lf 10470088732) (lf 2214731785) (lf 2214731785)) (node (lf 128104447402149) (lf 8634031101774372962380) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989323) (lf 8781415872393642328084) (lf 6375989323) (lf 6375989323)) (lf 131407411994831)) (node (node (lf 6715326495144419672198) (lf 15301640199) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7449468971) (lf 999876090942701580) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 7305631313796454940698) (lf 65426780905495) (lf 65426780905495)) (lf 3195139)) (node (node (lf 1279038238836817932) (lf 8412724189696705167388) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 135252682399894) (lf 6272640657369000624136) (lf 135252682399894) (lf 135252682399894)) (node (lf 1585320401457250336) (lf 8781623046772594769956) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211569))) (node (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 125906229469349) (lf 8486484157588052852788) (lf 125906229469349) (lf 125906229469349)) (node (lf 7046995977) (lf 7969732107153134878732) (lf 7046995977) (lf 7046995977)) (node (lf 62129454243881) (lf 8191246189211708604484) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7674638256168252833928) (lf 1053941277911760948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 58827026571307) (lf 8412724220483030745172) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712209) (lf 8191327227616722354196) (lf 1712209) (lf 1712209)) (lf 1657386792259289136)) (node (node (lf 2214797321) (lf 16107266160) (lf 2214797321) (lf 2214797321)) (node (lf 62125695688749) (lf 1044957167193227358) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709622493337) (lf 8191102054232423186464) (lf 123709622493337) (lf 123709622493337)) (lf 3293453)) (node (node (lf 2080595991) (lf 8634031081983163662376) (lf 2080595991) (lf 2080595991)) (node (lf 105015911211163) (lf 7305703361494888349704) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806307) (lf 8781559997477323096102) (lf 6778806307) (lf 6778806307)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3391829) (lf 286739) (lf 286739)) (node (lf 53328528777241) (lf 8486457131592242069548) (lf 53328528777241) (lf 53328528777241)) (node (lf 860289795624386718) (lf 8191246156226359771144) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13134604255219358924836) (lf 8781541985277836836906) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (node (lf 127005875364007) (lf 12214517814) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058124478226456714) (lf 8560181039900245147660) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1630363545428901930) (lf 8781650087062056714310) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 83418980840616371656237060) (lf 1026937272333533268) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8633913991695816810634) (lf 15301640278) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5839167571) (lf 7305703369191469744150) (lf 5839167571) (lf 5839167571)) (lf 811059)) (node (node (lf 50029859676187) (lf 8412724187497681911832) (lf 50029859676187) (lf 50029859676187)) (node (lf 1080961229026328720) (lf 7453160220494521352200) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122060489244826) (lf 8781532972581023940640) (lf 122060489244826) (lf 122060489244826)) (lf 3293467))) (node (node (node (lf 2483134469) (lf 3342687) (lf 2483134469) (lf 2483134469)) (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 6051198665889813790732) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 7969885249331675054128) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1302663) (lf 981868290979348504) (lf 1302663) (lf 1302663)) (node (lf 3288670245) (lf 8634058113476532584506) (lf 3288670245) (lf 3288670245)) (node (lf 114912724033677) (lf 6272613642368306118676) (lf 114912724033677) (lf 114912724033677)) (lf 7584211023)) (node (node (lf 1237015) (lf 1035947770391609434) (lf 1237015) (lf 1237015)) (node (lf 792728653582860428) (lf 131956428636256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 7969885235038023893014) (lf 119311307530437) (lf 119311307530437)) (lf 16577781943)) (node (node (lf 6862900449933387776138) (lf 8412553052910864777244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12148048020) (lf 7231844327605877866504) (lf 12148048020) (lf 12148048020)) (node (lf 1008928926708908190) (lf 7305676355290286866468) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326247))) (node (node (node (lf 83572548509830) (lf 3359083) (lf 83572548509830) (lf 83572548509830)) (node (lf 55528894341157) (lf 8486457135990288580660) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294601) (lf 7674521151578461880332) (lf 4765294601) (lf 4765294601)) (node (lf 135805189808295) (lf 8191246185913173721150) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436088337) (lf 1035920282332479528) (lf 5436088337) (lf 5436088337)) (node (lf 97318121808009) (lf 8634058123372137234508) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449862223) (lf 7674638249566820237332) (lf 7449862223) (lf 7449862223)) (lf 8855513644349823500462)) (node (node (lf 819742003734659206) (lf 1053968765970890854) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11879702699) (lf 891806192560029738) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 8560081968405024210970) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293443)) (node (node (lf 86322065875085) (lf 125354795368476) (lf 86322065875085) (lf 86322065875085)) (node (lf 450601) (lf 7453232278088559411208) (lf 450601) (lf 450601)) (node (lf 123710025179297) (lf 8781415882289246978086) (lf 123710025179297) (lf 123710025179297)) (lf 3506485))) (node (node (node (lf 42334217805837) (lf 3424627) (lf 42334217805837) (lf 42334217805837)) (node (lf 1026919682362613922) (lf 8486511179185817124916) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 7047159817) (lf 7010528436916257636364) (lf 7047159817) (lf 7047159817)) (node (lf 7047258153) (lf 7969930296323065118788) (lf 7047258153) (lf 7047258153))) (node (node (lf 1812127763) (lf 12080734260) (lf 1812127763) (lf 1812127763)) (node (lf 58827831894059) (lf 8486529211176512684116) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 7010456384819777716246) (lf 62128917192781) (lf 62128917192781)) (lf 16175194321)) (node (node (lf 84122774184073) (lf 6862945483724127797272) (lf 84122774184073) (lf 84122774184073)) (node (lf 62125695672361) (lf 5682227753418909384712) (lf 62125695672361) (lf 62125695672361)) (node (lf 15034163352) (lf 7231916398394055458848) (lf 15034163352) (lf 15034163352)) (lf 3260687)) (node (node (lf 6375596055) (lf 8486484150990983086120) (lf 6375596055) (lf 6375596055)) (node (lf 12550750362) (lf 8191147077034557440008) (lf 12550750362) (lf 12550750362)) (node (lf 15504023779) (lf 7231916403891613597738) (lf 15504023779) (lf 15504023779)) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1138823) (lf 1138823)) (node (lf 88521357631641) (lf 981879282807259180) (lf 88521357631641) (lf 88521357631641)) (node (lf 401441) (lf 8191264170624869285896) (lf 401441) (lf 401441)) (node (lf 128108474179749) (lf 8781695107665167712298) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 126456051843126) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8191327223218675843084) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 8560262138778398425162) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 99516339626131) (lf 1080980467862077524) (lf 99516339626131) (lf 99516339626131)) (node (lf 26941055131685) (lf 16107044950) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 8781442895090918227990) (lf 14295916691) (lf 14295916691)) (lf 2023635)) (node (node (lf 85232590831888008332066826) (lf 128653061865496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959857203) (lf 8559964864919107715080) (lf 3959857203) (lf 3959857203)) (node (lf 1826911) (lf 8781541979780278698016) (lf 1826911) (lf 1826911)) (lf 3440925))) (node (node (node (lf 319495) (lf 3490145) (lf 319495) (lf 319495)) (node (lf 6644129827) (lf 8486340042399976734772) (lf 6644129827) (lf 6644129827)) (node (lf 125358554316997) (lf 7010429357724455305228) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108608643239) (lf 7969930285327948841008) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (node (lf 7046766629) (lf 123157785346106) (lf 7046766629) (lf 7046766629)) (node (lf 112713499443340) (lf 7305631310497920057364) (lf 112713499443340) (lf 112713499443340)) (lf 7449960527)) (node (node (lf 84023517438318590189256710) (lf 1035951068926492768) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96768634421388) (lf 128658296356966) (lf 96768634421388) (lf 96768634421388)) (node (lf 118761551708356) (lf 8560226081394077073430) (lf 118761551708356) (lf 118761551708356)) (lf 210014640652382)) (node (node (lf 8043618172539877081226) (lf 8412670146501176623132) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3691307031) (lf 8191075019440519381000) (lf 3691307031) (lf 3691307031)) (node (lf 122610177917086) (lf 7969786163542802956324) (lf 122610177917086) (lf 122610177917086)) (lf 3309867))) (node (node (node (lf 106507) (lf 3506539) (lf 106507) (lf 106507)) (node (lf 95119098552483) (lf 981883680853770292) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159879) (lf 6272613637970259607564) (lf 7047159879) (lf 7047159879)) (node (lf 9076843046387410583718) (lf 7969930293024530235454) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 11879456909) (lf 11274616843) (lf 11879456909) (lf 11879456909)) (node (lf 792726454291169416) (lf 126457528238156) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040730831) (lf 8781505944386189901844) (lf 16040730831) (lf 16040730831)) (lf 1974385)) (node (node (lf 18143619768329) (lf 15435874315) (lf 18143619768329) (lf 18143619768329)) (node (lf 11745452199) (lf 999895882152001584) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603545) (lf 8560145018799807512602) (lf 48934106603545) (lf 48934106603545)) (lf 3178761)) (node (node (lf 87971467575436) (lf 8633850937998068514856) (lf 87971467575436) (lf 87971467575436)) (node (lf 335897) (lf 6494019600652427411464) (lf 335897) (lf 335897)) (node (lf 15101272273) (lf 7305766428382346068006) (lf 15101272273) (lf 15101272273)) (lf 3391803))) (node (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 88858040197222780681601030) (lf 8634103146174271488052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 7010555458514021908492) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 8191327254005001420868) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403111059) (lf 12214919222) (lf 10403111059) (lf 10403111059)) (node (lf 90068884532267569981440010) (lf 8855473099850629562452) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 7305631311597431685142) (lf 123709085573325) (lf 123709085573325)) (lf 16175145137)) (node (node (lf 119307280507017) (lf 98966247473176) (lf 119307280507017) (lf 119307280507017)) (node (lf 62125695639569) (lf 7969624018563054534664) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232909840411) (lf 8191147090228696973344) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 12819112095) (lf 126455112319016) (lf 12819112095) (lf 12819112095)) (node (lf 516155) (lf 7453340364479616499720) (lf 516155) (lf 516155)) (node (lf 15504007331) (lf 8560081977201117233194) (lf 15504007331) (lf 15504007331)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 1335435) (lf 1335435)) (node (lf 123705863938201) (lf 125355869110316) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 8191327221019652587528) (lf 5033746499) (lf 5033746499)) (node (lf 125909249589412) (lf 7969849220534656024624) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1187979) (lf 702645114081869848) (lf 1187979) (lf 1187979)) (node (lf 22542605918217) (lf 954865381355978810) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104516) (lf 5903633724897170210836) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857656139946) (lf 8781623070961850581072) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 117108525703317) (lf 123154362794070) (lf 117108525703317) (lf 117108525703317)) (node (lf 1351106279510458404) (lf 126458467762266) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48933972369477) (lf 7969849206241004863510) (lf 48933972369477) (lf 48933972369477)) (lf 958549)) (node (node (lf 120407194837147) (lf 92369446043676) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 7010456377123196321800) (lf 1482805) (lf 1482805)) (node (lf 6376087639) (lf 8781587015776552484896) (lf 6376087639) (lf 6376087639)) (lf 3211553))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 11476983971) (lf 7822338320538517733428) (lf 11476983971) (lf 11476983971)) (node (lf 6912925767) (lf 7674512144379207122956) (lf 6912925767) (lf 6912925767)) (node (lf 135805324288199) (lf 8560262124484747264048) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1140957193) (lf 1008892087498440732) (lf 1140957193) (lf 1140957193)) (node (lf 57727649128457) (lf 131953878499386) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 8560009907512451268628) (lf 5436465223) (lf 5436465223)) (lf 132507192090831)) (node (node (lf 87421443301523) (lf 15033524320) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 720652914045222924) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721031) (lf 8781623039076013375510) (lf 52232775721031) (lf 52232775721031)) (lf 1974497)) (node (node (lf 15944730714125) (lf 10469687324) (lf 15944730714125) (lf 15944730714125)) (node (lf 135802505322647) (lf 6493992579054663139336) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332689952801) (lf 8191246171619522560036) (lf 53332689952801) (lf 53332689952801)) (lf 3440941))) (node (node (node (lf 1155211) (lf 3342703) (lf 1155211) (lf 1155211)) (node (lf 125905692565667) (lf 1080962874132316212) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094341) (lf 7674566187574735667212) (lf 7047094341) (lf 7047094341)) (node (lf 62129454243941) (lf 8781623061066245931070) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940553) (lf 11543863340) (lf 14026940553) (lf 14026940553)) (node (lf 1044931881915957384) (lf 1080980466318360660) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14966972615) (lf 8781541973183208931348) (lf 14966972615) (lf 14966972615)) (lf 62129454063665)) (node (node (lf 5972893719) (lf 15704580202) (lf 5972893719) (lf 5972893719)) (node (lf 16040452263) (lf 999903578733396030) (lf 16040452263) (lf 16040452263)) (node (lf 6510288981) (lf 7969732118148251156512) (lf 6510288981) (lf 6510288981)) (lf 3178765)) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 8191120055436793167880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1013431976446263456) (lf 7453376409769309945894) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3350935))) (node (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 126455917625396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 7969786150348663422988) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 128108541542568) (lf 8781560015069509140550) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 1220629) (lf 981886982677020730) (lf 1220629) (lf 1220629)) (node (lf 102815948431523) (lf 131955623329876) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178579089) (lf 8560009908611962896406) (lf 132505178579089) (lf 132505178579089)) (lf 974965)) (node (node (lf 119307817394313) (lf 112160387203096) (lf 119307817394313) (lf 119307817394313)) (node (lf 132503030849705) (lf 5903624711100845686792) (lf 132503030849705) (lf 132503030849705)) (node (lf 1558297154224209946) (lf 7674701306558673305632) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227927)) (node (node (lf 14966579355) (lf 8486313016404165951532) (lf 14966579355) (lf 14966579355)) (node (lf 4228341815) (lf 7305793433487435923464) (lf 4228341815) (lf 4228341815)) (node (lf 57731139264581) (lf 8560145027595900534826) (lf 57731139264581) (lf 57731139264581)) (lf 3260747))))) (node (node (node (node (node (lf 155659) (lf 3490125) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 102266124582956) (lf 1318945) (lf 1318945)) (node (lf 105015844192414) (lf 7453376393276635529224) (lf 105015844192414) (lf 105015844192414)) (node (lf 13134604255219359170596) (lf 7674737340853250474026) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 918828892453707914) (lf 3506557) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 127005875314855) (lf 112162400469046) (lf 127005875314855) (lf 127005875314855)) (node (lf 129207314800843) (lf 7674737324360576057356) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 8560262136579375169606) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 29139004465157) (lf 13691347020) (lf 29139004465157) (lf 29139004465157)) (node (lf 129205167022243) (lf 15033172054) (lf 129205167022243) (lf 129205167022243)) (node (lf 1080987069898670224) (lf 8781415873493153955862) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 974931)) (node (node (lf 972865490711134344) (lf 8265123213309972791320) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 797232803100295312) (lf 7010438362724686807048) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610245001371) (lf 7674728328156437577760) (lf 122610245001371) (lf 122610245001371)) (lf 3195163))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505680) (lf 8264961099116549947444) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6778691653) (lf 5534689831825006821388) (lf 6778691653) (lf 6778691653)) (node (lf 57731273252903) (lf 7674728336952530599984) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 954846692946640920) (lf 1302667) (lf 1302667)) (node (lf 2751782921) (lf 8855392020763685584954) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082885) (lf 7674539170375017906196) (lf 114912724082885) (lf 114912724082885)) (lf 62129856929895)) (node (node (lf 954862087250813074) (lf 1138774) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 97318390292621) (lf 125359358771296) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974708232082422267924) (lf 7674728322658879438870) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 974903)) (node (node (lf 120407194820755) (lf 98966515908636) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482916) (lf 8781343808202534502408) (lf 1482916) (lf 1482916)) (node (lf 123710025195727) (lf 6494001601647080685604) (lf 123710025195727) (lf 123710025195727)) (lf 3227943))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140078370853) (lf 8043735278220454035508) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436399685) (lf 6493929530858903093260) (lf 5436399685) (lf 5436399685)) (node (lf 135805726941383) (lf 7969876249829001691198) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288473609) (lf 10470121500) (lf 3288473609) (lf 3288473609)) (node (lf 97318121824393) (lf 8855392030659290234956) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731147) (lf 7010555462912068419604) (lf 7449731147) (lf 7449731147)) (lf 131407411994799)) (node (node (lf 711652314142883974) (lf 15301927012) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228243495) (lf 1044912087216488460) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 6494019610548032061466) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227907)) (node (node (lf 1279039888305586188) (lf 8634085118581622439964) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 135252212498582) (lf 6494001586253917896712) (lf 135252212498582) (lf 135252212498582)) (node (lf 1585320401054597152) (lf 8560289139485441769508) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3375413))) (node (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (node (lf 125906229502117) (lf 8634058110177997701172) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159889) (lf 8191093036038052151308) (lf 7047159889) (lf 7047159889)) (node (lf 7047274537) (lf 8560181070686570725444) (lf 7047274537) (lf 7047274537))) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (node (lf 32438613270563) (lf 8486511196778003169364) (lf 32438613270563) (lf 32438613270563)) (node (lf 7583965263) (lf 8560262109091584475156) (lf 7583965263) (lf 7583965263)) (lf 16175194345)) (node (node (lf 5972959257) (lf 6198808653873847435288) (lf 5972959257) (lf 5972959257)) (node (lf 7583703087) (lf 1071984262515638376) (lf 7583703087) (lf 7583703087)) (node (lf 15034163412) (lf 6494019613846566944800) (lf 15034163412) (lf 15034163412)) (lf 3162383)) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (node (lf 12752216234) (lf 7453277314084833198088) (lf 12752216234) (lf 12752216234)) (node (lf 7181492323) (lf 8191327237512327004198) (lf 7181492323) (lf 7181492323)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3424597) (lf 548883) (lf 548883)) (node (lf 6509830173) (lf 8634031084182186917932) (lf 6509830173) (lf 6509830173)) (node (lf 516145) (lf 8560181037701221892104) (lf 516145) (lf 516145)) (node (lf 128108474425541) (lf 8191327239711350259754) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 253963) (lf 3408255) (lf 253963) (lf 253963)) (node (lf 6715398561535624495238) (lf 119858981978166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173263995018) (lf 8781541968785162420236) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 1630361895557480490) (lf 8781695123058330501190) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 86321931657363) (lf 1026937272601968724) (lf 86321931657363) (lf 86321931657363)) (node (lf 8633913990596238000266) (lf 1080990361923141718) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6107603027) (lf 7674638250666331865110) (lf 6107603027) (lf 6107603027)) (lf 679987)) (node (node (lf 50031738724379) (lf 123155503644696) (lf 50031738724379) (lf 50031738724379)) (node (lf 1080961229026295952) (lf 7674521149379438624776) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 122060489179290) (lf 7674737335355692335136) (lf 122060489179290) (lf 122060489179290)) (lf 3326235))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 2617548835) (lf 7822257255745224917044) (lf 2617548835) (lf 2617548835)) (node (lf 14228750533) (lf 6124985642184786214924) (lf 14228750533) (lf 14228750533)) (node (lf 108203214782563847118569510) (lf 8560181059691454447664) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433735) (lf 1008889888475185176) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 119859250413626) (lf 26940786647049) (lf 26940786647049)) (node (lf 114362968260804) (lf 6493974571253223391252) (lf 114362968260804) (lf 114362968260804)) (lf 7584210991)) (node (node (lf 30238247673875) (lf 14630838362) (lf 30238247673875) (lf 30238247673875)) (node (lf 96768634470564) (lf 126459138850916) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311307530389) (lf 8191246163922941165590) (lf 119311307530389) (lf 119311307530389)) (lf 16577773750)) (node (node (lf 8043492070650799079562) (lf 8633913981795782049820) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1499191) (lf 7305631303900850290696) (lf 1499191) (lf 1499191)) (node (lf 123160269373598) (lf 7969759141945038684196) (lf 123160269373598) (lf 123160269373598)) (lf 3195179))) (node (node (node (lf 92368641532038) (lf 3391851) (lf 92368641532038) (lf 92368641532038)) (node (lf 55528357404677) (lf 8634031088580233429044) (lf 55528357404677) (lf 55528357404677)) (node (lf 5973352519) (lf 6272586616372495335436) (lf 5973352519) (lf 5973352519)) (node (lf 9076870068535266394310) (lf 8560181067388035842110) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5436219409) (lf 1035920282600914984) (lf 5436219409) (lf 5436219409)) (node (lf 128104984289445) (lf 119860458373196) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027448523) (lf 7969786154746709934100) (lf 14027448523) (lf 14027448523)) (lf 1080995317913600174)) (node (node (lf 1253401) (lf 1080990363735162982) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 999892583617118250) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 8781442897289941483546) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 88521223348365) (lf 126454307012636) (lf 88521223348365) (lf 88521223348365)) (node (lf 450585) (lf 8191102041038283653128) (lf 450585) (lf 450585)) (node (lf 15101321425) (lf 7010555472807673069606) (lf 15101321425) (lf 15101321425)) (lf 3522869))) (node (node (node (lf 80999653353768227677749252) (lf 3473779) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1026919682631049378) (lf 8634085131775761973300) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12101532535098593296452) (lf 7305676342096147333132) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7584161833) (lf 8191291225207982391364) (lf 7584161833) (lf 7584161833))) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 58827831861283) (lf 8634103163766457532500) (lf 58827831861283) (lf 58827831861283)) (node (lf 7584096337) (lf 8191048005539336503318) (lf 7584096337) (lf 7584096337)) (lf 16175194289)) (node (node (lf 119307280507029) (lf 8264898033328603856920) (lf 119307280507029) (lf 119307280507029)) (node (lf 7583703085) (lf 7010393326728413020168) (lf 7583703085) (lf 7583703085)) (node (lf 123159866671256) (lf 7305703374689027883040) (lf 123159866671256) (lf 123159866671256)) (lf 3293455)) (node (node (lf 6375858207) (lf 119858042454056) (lf 6375858207) (lf 6375858207)) (node (lf 104466155389082) (lf 8560081958509419560968) (lf 104466155389082) (lf 104466155389082)) (node (lf 15772459235) (lf 7305703380186586021930) (lf 15772459235) (lf 15772459235)) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 123705863954589) (lf 11543429164) (lf 123705863954589) (lf 123705863954589)) (node (lf 175926021586976) (lf 7969930263337716285448) (lf 175926021586976) (lf 175926021586976)) (node (lf 127558718603460) (lf 7305766433879904206896) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (node (lf 1384489) (lf 128655075131446) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 8560262104693537964044) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411765419) (lf 8781623067663315697738) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (node (lf 26941055131661) (lf 8412724223781565628506) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 7231979443291280621590) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 85232590957989897410068490) (lf 131951596797976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557187619) (lf 6051225685288554807304) (lf 3557187619) (lf 3557187619)) (node (lf 53332690034775) (lf 7969930276531855818784) (lf 53332690034775) (lf 53332690034775)) (lf 3473693))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 11208532131) (lf 8633913994989921583156) (lf 11208532131) (lf 11208532131)) (node (lf 125358554316997) (lf 7231790286609372577804) (lf 125358554316997) (lf 125358554316997)) (node (lf 135805726957799) (lf 8560226095687728234544) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695919) (lf 10201686040) (lf 1695919) (lf 1695919)) (node (lf 57727112224777) (lf 125356808634426) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362968211596) (lf 7674566191972782178324) (lf 114362968211596) (lf 114362968211596)) (lf 7449960495)) (node (node (lf 84023517546404981246148614) (lf 15033171975) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (node (lf 118761551708308) (lf 8781587010278994346006) (lf 118761551708308) (lf 118761551708308)) (lf 210014640652350)) (node (node (lf 1286173) (lf 8634031075386093895708) (lf 1286173) (lf 1286173)) (node (lf 34638307581975) (lf 8560009900915381501960) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 8560081973902582349860) (lf 1843297) (lf 1843297)) (lf 3326251))) (node (node (node (lf 221195) (lf 3539307) (lf 221195) (lf 221195)) (node (lf 99517145063587) (lf 1008905279020646452) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973270537) (lf 7010483400919983849484) (lf 5973270537) (lf 5973270537)) (node (lf 9076870068535266164902) (lf 8191291221909447508030) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940557) (lf 11275427880) (lf 14026940557) (lf 14026940557)) (node (lf 1044931881915957412) (lf 128656551526476) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893198023) (lf 7305793440084505690132) (lf 13893198023) (lf 13893198023)) (lf 62129856913489)) (node (node (lf 2214797335) (lf 15436177510) (lf 2214797335) (lf 2214797335)) (node (lf 12819226795) (lf 1044931878425788464) (lf 12819226795) (lf 12819226795)) (node (lf 6510288983) (lf 8191327230915257237530) (lf 6510288983) (lf 6510288983)) (lf 3227913)) (node (node (lf 86321998758028) (lf 94569274638376) (lf 86321998758028) (lf 86321998758028)) (node (lf 1405152774043533336) (lf 7010528434717234380808) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 123709622460577) (lf 7969849215037097885734) (lf 123709622460577) (lf 123709622460577)) (lf 3473723))) (node (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811084653856798556166) (lf 8855464075059188760628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979623499) (lf 7231916387398939181068) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789388457) (lf 8560262135479863541828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161207443) (lf 12214255627) (lf 14161207443) (lf 14161207443)) (node (lf 96218878664867) (lf 126458065109076) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178595533) (lf 7674566193072293806102) (lf 132505178595533) (lf 132505178595533)) (lf 132506789224625)) (node (node (lf 88520954912905) (lf 6863008534118911098904) (lf 88520954912905) (lf 88520954912905)) (node (lf 91882494582086001678942224) (lf 8190984947447971807240) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 50033349713947) (lf 8781442900588476366880) (lf 50033349713947) (lf 50033349713947)) (lf 3293461)) (node (node (lf 14966595743) (lf 128654135607336) (lf 14966595743) (lf 14966595743)) (node (lf 516151) (lf 7674701293364533772296) (lf 516151) (lf 516151)) (node (lf 15772442787) (lf 8781442906086034505770) (lf 15772442787) (lf 15772442787)) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 126455380754476) (lf 123705863938193) (lf 123705863938193)) (node (lf 1613893) (lf 8560262102494514708488) (lf 1613893) (lf 1613893)) (node (lf 127558718357668) (lf 8191210149419573297200) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1187975) (lf 756688309341978648) (lf 1187975) (lf 1187975)) (node (lf 57727112241189) (lf 8265096210403906191418) (lf 57727112241189) (lf 57727112241189)) (node (lf 12248998395249496195084) (lf 6493929535256949604372) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130857655943338) (lf 8560289163674697580624) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 117110136316053) (lf 125353654517846) (lf 117110136316053) (lf 117110136316053)) (node (lf 1351106279510458380) (lf 128657491050586) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 46734814781461) (lf 8191210135125922136086) (lf 46734814781461) (lf 46734814781461)) (lf 958517)) (node (node (lf 102814874558611) (lf 94568469331996) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187621) (lf 7231817306008113594376) (lf 3557187621) (lf 3557187621)) (node (lf 6376087631) (lf 8191327234213792120864) (lf 6376087631) (lf 6376087631)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 8265060178308352278580) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 7969660049559096819724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 8781623053369664536624) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731789) (lf 1026906486007955484) (lf 2214731789) (lf 2214731789)) (node (lf 7046766601) (lf 8265096220299510841420) (lf 7046766601) (lf 7046766601)) (node (lf 6376005711) (lf 8191093040436098662420) (lf 6376005711) (lf 6376005711)) (lf 132507192090799)) (node (node (lf 100615582834835) (lf 1035953267949748324) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 792710508083281932) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 8781695096670051434518) (lf 52232775720983) (lf 52232775720983)) (lf 1966304)) (node (node (lf 18143888187405) (lf 8412697168098940895260) (lf 18143888187405) (lf 18143888187405)) (node (lf 135801968320663) (lf 7010501413119470108680) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287299617) (lf 8781541981979301953572) (lf 53332287299617) (lf 53332287299617)) (lf 3457325))) (node (node (node (lf 1269899) (lf 3375473) (lf 1269899) (lf 1269899)) (node (lf 125906229436579) (lf 12080300084) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436383241) (lf 8560009903114404757516) (lf 5436383241) (lf 5436383241)) (node (lf 7047274597) (lf 8781695118660283990078) (lf 7047274597) (lf 7047274597))) (node (node (lf 11879587985) (lf 954862086109429812) (lf 11879587985) (lf 11879587985)) (node (lf 1044931881915941000) (lf 14227783764) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040714439) (lf 7969930269934786052116) (lf 16040714439) (lf 16040714439)) (lf 1657386792662138960)) (node (node (lf 2214797333) (lf 15704612970) (lf 2214797333) (lf 2214797333)) (node (lf 16040583343) (lf 999907976779907142) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 8191093047033168429088) (lf 53332287332377) (lf 53332287332377)) (lf 3195149)) (node (node (lf 2214846487) (lf 7822338313941447966760) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 8781415865796572561416) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 7969885243834116915238) (lf 1859683) (lf 1859683)) (lf 3408193))) (node (node (node (lf 774704907479523466) (lf 3391869) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 100616656707747) (lf 128654940913716) (lf 100616656707747) (lf 100616656707747)) (node (lf 99740291233317385788735498) (lf 8560081960708442816524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582760) (lf 7969930297422576746566) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 46732801122323) (lf 1008908580441292858) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204227498147) (lf 1026940568519524438) (lf 129204227498147) (lf 129204227498147)) (node (lf 132506252353681) (lf 8781370837496880168982) (lf 132506252353681) (lf 132506252353681)) (lf 958563)) (node (node (lf 720660063086346376) (lf 116558433779736) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 97318390276241) (lf 7969660047360073564168) (lf 97318390276241) (lf 97318390276241)) (node (lf 1558295504352788506) (lf 7969849211738563002400) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277079)) (node (node (lf 12819095703) (lf 98967589650476) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309487) (lf 7674728314962298044424) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731139264549) (lf 8781505956480817807402) (lf 57731139264549) (lf 57731139264549)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p43857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406e1da875a942b166c50a48018fba20023c2c8790f09054607481510265406602f81fd2019013e01c804ea02f03c40105015827e03ea809c23704d51ebe3d782f49d8f0184763501186b21b4a2bbc5771d911db606c8f7c81371db404d4fe7806a3f9a807c0e309a202e2806c0e31f37134c05c4f6b9f3601ca3bec2d3009d1dae01d8f6a8ecf00c404d80310ece1dac43c88750eaa1df40238133052e0ebc147500b80b23ea2804c7870fcd3fd620e8ff49f0b3e1404d4f6186823d82803c0e3200540163f387f990f61fe2801c061069a02e2246c063091940061c180b89f0f026c7c381348923018c2484fff807a0d3c05c4ffb83ce015c7fd4ffd876e1d6a7fdc0ed1ff30edc7d44f699ed2026a7fbc4fd01711dc63b8809a9feb1a1c23f49d58d0e27527f9c76701353fc67b282769fdf05643ad486b910221ac3884fed8dee0e3a7c7c031053a009c0234f7382aa0314151833b0eb700c43ad882b0f5609d400680051ee51d6e018875b0f023e3a7c2cf8504f53fae37b838a9fd30c4c1c34fe781da079402c83db076e064c7e98f890f113dd6009809b1eea1d123dac82b0f693dde0308f769fcb00ec10081469fc709b47f0c23906611fbe3ee87ee9fbf20ac3c64f9b9f36026a7eec3291fb708e413447698ed2026a7ecc23704d13f5e05083869fab1d5c3b04fd381da04ca178c3db05e13f4628885970af53d6e01e8f5a9f9f0d442044fcd80b20bc27e5c1fb07913f2644787d591021f523b2c7b510561d9203fc05d01aa0cac03f4fc7869e0a3a025c0a1015a012a7adc34f1eb53f16447881f9102207a7e1c6a50ca11dbe3b7809a9f83206c41b8894901b22044064fbf850e0f0a7dec1ff078d3eee392859b0e713ee60fd840c9f6f0e6c1fe83de9f03034c7c04fb59432167450b4fb389aa02e27d8c0d11f313ebe05080a700fd3eb617987af81363dd43d74fab846618a413e47a790ea1e9a3abc8750ead3ea6019809b1f0e04ea3e9c88d0fa53e9e0fa8fa581c2175c11447c58f5e1f141bb475f90f61d7a3e1c7c306ed3b2638887311d9221a27d1c73911171cc4764888a8ea71d4c44587389f433aec41c4f6d8e223db441c4f9380b200d41198f9305e61e947cfc87b0f5d3e167c287a69f3b00d47c94f9b8ece21e43ae4f9980ba01fa7cbc76b01351fa643a87e89f2b13642da4f93846609da7c8c41d0a8610fa3a4c1591ebd1d0e01980c70572056404d87670ed61d0c3a487550efa3e3e023800302651f1643d87c49f1b018c7c5c4cf01713e0e7c1809a9f1321d43be4f878efa3e1643a876a9f071db478381329f0301740e7807e8ef321e43bc4f6f8066009c06281551ebf011c04d8f5f0ea91e2e42c878a8f473dbc3d14f7f83ca04ca7bec03900993dee43c87a29ef300e4025478790f61e1a7bbc23906213dd643d87689ed33da43b741b180be06c23bfc77f10b21ea27b9c133008e3dc63bc8f6f90f21d527b6c88d10d13d8e0308f629ed705c40264ef980c63be27b4c2750e9f1d3c3d54f67911e213e440884e9ecb1eac04d874f0edd3d8e1ab830c836b017c0da4f61846609d20dac0f503691f0e04d87c31ebf21e43b34f5d807a0d6c7adc237051d014601c805090cb1b843a8c75110c93d6627284ae9eaf09941d34f5580be06d2203c4dd0b69101620380b308093d4e11f8718841b08342e14f5180f212da7a7c18f03811f2644087c89e9b03841134f4b8e5210f42a34f3d8406102405b85b28b8b1cc42e28f3d10fd3cfe79f85c29e933bf40104f478b861c742868833101e14927a2c7270e713d0e08d83a89e83170479fc80d1e7b22044184f3b843604740e94f39823a14da79bc11f07513cd62ab843d1d1121b643687108f2b1e54407c877101d207640e888d0f213cce41288370fb13cc64058f2f911a2072796c5471016205e44688168f9721dc3e54f2b803e17e2794c079043e0752793c35706113c961aa830a9e4710b42574f21890a12ba78fc7350dbe1426445888d10bd140628080a50a113c7638e85530a1a148a78dc23907d93c661f483ed00c208e41ab830a9e2f00e406d82cd00953c5603184d709213c4e07781229e233c4460b845118153c467858c1b08aa3022787c3771e1b1e8c43c87c29e17119c2278c0e888300fc2204177807203640bb804c9e131fac783c8590efd3c1622186330c7a1c62781c0ab01620082780c71b0c1a3bfe398883d10ee220a77ec23b0e313bee01f84d708813be626c84909ddb00e40708eec9def03640f9817104453bd627080b89de703cc28c4ef18b321712777c0d900723bb60be804c9dd703bc092422b813e02b41134225845602841124ee98166089a773c03901b60b340274ee580720b440274ee38222096c0104ee186a61b4276ac0631da93b7e26885af807e110a2d5c5af016a16aa76ec03901ba013a76dc1f70ba2134c2d84ed9807213442214ed7807203740264ed5894e133c2444ed389a21102768c25f00413b3e23b8ecd8af23b2e398881d1d93223443e4ec786b20c32762c23d061120ee440883a9d870c74760c7310f7e219c4424ebf8e2a0a1c1e34ebd88ee15fa75dc88d11153ae607c81ae9d6f14540104eb586de1b92759c39b07e60f72758c23d06aa0a52757c5971d5b14442bc4ea78aae13a47534eab86de0c72754c4eb09de2b42753c43d08dd) (q (ReplayFast.packedGroup 6 0x1642877c42d0c3943b613383a6a1d70c041f650e98b2a1632873c52521cb204c44150e38d521a32870c5ef0d35437e0d183e8a1bb0fd41f050db890a162a86cc7991105435e406859b21ab20c42e050d383461632868c5990af9433e4078524a19b0d5c20450cb84c20e9a864c5f10041431e426887ca18b13942e050c38a26162a800c37b2001430610f8217017142fe1b7831ea17b04240e250bb87c642e63e98790a16f0c0434e50b58bde1862859c87d072a1f4c1f150b186020f9a857c39507c542b611c830aa15704841d650a9841e070a853c4d309fe02e2852c5e30d1d428e287857e9f730d5c1f28fb89aa700d43f687e90e9e3e5c004827699df016c26387e490d3212c4344ced99da07948514ced99de33b40f68d5299df07ac0f381ef19dd41c60709070a14707a40f38d1ea1430cfc1a58c74a13f07dc0708f9a9e1300cc2a188791e1204ea84dc02b006602fc84d8151213b1de43ae509b837e01ba84cc5f30d35425e0fc80f5035942562c28eb8a12717cc3674feb859e3faa3cec3b30265084e037879d0425421606d9084a1231854218508f835a06c407c858aa11b0c5411887c4a11702dc2824f6980ae00d41a381e71ed13c461a0823307b60edc78846478bee0082320c6410c8e1c62844c35107191ebe02c834307b61eba843c1f508114216169804e9e233c4417a47a3845e3e3c3d18274a107137c2d74fed81c63fb2840c03b03fe02e283fc201028941f61da813298271bc4609507b8bde185a7fdc3410466016401a8f970ede1e9c3da8ffaa0f30d4c375838aa0ef0ec47b050758e7a0e3a839c0b70a0541c62e88226a0df0f6c0f38192a0db0d44101900c9deb080c77a506b874e04aa834c6d10d9e419e2f986a08f3f00ac3cf50658d7a02e2831c0ef0299408e0ff803b2045418610980710f3b1d7c3ce479f86321e7a82fc4e120913bd61af8ef4a0bb13742d747758eea1d8282dc5f30ca9416626985b2a0af13742205055876a3dfa829c39507b941463098718a09f126c038504d8fa621f2787c33b0c4a1b647878276a097150c09d47118fb61c42824c35f0da1411e12b8020a08b3c6c1345043875e100a820c6a10bde17dc137503f8eca01ba7fdc2751ff60bd281ec6210b5d40ee77e826ea0731e8c7b04f119e221ec281bc1ff01de051281ac7e30e6140ce26f80b88f8b0ce43e282f2a0630d7c204502f9dfe182a816c01f075209ba815cf610efe3dfa814c81b10dd403e068804e8f0b03b40ee87610eba3e243c2813303263fee1d78ff587b2100a7f9c0d7095a020a7f8cf71008d3eae0238f711efd3e4e1af840a8f3f08c41d182f304a61e7c3d84f9191063e1641a85c09ee703842814f6f89d612747b5c80711053c463d38f609e1705547bf4767807a1d9a2cfc1ef0b3d3c1602a8f6a911b00d47f84889806a3e12443c03f1e0922160ef8f6e85e30164178488180b63fd243fc3471ff521ee01b8faa90f313147c848778cb63c420a8c1df02a11df601f877c90eb00fc807486d83be3dca433c3411f2521762348f0a808f00c402346098e361822305c71b0c15064e02b819284eb00d413a407380aa01ca179c05905e5065602b8194832f015c0cb406f80aa01ba23dc05b08f510fe01b843e84f300d413c427d806a09f213bc03504ed09ee01a827a827700cc09d4135806604d209bc033026d04e60198138826700cc099447980b611e223ec05b08f901c602a807080eb015403a485b89da12721d2c71f0749149e38e85268a571c7429545298e3a14a2292c71d0a490bd602c82f488ff016c23f45238e3a148a306c71b0c19181638d86048c0f1c6c303485990ee21b2424c8771091206643b88188fe721dc3f9483d90ee20f241bc88110fd200e44088028f7722043dd479391021e4a3a3c8750e8d1e7e43a879e8eeb21d43ba47e590f23fca3a0c8790e811f8e3f287e28fb71f943ed47cf8fca1f3a3e0c7e50f811e6e3f2879a906b20dc41a4825906e209240dc8371035204e41b8812900f20dc40347f7906e1fda3ccc8370f31214e43388529097219c425480590ce20123fac8670fe920fe433883e8e9b22343a6484d911a2132422c88d10891f763ee885c905b1f7441648098fba2022415c82b10b51f4641587d08f4320ac3d0482990b220a23a2c87b0e891cc644487309107221c398487f90fe1cc243ec87d0e6121ce442873090e3220c398471190e61c42437c8710e2121a643787108e9b21a438840138e9a004a3a5c74b00251d1e3a380128e8b1d1400947418e82004a7b0c0351ec13dfe07680331efd3f1e01e8fc69e4b01847924f2780c23c9a769c03f1da512260318488810f0174043408380ba020a147c03d051d122e031848a891f018c2474295807a0a52148c03d05210a4e01e829286230184188430980c20c22185c06106150c36030830c9d8b0184762430f80c20c3a0a2c03b0289052e01d814a829b00ec0a6408180ba0202042c05d0109052601d8148828f00ec0a34eb980be3ae20d7c05f035d06b602f81ac8367017c0d94445807e1112813c0dd1dc93ac601e8eb0a04b03447be502386be3eca810c21d0e7d1efe43387bea03f17bc350404d807605c406c804c9fa7079c01a83b71fa5110e00b84428b3f16742cf8fa8a03b175c2834fef8b9a08927efc2a3018e3fba3d5cfdf0f55) (ReplayFast.packedGroup 6 0x1f425b519583ca465292ec24d0c1932ae056809f029e08a4098477580e21dd40854c9d8bc240a244dc017024e454400b81271136229c1078caa826300ec01c8c9c825f04c40978f749847114c2288c22a4b714342915259830e061408d822a923b0fc41e448af915e156c2b1891c915f22bc2ab88a8a12719548498656970705745c14c9d82c232740af925782ae2dea64ec03b02c200e45becb8302a62df20b0c16502c2056464e522584fa1dfc09d514fa29e20ba5f7c29917dd229e91288a6995700f401c8cbd19560aac5be48b3916610f44545255807a494e01d83c69193494c1ea83d31191494e45083d1113d494601f803d249f17b432a50298e5240a47a5524d8676223280dc1592035492e38b8242a4930fa41885247845e49161a48276a4873c0c2d752418be61a8a91fc63f233548f605a80a502e608a28bbc0a501461b4a3ffc4ab091103ae07581bd032916162c28f548ec711ec35c882b0ffd01be1ed831700de064c001800d22ed01be3c6878b0f6a1d8c178800500dd48ee2ba8196a2ef0ce48bb523983ca03b409d5237806607b43b7523583d603a40a9879ca3b7027c04e802090cf05ac0a347b7868209f21bac1eb02750dae02d868704660dac446827710ce1eb41b887dd0d710dae1b582f30f6e3e7c3ee876906ea1ae21b5c36d06d6476c35c523387aa0f4c4ec523183aa07640788f54a45f136c349848aa45b062c23a858ea45721cc4298688a453214c4115227828e0f22453c89b114e04244505225a44a22e408288baa44b040c08088dea44700ec0a3801b0171488601e8291003a02e290fc57b103a070a90ec06d23fd486e21392198bc6181290bc1f522e148562cc92150e161c1c3448f670e6948562cc91531ed5147e385851f0c15484e24284b4a423201c420520f8bde0bec34e520d80da482e43988050949482624184b2a40f12dc2ea8534a2531aa42f191290d11481608c83aa9ed716642bc485b9ed6216a901c6a70bce1a22900c07d066147fe0e387950a5147f62b29116a0cf018c0309066a3f70d8c37051f9907a218a8fbc05d00c20cca8fac05d00c2099c19951f39016205c2a451f180c6017425951e58e3a47928f7c4eb0dbd31362f0871b1d913126031805f0b1d12568f78c4d092a31228f7c4970932349a494c59d0b3624a28f6d1730b8547ae75d8736a3c3018c030901f00ba47828f4c70b075a03f4294486f90de479e4098522a3cb0e6c1fe91a6a3c71a9439b51e1886612d28efc2630659477607e81d6a3b720ac3b751d98e621e6c0e24db186320c5463a4c6198c20c5c6d84cad80c6017427c84b298ab178c3034c4f80c2313c62a81bb037a32b262acc4f00ba018461881b918a9475e3358606a3ab11dc2bc51d38a1e14928e7c06300be473a8e8c4770d1d473e2898590a39b008c02346318c621c628e5c8730ea21b7a8e4c8530fad35064328872994321cc41f8604989f0174030805f189e35040df8ca0a38f214c34551c5a18e1a2a8e1c88b0e6d315e130833298a3315c62851b58036029c0a64d438a1e16647674c57a36a32c40de8c5698a331446a151c18a0e12ca6a8c5990af5320e6a88d7f0376320a8dfc05d00be08740ea51bd91f246ee1e588eca373017402f81d4a36f017402f81d6a1cb1d444394ca3a1ca148a628cca3037e31428dac1b9037630d247ec59911f946ce1aa823d052146c67b88132a35f0d3c11b82c10521277e4f1842513bd46b6382870b0a8d46ae35891a9906e223c8c651a785d6469643e87d307b9468e1208718a3431c6412083eca33f207c41885c2a33b016419c876ea33708dc1628290a00b130c20e843f200a11fa8ccc5cd0b65465e263841d0c5210fa8cac0ed1f0d464e1a381ef1f2d46468c885b90b7e362a8c8ce750b7a36228c7c1fb07ca06b28c6c7230e6d462e06f81f7017146261a68325230f08e41845185a30a2fbc1538dd0a30b0aec15082b917a1460e32f8f00a303178c305517fa2e202e402f83eca2fb125c24a8c3682b730fc0ad8c26a2f73f142bd517981c2034c61e5177862e01bc3b28fcca2eb192c14a4fd59faa01ba8b9c835110545c60308357017145be34e8f14a2db03a40768c289f0f00cc7c3516b84620c647e651698e5a1c628b3c0a501461b3a8b2c07b0661458e19c8231062a0bca8b0c0a5009d457e0fc80f50299457626b85aea2b70f9479351598d16455e1f8915585c20f9a8a9c825112a208c42986a90d120e46382873487130e440518388a2a301f40ec514f9d761cd28a6c5511e8d34061d98d00a297178430351498a1a154429251478c5a45164228838a273143489c51438aa245062cd913f9f7644f62e1913b906a225289cc5511f7614944078890a26f0fdc7a2513581e206b2899c6a90e6d44c63c98830a25f0d5c205512d8b4e122a895c5130a6944a6302883d10a1449e03e8334a24b43942955123848a0e9a890c8730ea21b9288fc8570f823aaa88ec0d70105446e255842ea23316642e151178a2614da88ac3012227068c1f65111901a20ec302870b0a4516062ce8580a21f14344068522a21b144c29c510b84ce0eb2884c07d0346075a883c6a50e6944162168538a207200c418510190fa213434650ff90e6214c34750fd8e2e43ee2178616a1f309941d550f7909a1ee287ac4270a4d43ce0d190f1890a))) (q (ReplayFast.packedGroup 6 0x1c7c98048a791c200ec01c8181114e337a6d2c669243532ee0848cb90f2a14aa65cc20f03812396277912091c7238c98088e49963083c6d24caf82122ace10785c722620702558c23d06aa0c42551c109041e32bc2078cb0953f04241078cb8953b028c0508311003e06b2513d19115f52896078812893570f04397490b82c625fa470c17f0ad114862af8b7e879316240c5848105c2018c23a8065065212ac254807b1456148445c88bd212e289430e85df0e2617b495783550792289c38f88e113562a7448549ab8e3e26aa54ed0bd0f2e1e4442987d30d2242bc3588ab091c323845744a27946229bc5368a270d623edc8e48690944b271c38f890b0e3e361c4d5d0b31355271e535891114dd242e8598a9e91c3271c97e8ab2917b0be40d480b89173238445e8d87121514860318a2b065201942c4818b05c2148445c90971976187438985ed255e0d641aa83c9144a42ec8ae8567153a0e541f187d90f3242a44dc4a9d95462a7479ac6b11e6928965178a4f149a289439186b107fa3edc901cfc90e6d32ee0c582e108ea245438f90bb260226d465d8aa0a3231c7c43e90b3109a438c55350bb954a26dc65dc395217642a2515c357231e07ec00b80b8922b292c52789118e364c0245cc18b05c2018c23a81ab05fa06a40948021122622ec46f871f2602243430f861d0bda24441138cbb215224543cb88532405148619480650b1222e430f861d0e2628ac8c89097255e02cc89a82270a421cfc33b804f0ace05fc5bf8cdf021225aa66fccb919be16f467251918c3e18741208063035606a40948021044e1cfc65dc03b007219dc0bf88c89457177c0c582e108ea1c7487f8cba935f28dc7db8a2a9173019445c871d03160b8423a91911b0e42cc4d793011359464638e818b05c2018c23a82f9035202e48c88d87117e4c062f190fea5fb04241ca90bb038946464608d878e3a04248ec4ce186b21b3a45cc18b05c211d445c81ab25f932ee4d2820f260114862a78ce10b7216fc8c88521197533866708e6f0b76361a980d2e713494bf638e92fca5ff1a3c38685e307c628ca45cc0650e3a062c170806308ea22e401082fd25fb21f43e9884d25f61a3c2f18a78a5f7437451b48b991724be610792e6a4f7154452f5277950229fc863d0c721c533862908ce10b7632da3b1c1f1044d084e263876280df0cf403740bf817e084a3d7c1e70f5d40b6077902ca28f19748a35061817e418280dc72324f536c6153901a98c336c46305193806a464a784c1ed1e113c3e1528f0e9fbf0cec7ef4e67a4ee399a90ac6a9242948ee0f4923aa09f030c827519983ee46627f5c0e31fd51e760f5879c8b0314442c042f186860bc2440c4c3110121ee1a2887a90f300dc43c4fd985863f62955c1fd25554a9606a92a4a50f00ac943486783e6219a97bc65d229545d61ae9174a0e307dc8384151806605423bec0db0ef916160fe8584a54f18d4953509583fa4252762c3551d894bd69768082a5e70c2c05b848aa5e31c2c2bf52ef8346163a976c0a509154bae270835901714ba627685c0a5cf1cc43cd81c2a5cb1c7c43952e383464af2970cf2f0afd4b7e760831ea3af092c8eb52dd8e4a1cd296dc01f04d93d6e1608f5aa0c7052c8318188a5b3035c04252d7845e0a6c13a47b784661eda96ac42b23012dfe0b08b9102a62dfa0b1c16102ba058c5bd52d381c6037c2ee52d18e5a1112967c6690cc62cba741c72d0bda193a43bce8310ed49d61f683251e3121767418c1b10ba307a741d2751d054b360849138a5972bdc2158ad49fab008c7ea52c98c1a4b1e8fc86e08b0b03e42c252c5845e0d1c13a52c381a20202960c2cf064a185495fc23904d54af6289858ca57707f489a52b98e324ade2fa8020a56b0fb420652b38c72420a792c23d1e494ac61a383b111113f5605e8fd5008d4abe8d187190d320c42956c165018a011a955c4d90b0e16c283ac0df20ea08a2365c1ff08151b2636480b70d954aa6180832ea28f17848a586ab228d4a9e389871705923d4c1a78290a54b0c9c7cc52a380ae03b40f28f74a54315542ac8aeaa48b18a4922529f888e306294ec1cb01014a6e2878522a0c300ac830526d845e49b28b9d1730b8d4a662e485710b594a5e35d8652a52b077c0658f86a5270ebc7dc52918a321c62947c56504454a36058809f095a140c39e8504a51707b4944c54302694a1e0df80bf00e141860df90608eeb00ac05f8774a50b185c941c7170a712ec65d68bb1088e2eba934c03f007249a45fe8c0908ba303a934d269180a111c60d4b8f888e2e3a934c45124d14a061db886ca4ff027c0e584ab010149f61758eb2a4f71aac31552798d560fdc8c64e87818e0a8c19d87e51f0e1d5400180469ccf3a1c731846d1ccd3a1e23184651d0d49de226845908ae39da93ac45708a6116474d5273846622327cec3411f391e8e14e87a2a4e30dbc4b0526f801e10fa21dc33b045e0c6c782807308761d843d38276a4db0a6492651ada35a18aa935cd9908a6364a741ce8308d211ac7434e839cfe11b4741526988962ffa5f7c5ed0c312f465f78bd0a4cf083c4624d458d0219fc2f6861c98a71fe43d24657868e3ff2329c6570e26194a3bac1bf0ee906e60dc8d45037a316a0dcc1bf0372314a932c70f0e12151a931c77902654986242869aa4bf) (q (ReplayFast.packedGroup 6 0x20769358bb48e230194170871107d20fc440e871f243e238e9868afa903b28c448a88e314ce26945378a750b32083c2138d8a8e230b840c58711103a2bec3c8c9d1217a1e4479790a3163d487e980931115e144fe51888e314fd42ee25589af0865418e8318b2aa1670f2424850638b322c7a81ac5991547083c8f6490b87962a32290c3d113ed058e485817f0a42058c5bf898e8a4305fc2908aa312d52b9630b8ae18de612da513cf2f105d238e9808a78903b1c7c98088e315ca26d440e8ae091c7238c85e89cc91c71e4479790a316352076854881d21a11c4651888e3122a4c0453189a30e2229aa471ca4f14ce269453787118a1e083c2cc921e8793018c24083c900fa238c38890bb031606840ce903521662bd403e82e100c611d48318335069a400c86084fb25a6454425b854f01fa107c38f9125144d442638f9301156d40d6031848100fa1c4485d819d0b1206840c588e3216632bc57a807d05c2018c23a8335069a400c18890c1146213ec9699151096e153c07e841f23461c8481a91090a56431c528510990163aec5408a3b0d520fd439b50bb83ae07542c68517217632bc19a50bb95ea037c8018215024d42ce471873ea0c7018c657504da0c6061a81aca4f0e3a413497d4caf84724c7257ac019015e0c42388c07d00c60be40d182fd221207542c680f310ce1c541f481f50e220082579c3cb11e929ee81a841691c701f4240806311c629ec57949e587a22792579c8e300fa075c0ea858d01e64c74093821514b929ee0d0819d263a297600c823920020cd2471c07d05f2068c17e910903aa163407988670e2a42ec1f4921703ea1c4601e93088793120417084750792163428587150e2e145c9858ab10e22238c6708a5d14f61c7c2408ce115620b8423a84410cb2431c5538add15ea0e5439285e715d332bc3484a7b954a2be41fa90530fb6225c45e931f15e529765178a4f14a2438c86388570e061f6c4d6c3f507b9238e170806308ea294c52e89ad0e3e238a52ec2e1154a2b6c1fa90530fb6225c7dd89cb8e7a2ba24e3c43d0c551c461e4930b0b1a145c38b87150a160b8423a9323138e1c4438e90c7234a2af2348c5e70d621a42388c0630e2226b64e5931c8e231c7424082e108ea1cf49808b27161a1c7455882e10aa2166c4d68a5d02124c7c3884a5da27228d61fa8ab6935b1c9435290110dce1cd432a8891087220642a34711935a0fd438849c78e3a2ac424082e100c611d44e38ce114b24c7451a8a398472187251ac71d083e110432c90c71472297453d83f50d6228d478e4a59a6024bf488049c78e7a0b8423a89c72166272e11c861d094e244e2558912938f1c7498089c71466268c52c859b0aa20fd4107913e8e2326b44e5839520a6179c3948710a64f109c78e4a359022202c42987d30d221c342f383dd14694c9620f84e5096d4c8e1e4930b05c229fc38e8abb234b0fd48d253219d763eea98fc4410cb14c7618880af00414c6e0968548a34b0e548d2530b8b1a145c38a930b07d14bfe38f92fea6170bf417c930aa633166c98bc7251f454c561e58a92a6270f2c54b530b8902018c85d908126160082988cb27261f27349668b0ca61b2cac4e892cd16254c2e01e80ad26130f1c205530791263eea97ec6a914ed464642988a191261cda098c129004200e409888a0a167018c0948021045623821e4c2e108ea062c1e4873d23224bf438f9307218e062c170871f21662af2983c71f05c223ba982c673071d4c0e38f88eea5fb28c423a82e124ed46468c882fd03561cf4031847525fa008297fd301218e2cca97ec71f05c225748638960a3230bf40d5806311d20082657c85910a128c638e8a52917b1aac8c6489b83e202e21e4c18b0902018c1e4889b212e2a745588a2b117a0f2c1e08a9091831c7c86348bd88ea0b845188a4914de1c7439890ff0fb61c341f1489b80c624e444f416382c6154c4c143c987921204460889b212e2a7451288bd195e141c37c8763066a098c0278567121706044858b7f12fd32be45e889b144a120454e88c12322141c84b84e503161be43b183350aba098c027856716fe0604657896aa32322f444d8a2509022a7484b88c12322141a957c20f22e5464637c8763066a1574131804f0ace2dfc0c28974917b226c46084e503160b8423a88bd122a1c7c828cafb11c74c0457848bd88ea1c742ae88bd20a232bc4e848bd8e3a29fc9808a331346083c1fa85c707c21f4c417489b9182120403188bd113e289404f803b0072141c37c86f30ec60cd41318567030232ac44d48e1807600e465588a182fe228244fc2fd0356008244dc89b113d22f617e81ab05c2018c23a88bd11c2008245ec2fd03562304240806311c622f428390bb813e0082828d301195e273245fc551124922f638e84e503161204170806308ea13f445e855d195e22fa471c2fd03560b84031847511c600824f1c4272301238e38e88e2921b0f444f148c1918212dc2c48433121a1c4c39f8913922626bc8c48f778dea18624d7c3350c2a1bea489c6ef06b23ddc19a490da3460c441a69051066923be8598aba91bf1cc443987db10a60f0497f89ae9183018c0d583e505fa2304010803b007a237c1e083cb11dd230617e81ab00c62894010809f0ec600ec01c855d114d22fe45f93011181238646f8913121a) (ReplayFast.packedGroup 6 0x1c6c53c443b8a261634460909700c6120454e8a2b15ea2ac417084750876007c0d380f10622400c29c8359094e10b425586fb0e7a0cd43b18ee5078205fc9a8871f26924c0498a443b8a261634460806309022a745158ab103160b8423a8493035a4c740ed81f1048208e487784410e7a4d4438f843b26022c9c38f9301221227341fa90af041e356c3ec8799074632e221dcb2b157627444ad8b31215e083c1fa87d90faa35ec6b08d5b0f321f7c1258251215210ec20b535188ea4d3e53f934b922229e221dc0c10875296651d89a714e229f452f8a2d041e10f41f98d7a9183018c1f2889f007a00ec1e083c995e623a20b1c3c902c6230452c807d234a29447aa81d703aa40840935343869a0c42528c01f14a1469605a8490a1ab0d5c828c1fb08112ab68d28aac9977207c86a4add87a227e2531c6ab15fd29661e488c102c6296452989a314c61c7c170847520a129661e481631182268c52c8a6394c601f448986f30dea26ba52cc47505c21cf452c871d15ba32ec980933b164d32ee17084752686298c3388aaf163a0fd434891c920a52b7639e8a5905c211d45348add14f2298c3388a71197629f256ec71d2601296653f8b1f05c211d455d8b2b07ea26fc79990529183058c1e487d7118126d630a8334918326d438f82e108ea29649a589b505fa268417084750e7e4d3c4608add21c60f4c4cb533f8e3e4cfa978c4ef25e115fe387857ea69f018c10e9151269b043c010534b936a2c7c57d871f00fa11d49a38b2b10fa3cbc851818b03aa08749a4c3d313294d1e38f930e8faf0f243eb8162a68b1cf4593533b8a1e16644df8821103e203c418855d26751f5e17e87d6a6870b8438f8475267f4c0458d533d8316428a99dc5c30a4a081c07e9150a66f154458952f186e61b8a574c6170c3a098c33f4add8a1e01f423a885110aa203c41290a30316075c07e8529083e244a56dc72707ee1cda552c21501712a8639e8a4893970a1c32949b78436049a4dac2fd05c211d499d87d780fa1cf43eb89a181621242489d25f121b133c24847d780c6124401080a5016a067c0eb81d5021e08a20b1c3c902c60b8423a89a10e3e1f5c4868913136a431c4e949b58e3e431c55e818f215e1f6441290a30afe144456e491385c211d4460c8c1164124360b189a1121a274417084751576063c85787d9104a428c2bf851115b524361e4816313420b84556871f23491f5e38f89a315623c541708475122626dc9808b1b13962a844da818f215e1f5c429869115da194c33a890c9397244c4db847505c21c7c9808b1b13962732517c5e70e462ba24e5c47505c21c7c9808a2f156d18b614d862c936f0b8423a8b1f25e22a944db818f215e1f6441290d113954bc658f82e113a211d455d8a2f831e428c79990ae9347136c24849a182c60f241708475134628bc52389a1149e063c97886ff0e021a3c914857ea5e321f487f8f2f25e1268e1e481631346244c17084750e3a49da539cecb2145244e5198311048208e4248861d09ee244a531ca2914a30c44519c0b7092128a612082390c31268e55882e108ea245438e8a51260228cc53189a3031e428c411882710a61f6c34883e11f6e29cc1f88a2925f71cb41e14a51946e299c4d28a51031e209c3ed92fa94a328dc53389a5031e428a450ca4714a2293a0b1c16305c211d499e871f1142296657e90c715f5228699e81630792296438f82f926660b8423a88a1218e2c7c4e8850f02124cfc292880b1e5e4cda9a0c3f124914cfe2a98b12a66f15e42ce8b1291433c5423a8b391642228459b83d1079627e499b8a9891431c8c3588691267e214c1f888a0a67f1a4442a8825265a428a99ec47505c2058c99dca3124ed4ce632d841f0c2d4cde3398e8294ef07e407a81ae94b3058c1e482e108ea4cdc53b88c11462296253bd2ff146229da99bca7f15f61c7c5988b1f13a2143c0848871101e4cd62138528a19f43fc8678870a667136c36750cf8e16433a998d30f163d4cbe0c58cb894ef4c0453b532d83160fa2995c20f038d4ca686c81c6a647204c294531189de45ca987cecb137d4c2e0c583f107d14b364df850f1042203c2ae8524a43f213c89fc8610dbd42ce2f390fe95ff167457f4e8d8e461aac39a4a5194a248545244cbb937e48a43484cb181c60e3a58bc40107892c162138f0095ff10f47464a75868e36c20b1c3c902c642ca4dfc50f1ed526ee2918547088e170243bc877160a2c5c9858b2290ef157443b859b259921de57f89bb161216643588cb082c7136c27b80b5014a02c439e8163064e12dc1928f1505c211d453a871f227e26fc37a86190bbe43fa42ec87710b926fe38f841f26022bc459389bf07d20fc498749bf831626fc2a88b0c937f32ec4df87118a1e1c44851513f8702148253ac22707020c94170913f009e1bd453a86190bda42f23c8cf6b0e233cc4291416385fa3c5403184750df61cf411390bb096e019401087110ce219dc807921f0f22058c1f8856713864c365758f3595ee3cd456f49c393862c645838b292617154c2ce86b11d45270e2ae92cd0b32270a966ce751d0a111c74c49c393864b34581416387d2289407a856702c54bf607783c68f2349ac1f4879115f549ae1f888e28f23062c3c8521f94ea42f62b38a7114be3cd453e4a7594ce26945378599041e)))) (q (q (ReplayFast.packedGroup 6 0x4d9e16f92c306694d2e3c9934aa6cb0f444f0534b85fa2c944e1533f8bda19c430c4b258a2e06ac2c64b23899e122a585c2451e012c2658490b3161615445924b099646154458450cf8e3e04248674f478b363d1a986c42b24b549ae10790af8b3647b281ac4d7091528de0d1858d07da145c17e89c39e06122a3c9c163222604c60b188bb206a1e4c39e8163195e04c44d08f1513862bec8578a370df60e0c9354a3780c6136c1af8a36a15f1cf433886e70ace4c324e1c16302621e4c6579035215e1cf44d08f1500c64cfc1ff8a371ab6136c4e186fb24d70e0402790bb8ace21724e1c06302c6268451b84db07e21cf478a86710dea49ac2b390bb13854cfe519840aa63b0f2c54552e787a227c2915c3cb135144261e58a8ea17b27641e68a2ca15f1e4c39e8163195e04c478a849109b629fc857833106661bd42b38ee710b942be39e84ab215e1bd403f861ea15f1bec33890bca06b058c1f34d61835e0fb23c9c73d0f2532760f881f507d5238e20083e68f271e4c0b188bb87ce07ec1f6479382c61e4c1f648778e462cba3c9c1630262062c0d78d6107ce0fc43c98a5315d61c7c5718adf0b324c5a3c9c49109b613dc00f8f1502c622ec3c98b2b10ee0e04136833300ca361c4e4479382c63c5424884f709b622ec00f88e310ee0d8c1c0826d066601943c98a2587a2267243bc71d065e1bec85d824525b6196c33a8aad0ace21da45dca710e3a49ec45d48bf8b323e8a3c9c20f21521e4c20b48bb934e40d453448b987ce229e0fd81ae8263058c031848107da06ac0d481310e7a12a449c8919195e018c24083ed035606a42548a250e7a229a254d00100420974197413182c60fb40d4818b09021cf409888b915d61c7c57d84a9117622fc107806525cd12a638f8063200228dc1978331048a12a41f3835f0df6196c5568af08f271e4c3ef48b982c60fb439e818b193a289445f80650952229c45c48bf80320cc4199838104d9229e45f88a6995f12a437c8330914f08ac01d8039114d3276031816309020fb40d4873d026206ac0c59001146e0084197833104aa091403284a907ce0d7c37d865b0a42361c38f89cd155b178c52eceff0c0d04c6538816307da06ac0318a5d003200ec115813094bb058c031848107da06a4518818b20020cc403290d92152269a52cc5e3245528de80091650171263625384cf0a6a144c248443b8e7a10ea2c0c4cf0a0d10ee2c0843b11be153c1708475131a4d2c4889109267e2734593818f195d28be0ba82d4931b10ec46f8a7f0b02268c5588f15131a194c33a8520931b153c38f8b2b15762cc45898b1f166a166c1ca8511193923be107820b13191606517843b11be0b8423a90af0b021c7c55688ef1576063c4e84581946e2694533818f0b0128be21d88df234a268c55889a11e2a0b840318475263a142c38a87171d6e196424882f7014a102439e82270786297452c91090e3e0e544888a2f165d4c7621d88df14a23c540318535094e12ac248931d014a08e419a83810dea4d8e027885ca6c319e442e535f8dea217246fc43b11be268417e807d26ba2a740318eb70a720474903856ca6bb018c9adceb70a6e4c0e08b8020953b018c2998021033e075a46fc2fd00c610ec4d08eb705f23c54170847511be10b454e873d240e4ccc19490ef0bbe17b453193030e3e43fa9acc6b115fd4c0e53e8a5f14d22a043548afe94c72c7c59c8b1314c62cd254ec43b11be0bf403189a11d6e10b429c853525fe15b246fc2e108ea237c54e873d215d49de2ce8578953b0bf4031843b13423adc98148df91be10ec1708475153a49dc38f83e907e22c7c58993578e4a16747d14a9d85fa018c21d89a11d6e1cf454e53518922133c25b52778fb249da981c43b05f20bf446f82e1153a4c0c4d0935109220fa405a840b26a615b29aac3d313214d4e0899014a6a30bf49a0c06300414c0e4d08f1500c611d429a8537083e129c2488021014a02d40898f7d044e4c0c8528851107a486432d885ca6072c9c4e68b1b1322166410785631b3d2a7621d88df05fa0be423a93030a9e2a72981c9a100c614dc52e822525ff044c0104d7b816a102a54ec9d1163e2cac10793410b32170c418882f103e3aec7b587070e71297652e89d1163e2cac10785991b3d297659585571625237e17e843b1342018c75b843b05fa26840318a5d087635ec46f82e108ea2a74857d2ff2695405e03190170a6d35ee0f88d61035e17640788536953b237c21d818b08ea1cfc2c08a9d0aca4d2254ec535094e17722c0c7d914ce220c412858114b5237e21d82fd13420b8454e88de9ac307c41138d5b814a124246fc73d1342018c46f901708ea24440c585370a9e2c9c657c9cd163643442cc820f233d2a7617e806314bb10b480b853891bf1cf40c589a100c611d401080f10a6e153c59589d1041e2c7c8688599233d23068d281ae8877018c28984810b1a230457a843b00fa06840ce931d04720bdc52e83350172037c071915124be14cc969873e8877144c2c688c100c610ec216853901e24c7465782410c3910ee46f85130b1a230421d818b05c211d497f930294573df416e48df80c61204289858d11822a7451588de92b7214441e921891bf425c558818b05c2018c23a895b263a03c429c842d0fb2237a4adc2e1048208e4877934e8fb3) (q (ReplayFast.packedGroup 6 0x350e189871d1a864c3c1288ace9a871c7458d8d4315a549ee123847524f604c4534933b14e149ee23a8a79148a29a4538850f24f610ac2918811107e201442992d509464294122806505c20cca851d0a3048e1c7423a93310e7a2caa99ec18b07d5428e9c9871d048e3c5423a90a3092213dc26d8ac50e7a21f4797884d14162ca44df8b1ca1474cf4123873d08ea042438e9399260221f444182e11e5e1e641f6818b214607041078b18a7331c74593930f16354e5e1268aaca72b0fb447181aea727091c247533d848e1c7423a887d1e5e1cf453889bf14d1290e99e83ec948329045058ac514854e1e2a18c40a6df0b84852503fa6de2102128c42b0e3a296443993010d6e20fc40292d509461274128916b018640fa983c40122e128362cd87348f270e1c37d4247848e1e4c5069387260e4e0c4dc53078e7a4c1a9c7c44b24c94c1e5068afb08ea28349c389b915e22bac0d191130bc62b7c170868f07d2214c1f89306a71b179c35889c6a70f4e1c5068063164a11d49c7871f15f62464439885314162bdc99f802104b24e329c8d0c90c314e3e5068a52a70f1cf49c3538d87a2279a9c5c4e522e54e1e3c98a0d14a62bec38f9387142621cc41f8af1049a2ab49c4c46123014e1e57d8a130e3e21cc41f8af115d609341078aad230211748b94aed842245ca4ddc8351036204c39289ba941b1e4c1238a0d27062bb438e847513a2220c439881310a6282c4e785ed0ce2185c20f8f1d137926ee286859b13754e0e59284810346444c2c687171e320fa430e835709560c2c0ea89b70032485a576c73d15d94c2639683c695db4e0c3c98a0d0e3a2bb423a8b2b10e6214c1e58a0b15224c245944aed82121574107871d0e62220c3cd881303822bb4292538394e21574107871d23da4c762cd8a5ea61317b499f872d1e32162438c4a0d8e7a2832651c71d19452836506871d263a27440d18b1326122caa98eca0d0f2611d498e938322260b84488538594e23eec52f5383934e267c126932ea68b2134505532f8e3a4c8e439883f13c54c7638e89cd03462c3459393098e4a166c1f4921187e23e8a560c0d50df526de03c81d5136e075a506c793141a2b0439e81090e3a2cac438880f22922c4a560c793141a1c7423a921126020b8438e87310f3621c441e810915824bd612689e2a423042438e873d164e21c44079149161928365068a7ea19f0fc41f34ae78d6229f2561c38506fa02e2507cf250785283639e871d08ea29e4980873105c21f8c3cd83ed07ce062c1f88a7113fe083c8548317082d277e25192110c15091e1239113141e26e45078afb141e091c81a879308ea433c24584cf09b62b1497a871f141a1cc4439879b10a6282c561806d0e7a0fb44ef8ae6941b2c2450652f5949a28c458450cf941e1e4c529871f08ea284c44188070e621f04578824d14b22ab4352865b159201b4250832309ca0d8c37d4a0f848e444c50789d1048e444c507871d206a11d4867848b099e136c56292f39612273a867c793048e444c507899f08ea26cc4e6842b0e3a220c4389301100e20f4251831925a942ce5058a1e9b0f2b54584c87315df214c5054ac58ce24cfc32986fb1d063d6a507ca0f048e1e4c5624aed8a16062c2c64ac5958a1c74398879b02121cf41f6818b1b0e01b465c8ad0958b1c74398879b02122b0639e83ed265e286a507c71d048e1e4c398879b0e7a29144ff83ed14e201b44ef4a0b8bce1ac434449df831642a248ad2f325ea3c9424581a303aa02dc05a858d03ae0fa438a88672611091e3c992f3263a2c241238a5315f61c7c79282e1206a11d4867424796121e4c979931d05c2245438f89df0e3e3c94170903508ea091a48ac4750f260b84979931d161224524efca0f158a4e0c577424792222b04505806d21664404398888315da1a943e088070ca60c842518675048e277a976c83d25a92c263c992f3263a4bd479282e1206a11d4584871d219e274456b8b310346075c215858d01fa220c2859322a19f4c0487f9101139a177c2f386a503462cbc32c87150b192c263c992f3036e04a438e931d05c211d49a78b0914422b5c9c18b3096132c2417084750e3a4c049a24b09841e16dc23a82e10e3a4c0408481b725ea4bb47928b090ec630ac50e806d15a52c2623a871d260240d42c687150e2e433c584848b09b619629c1c24d269701b47608320a5e7007c979533780da220c40384a2a63b122c781824104722a86217861c946f4c7452947938f2628dc99b89b9266e4d2c550871f0e624db439e8aea954328c4398936d15414dc69b883a4a6eb0f2c54853378e7a4dd49a5933726ee4e069738a70a6ff22ec9bdc40b07cd4dd69a58793146e16dc99b937526f54df60408330a6f74ddc9bcca25134d4dd69a59374a6ef0e04131832ea6eb1c749b9c73126db1e6c3f1820f07da0f9c0c583f12152105c032836306614cde9a5879308ea4cdc9b68b2aa6e31c3c294536d8e3a2c9c9b68ad0a66f1c743c98a3726e22cc453f8ad713a20424215888310264cdc29553718e3a4d2c3c98a3708ea4dc44e6936d13654dc638e820f26e61cc408487e30f3632e40e3818b00ca0fac19883f126e14dce38e8a79148a4db644188730856201c41f84a326da46029b8c363082d4dbe409852aa6db09140328332a6d70f2c54353698702) (ReplayFast.packedGroup 6 0x91e083849109b613dc2858f15048e4d146c390b2848f04c40838475048e10b451983e707da0fc40c588c190fa4b849d5457f8e3e11d42bf890d2166178c41b887110fa223c797910926ea23040e2824d1402166489b50b396362c9c54985990e4e4ea2486c90d269d15fe38f8475274e24349a79395048e178c438887310fa24444298f2f05c242cc1f383ed049a0fc40c581c50afe4eae9cc8b1c848f2c6c5938247165d4e5639685f50e314d3e2168a330a7212dc0e683ec939704c408384752756272c46f88a713fa14e49ca871f10fa3cbc88493750b323dac8688707031629947d149cb88ea244417088a708ea2444170934f08ea2444170871f14b21a94439885310e220f42f18f152762107c30291810cb6093412590b31396275a9d8d3950a714ebe06a8f98a757041c09893ab11be229c4fe8539272a4c544fe8539272a14d42a78caf08ea4d14884871f275a4cec4e78aa316514eb62ce8599160d27f621689fca75704c438f810708ea1e5c58d8b2710fa3cbc7578b0ca6030b849804d878e2e1c546c35395a72a03c41f653a987ee3e8a9d3c9a126f6067c9a053a3839a14e29bdc3ed07d20d5c18553738a7204742b6534fa6f61242979c40b07d14ae627485c091831c3c7b548a78a2a230445383eca2d71c3c0e250d9823a4a12489c42d122528ce5198a389b0f0a2c32c4a9d953a4d726b0c01f25720f9c396840a95df0b8487f4a6587e20faa460c51511820fba4fec4ab09220cc419980b507024b6c6b04797885a243425b8491014a3e6221dc871038b1f2c41e83a50d22182a0e1c51313f5041e09885130b1a062c59292e308ea041c4fe873d14ca269c53881c515de10ec0e1879714f92bbe4d38a71041e29144ff848b00da029404087631679299623a871f14ca10ec979843b0e3e11d488890d90385299638f903508ea122c26784db158a361c441887d0f3221349d290b3274e01b485449fd820e04c4289858d03164b8c23a842d0a7226bc07e89fd134e29f439e8a7119721e5e577879693fb04c4083871f085a26bc971847525e610b428985390e7a1c7c07e858d031611d44fe8a41a1b232e24fec71f135e44424efc6770c3d270e2f882590c3112a60d4889f095126be2f686710c2d071681a85fb08ea220c43e8799100e21344d781c5091642a426784db14822b140368a0b13f926be23a81c3141629b421dd33f04ba270a0e1d0a91972019407e85390916133c26d8f03135e17c412e8f7683830f4c4b5410782624b8c21d85130b1a070438f84750386277c0838a6514b2196c32f866d0d4a273c4ce83cb22d626a2083c4750a26163439e849303160f640838a1b0e3e11d452c93970d4a196c32f866d07962ca44f88a9122d70a1c3b2cefb0ca5041e38f887111062964488883d0f320d148548cb901fa041c29b85390a9e107c9579181018609348b5876500e5277e0e1813125c610ec289858d03821c7c4ef89b3133e0934438883d084a46024efc1310a264b8c2c6873d0386178c21d81c108ea4d3c50d8ad1049a01b421289dea69f144c2c6818b27454be61e58a00838704c4971843b0a2616340e0873d25c6273438f85130b1a062c5938883041e1e6465c80fd0a6e2c342a790ae8383062c23a89ff0e7a269c53c87d914e221c4441934f041e20f43cc81c1038603f418c8539083e4602915c06d25f127ee2188534838b27ec51f806d09460714348c41f01fa14e221dc691090204c439e85130b1a06a4971843b195e4ea438f806308ea4eac9b989cd118a48aa9d5c06308ea24e49158b26a6e71c7c9b953a98fb229c49b989a6a73b0ffc1f3522ba002296419786a5048a1bec32d8aac8d2304c439e85130b1a062c59292e3273a144c348937524564e8e38f8883106a1e64438883d041e32e407e85370a72153c20f85c30b362c341d191808d231c7c43e884d0e62144c23a869105c24e8c9d2936d274f282c4e753a594162ca29d1c5130e5a1c6424585f51e051a4638f887d109a4c0434890ff165e177c8b453a1899e4e7e26d86faa73b04c439e92e308ea1f649a78a71134e0b849b9539b8e5a4ae29ccc6b114163d9c8c64a3994720c2a526ca471492091c526539385f248029a2cf1513462b12123c599267504c639e8131268a091c38f847515c62bac44188251d5e2b7a9bdc0b7016a4dea9a3c38106694d160988a52a677282c7b390a2a4372cac5898eaf163d479e90d91e710814cc62878a678a1a2c0a098c73d026128e62f88a388bfb177c30b45218bfa3b220b1c52114fd04c6123813108ea2c7c595934714ce058c537530f8856328a584c88f214504c639e813094cb267c9cb89cc8263091c0988f150922136c24784f7158a11d4532871d16124d1c8884b0996122c7297dc18b05c20fb2532c71d14ca058c5848a6ca4f710442e14a6596122992888c87d268a2ca2851c6b10e461cd2521c50f19451f5e215911084a30a1c97d41318262091c23a87d704a2290a535c3a11d91094638e82512731290e78a84750e3a28649cc824d14b22ab46a186a50d62196c58e83cb0ca60a1c54747d794d21c740b18a6b04a3178c87f887d05c23cbc52141638e3a4c3a098d0a3048e49ec128813113921f5c900838125cd04c638e824708ea04c40b1920107024c3c6a1c3d113dd094618983d908ea350c593825115a1))) (q (ReplayFast.packedGroup 6 0x296e4828131096a12bc02e86f90de6185c30f85f104d24ef401c803d05b929560ec808301a20622482d3c114da241428992e30346164426c92fa920b1cfc4828a6d085a16ac53893bf279629540c5937b07da3cec78c8a290ada4cfc3738a7f15ce3a8a52ad3cb277e291427493c914aa296c23b8a26a7934f2453453cb8aae297a9e4cfd10b2e32ea9e3c975079e28b2513c5c1144e15f29b9d3730a6929b69d58a6ca74f4e9c2c853c589b216ca9e1c66314f94f0609083a89d2311dc74853bf8b36166452a49ab93561c629acc0af06152bfe9db83e914df07d40e94a6d8e7e16ac4d7890514de15b429a853b0e2e048430b84450dce29b2537c5ab135e241408e85390e2e185c22286e71e6e29b653f8a6914be2b9c57f8a7c94af16ac5308a5714da4d6453743eb80be01841f551b9813a029c11491b8a77b0084757c19f26f5395e7578b188b7728647e88a168b7316e472b85bf1b0116e62dd85b91af94eee6bf8e550b7a39620c0c21b03b203440c04d5d9aba104c6da53b987960f4c4bc53b783a6075c06982289e7704740eb8f3b01054ed61e889daa6a34d4425a53b3869a0c2a9d8c87d1e5e3af2482c9052757144c0d1859125c64e9e26c933da16616ca97dc42d0915460e23b868e9edf17c438c4eaf8e3e2cb456884771edd2bb623b92149227165c65d8eae920b244c216841f23061c7c97d890515da4cf42ab8b02a67b4cf4441883509d217049d1c59b16054cf62168ace95db1c7c2cc887310fa1a3c4298ebb1e5e11dc99e842d15b1241638f887d1d76241456784e924160194576898b023a0764581820724ef166c2ab91ec95db158c57649058b321a3c851847715aa241493b9137150d4bee489918325f62c7a7c2c8830b36155c7c252fb883e1c7c2cc887d1e5e4bec274920b0b8a019410381d5031615ec383936388223e8a97dc42d15ad4b862f386b122b24632489c91325c12ace439875115654b8638f873f135e2c7458f8f238bce1ac48d5887307e2214c9704913a306244c97d85990e3e21cc43e888310a63aec79788351e464d8c347847715b24cf635487350e761c1438383f10d1615ec170933ca6c71c7c44188350b322ce456b84ed0b8a17042a781670a7604744ca4f239e4612d427285c10a9e14d429d8717039a3c6487752fb8b321c7c4d792fb10fa3aec9b1868f214611dc56a53638e3e21f47978599166a1c8c7d183f107d2062c7e88b129d2313a4748534f8e5a0a1c2f686730ca14d163558f1ea60311dc99d52fb9e4612d437986170c3e1c5c9d18f18a5bb17c42f69242a18f167496e4e8188ee431c439887d05c2214c75d8e8107cd460e39f918316314b868aa868aa307244c8c18b2b25c211dc56852e1a6ea1c7c49c911124ef19c499f85ed0e5a3c6438c805f1d6e486e14591dd8caa19448ecc4df0881460e21684b500ba24e42168f230de6185c30f87170e263c640cf8f489227244c898c4d9255616c4859c20307d1244e1ce89128d1f21f4797887310a616648688f6b03161c2c383868f1f4629961708a649e8f167439a4efd9dfa09a2765c51124ed3a061f887e18d521a2438287368f7b0dbc3de87e11d560c8c170806507ce07641f88e6f840e105a657c71f10e221cc3e587bf074a0c8403291dc983315447a34ab386de1b8a54ecf190c3927f61268f00841b166c10649cb887a406a4d2c4e92419268640c882092271cfc44fc73d020e227c53f490d9cde3a042268c18913f041c21d871f08ea3b2c90d481d8e5e1c6221dc73d020e29fc38f810702624b8c21d85130b1a062c56b89d11656220c3cc8cb901fa445c2a784e9255d12a637a83348877243408381310a264b8c2c6895d09022c94031843b095212ac010881d14fe107c289889f272a4c4a44fcb3114422cd41269182903b06a4800889f066112a6098810725c62c94289858d121a2cac29c8535024605ec0bc8efb0952269452d820f0b362072254c5130a7212dc03280fd03161c7c8ec89d08877257421684a9135e12dc7cc80a301aa1b4c21d86fa921b04c4289858d020e4b8c253853901fa26342a784e503162cac55989d091bf0df416a428985120ffc1e0443b8cee058a123c24d0875041e39e8107048e123a460c3d31315229e3e587978e1a0e92123c107048e29a4538813113423c5423a85990f2e237c65788a700fa480492f83330dde1bd454e82372676194c53e48a7995e29a42cc89a7114e27f410785350a7212dc2a780fd00ca170c89881c68f2f091c538810714d216640988475267629f43cb88c10a163dac248882509ee220c9a287d8918329c45348599121a1f6441b888f226e28b49ca93a68f2f04c453484750f2e1f6443e8f2f1d5e297a123c131020e268478a80631396091c4608eb709220bf405284f72402497c1c086f50a5a4d8a460c9cb048e01f409881071342018c23a88c11226497c20f8a9d09220bf405b80b524020ccc1f68d61070209140c58d43230220e4797884d0afa16649d2491382623b549b9898c918304c4489807d134211d458d8b270b32237c657833324be2a7477e8f1b07ce1c840c583f10e7215fe7e290d0848f272c098871f020e268403184750afe124405b80b51d6e091c460840b26020f9a519c3f7151d230624884db0e2a142c78a84751b0e283c1f888c125f62442507ca0f07cd) (q (ReplayFast.packedGroup 6 0x2bec564859908ee13a47c08a268a4724142bb861b0316148c2ae8f31159a4ed427490d716013cc62878f3127661492291c523159e148c9ed45eb909e3aec9704523920a186c9eb818b0a1e16646a88821104a203c44a90a30aba17ac291841f135e2b529ebc61b03164f5c567861b03164f5c9edc42309d2435c58153d78b32354440f88310aba17ac2e084ef15b135061b78d40a7a73c641d353cf9e5e15ea71bc66f1c6d435e2ae90d71e394ece07e83a89e83108c274855d1e824a6a9d2c821101e4a6a579c4231945186e579861aa3071aa456d5045a08a1872897c3ed225e0fa28acc36f0dc1395e122841f0c3d3586422885e8c373c64217861a99770da43704a9d89d64482530c86110be213c75d87350e761c148ac4a578d5228e641b888f0e6910ee21d8905147215da527c837111e1cea51cc1a31471293626c848a947328e41f64a4988463c72523c4e50b2a170251fc41123d924ee11c93b2926f17b430d4497892e1b8a3c8d1ab0d62179c8ac4577887615dc48288e10f2229145298a6914fe143c23b85e891c71664450ccbb1ed51e464708a3f148e29222bbc8a1087615da2f4c42309d2148c24e8805102115de48291830aee17a23a5c50f08ee157421187908aef1c7c44188130aee2b3c2ae842309d214ac8b9920b01fa081c03281d88aef1c7c43e8ebb110620946a885770bd7157451e45778e3e2b5c543868f0e4e16641c985770d0a1cd22f4c905230606dc38f83d91106201c409882515222b4449d893714ae2c645958e570726108c3938ecf1d9211dc25188e303d217ac2f4802b01fe064c3c5874a914324146b088e1087622845268a31110620945348d511486062c20f8af31539293651f8a4794c228f62118a429143241451e8a47149e292423b859909d2228452693cf144d358621d8d609caf2b4452b8b191d7a2caa6b0c90523061c7c72b8d61274a28e69bd8303085e28e29e8c1d303ae034c04153a591062094409818b1aa22b3c2118f1d1605358638f8883104a0fb41f3818b07e235445678d61084615749e6850b1945395e38f887d109a220c412890515a2295c58c8b2b08ee108c75e93a51cae4f3e0c586711939460e38f8ae315d62bec8c18ac89e633cc46a853cd8bda45a26a8c50f1aa14f262f893bca76b108c56653838be2096430e51c18e4e1cda7a8c36d22413cfe1b6831c9e6b15745484d618e3e2c7c8d58b1c993b2bcc78c861895e717c49bd4a5b94fa199c4ec4a579632143c57548e38a522baa470ca710aba294a459c3cb276922a61e889708877241445488e3034642cc2d984d3090212cc4f285910a2e02c4055802107da28a439f8677201e0fa437a871509ba138438b8f250cb2142c1f8841f0b2a10ec07e88b314e2294c89c8a5e91673e042b392e711c222cc295880d1062170420a8beb08a638b24f2c4d3090212ba471d38325dd10ee4828f811152068c0e981d7040e10ec20f911b25de16442ca81f70a161c5438b85b307da4dec1f484dd09c23c9451483f10cb21cfc33b88e114e2450452f48e19f02159c97388b31e7e148a459cf3513c910ee45481a303a622a439f8c9d042a10ec97784af09ee16ca21dd3c5087522be02e8063013a02ac8e048ab8a1a328a454ca570b56241452d85670e7e22ac47085ab120a1cfc09888a90ace23a445988ae91c304c49ea8af307da067c0e481271ea200e401d8186915722a4482856711c622ac01c803b013e02b44708185045122ae39f89050ace22ac45748e394b6295c8db8af30b56241439f81311152159c47183ed1ac24f7c9e78f509ac324148db8af307da067c28c83e707fe238c2d5813111c207647a893bd1ac212b4812844510b9295e4828f810ace22a439f85ab026219c437986e70cee11142598a57201e4efc9accc1d1d0a114c74c4f819f0215749e44af394522bca979c01904860c0c05c52a19f0215744bf92a115bd3e069e68aea9edf074c8af818295e74d649de48a991522bcc9dc48afa37216ac482873f02624ef400f85f10a32049c38c88af15fe1cbc9c88a29033608dc1f38d611f2602dc655c4410ca52bce45485ab120a1cfc098856715e622ce4558ef3115e32ac45993bc9957017c05380a925e522ce087801d14524e447c083ed27a6457c0c348af8ce21bcc39784b31ede01749de48aba36e4ef400f85f10a321c64397933f1e3209648af93d0915324142b393d727b6005c09388af007e00f401d85ab19564c2445488ab1166167474253dba7ae4f542d589050e7e04c452d93bd003e049c39f8aff03364f7c0ec9025003e051c28c939b088a16ac14493db27b94f7e0e5822909fa12ca9eec56703b212b442e53db8de61b9c27193d9896601e405c53d78b56241439f813114b6159c7a88019007200ec9bd93cf0392061a9e7c03b007206127a8d3cf1de64f549de8f6f1f02043c7a8939114524f4c1f383bd030d4f5602f801d26f54f4e78c805f039a4ef425982591db93e0610a8f810436072425983e907da13dc8b84f518de619dc30784b30e32403c7c081cd1ea2061a9e7d1b7277a007c2f885190e3217c49e78619145209641f383bd27a306140c0804ea79f1bcc33b84b3201e06240c281cb1ea30ef41f44c9d9ea208a40598a3919393d460708f50a79b154c58353c98aae2b7a52dc5ab14b61cfa536c1470781) (ReplayFast.packedGroup 6 0x2e424085a725dd4eae41f92f6a71f2bec9878ad69f872c0c5f68ace8b77143c2888ade887713ec27a80b8820f16ec21d8107164d2c262ce938e959b20dc58441078b7610ec7e18a790e3e041c9d58acc848f1c6c12349b78cd22cb22ddc5bb136e2caa991c71723b9283e1e9898e936f16ec08393ab16324c8c50d824d160e4dd49d68725136e153c2ad898f023a14dc29d8715083e460441c8ebb141e1ce24dbc5bb020e4eac58c9323160e144450d9375275a1c9412693170e72428c1f889b716514c5e44788911076206462a93172301489e75783e707d23c940cd9226a7731aa41b793b50e694e3e288888326ae20941f8932d0af524762fa82810ca9152640b8ebb0a2216742a48739025a2472991c5bb1f8629c27e0cfc10a914bce387857aa2d70b8442793a6995f4e549de486ba7724f1a2ddc86b0ae2041c7e1871b25e621c443e8f2f0b324f741708caf031616ec2bd824d0a161c2c8b54caf8e3620dc44783e907e24d5c39c8a170e1232ba97ac41f0a754bce38d93df14bd21ae97981071f864bd40d18a6914322c7c581824d0bc6166c39283d313160474991888f112221ac41d88192302315420f853b0a9e4e3a991cb1f0e72428c1f889b7163921ae38d888f11224fa443553178896151a97ac1070e360fa49d583f126322c0a979cfc325e6041c89790b325c64422979c1a3221123064608a689f874f04083457da30211dc41c8f2f0af9283e1f88a0e8abf102c1af835b0ca5041e21d8107164e2bc438e8837111e157c566cb1b27be2c322afc1a307d20fc47dd8b0c820f041c50d855f14e20934595932f1f8526de3968a0e90b30e4c3938858820f1c6c08389b714324f7c50b49b78e363f0c43e8f2f106e223c0838acd163e35440c583e907e226da566cfc30abe041c38d887d10e620fc7978acd0316354497a8a68959b157c083871b07da0b8441b888f07d20fc47dd8b030b323e8c3848caf2709041e38d8837111e068c1f483f1020e26de7dd8b12820f068c1f683e907e21c6c7e18871101e041c48a93d10b2a03f489c8acb08563e8c3838528820f157c9ea8eaf03460fa41f682e126f600641208f2507e23c6438d89b7020e100497984810b224bbc2ca8ef509ba4f846c386b1262e2c42083c1a3225e42cc2c781070e7d157e2af8b2b26463f0a3c8c42b207e4b522afcfc30f221c6c4418825159a3d0c4c5855f04224e8c8f653238e360e9c12293229f8b16646a88fc51e893f0e575871b1f862b8c9ef8ade9f872bac9ed8a530346284c57d871b106e21f49cb83cb111e213432d8a8b07da4dec97082e11e4a090457b93a70e5a3f0a9edc71b0f222b8c2cc8f4327b625faa01d37514e1500697c89fea7ff4c4c53f53fda6d62912884d10914d12ab638d883710fa2ab4430884d0dc24fee18a93a68c370f3c30d495b92b64e9a9fcc2e10d4a1a2a9fbc24d142d3cc638d8f30a7eb0b8418e53f3903215224d0c59713414fc621c864e934326842bd51eba3d6217a414c09b105216929f7c47509ca12ca258c71b09622962963c66b06e64b1c62a53ed8e4a14442ce917b0e713abe00f8eaea76b178c447889310761eec427875123020c8c34493b50dc54fae41e92f6a7d3142c0e253e787261cac42c53e58b2a3e8a89ed13d0e714f8e7d08c54a7c34e9c7b3873a87230e4434553df90fa3cbc41b888f1f764c2c7e853dd8b320f9c1f683f103163e8c383857aa7b708442b191ec959b2b346a853d786e619ac37044b188ea0dbc38d87310f820c8c0328eab10e620fc8c08687083e12c455953d3883e182a9e4c66925914ed6032841f08ea12c28a7d14f0b854ece35493a6995f09346574a158b3228524c0c5990b3626028c8d191274f178c34551a1a3424dea48ac1a3122a163a9b7c1a3274e434a976ceff243149a63e08842a42b1574213929a8963139425851c790e6178c8e351e7843603924d0c9a10a9144469148688a06700fc81950d78cbe452a7acc18b1fa13cc69768870993b3cbc7e8471188ee10ac94d87111022062c429936f07d92fb621588aa95c3205c43e4a278e364e5a482c71b1559238e21591e68a4713ac24e443b8876148c3c8c1a327a51a3e05a85028c373d0c4ca45eb88ea3d622bbc6e110c217ac42f4523920a148c57585231656148c2bb873f0e3a24e4347887d0ce23aec42692e11651148e482852315f6148c2bb890515c61cfc48285990daa2464509868f1e6219dc37386f50d62428c4f3888f06d22d6441b45238a4615dc30d8b1f0a1e157439f93d50b32257451093c90d1e19c433b86f30dea2cd44fb872306d21e4494d880b1d763cbc39c930b1aa11e4633b8599083e2b84257861d201e11d478c88e32556117c5f6461b8aee148c39f861b0e3a24bc347887d0ce221343c88b1c8d1f32740cf93d527923b4430c461b8aba186c379871d0d1e290c410c475083e12ba30dc55d0b324f5464e818b1aa2208440f880f10624a6c2e0841f08be139430b92692791148e482852315d6148c58c8b2b0a46186c568871d08ee3a0488886711659186e48285230c36062c568847708463e043884523920a148c5138ae315f6435c23b8ac8a1af166490a933b1e632bdc3388afc944f289c9ed8ace944f289c2bb4acd83164f4a513c71d0b3215747a091ed04223d0c4be4523920a186c0c5852315c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4c8905307807602b4982c409078145ae860802122d60684968c07703a9489e86080b900ee48c28b5c0b9033a16a4010915f8a2e163289fc5ef0d42136c39e90f704c61b1c33f421f80fa48042428353071e028410f9230a1ef0ccc30c832f00ee0d4c9828ee0a1eb136c03187150a2e008405792510da11ef618091130f7942f62ae8e6c8f7b17bc180869d0d42136c3de84889a4f099c1318d23916642f2584ca8106e627623dec5ef06021a84031869d00fa480419983530dde098c12e838f013e037c388c021033e075230dc3ed07ce066c7c946038d523c7a144c1070e7a07242a786031a4e4f045898b390cd229fc2ad8995023a14ec20f8a21049a0a243de46038392153c30d8d230e362c2487a81070392153c693861b1a464f543888603280a501c58a824d0ab616744cb811d043a14dc29d81d903a6107c256819b277a46042ee88390b6a101c75d84e12146361c59b50f5a782349e0e4854f0c36348c38d94110392186c2a78d230e36349c584c6031612285a693c61b1a4e0722691c1070346348c79483ed26f60fa427a8019260d349e2a790f521ee180c6939406a1ef041c0d190f71a463ca41f683e924e213d49834d2383460fb49bd8d2306064f1a87acf4316fd3abe2ee8e819df212ca2b0c56115f9186e083873d0c3650049ff940707961c4454c4d278e364e5c58486691629348e08390b3042e1772657c50f1465186e9e0916b0c362884511913f1401186e30d81c9278245ac7a187110ac315844cb4b7f995e15845bf4caf95be156c4bf4b7f8aa6261230dc61b152d298685683e68a93349c5c484531a450726083873d039112c60d18590839312c438d81c90a92504425881c90a924f3c530871b1d0250245bf853b083e3bfc8c04b7fa79e072425885490e363a0408e940a8a93041c28981a3195d07269e78a61096207245108a7f167209341e98995023a14ec3de8669083e0a2641e925c839312c48af90f527aa298408386030392047410e85370a76074c0ec94050e2a107c256819b00f24ef42ee85950b6a101c27080b71b0e0e3433c885d009e09fc1e182d707e209142a4918083933abc53081c90512074c0ec819b204a051c5bf89970e2225ca144c1c9020e12c48af90f51d5e4f545309227033607340a39405277a0a2421d85dd1f2a12ca913ceaf27aa041c1f4937b07da3ca40ea840107fe00647929171028e10ec98485dd09ba40949b041c9820e12c48af8eaf27aa298410f8217028e072429b8715244e0f1ca028f7d07fe4ef421d828b088a4d820e4c107042e087c9ea81c907d24dec1f683ff00323c9421d83c726123df49689360a1eb041c0d192e307d24dec1f68f2921ea169c00c91709d032a045348e811489457e25893cf14c24ccc9f0915f10d604740c153e1a7c2074a999c107043a21aa530c1070e7a2982903c723162144b69198974995f4b8c896859094c3041c53084b10aca3abc1f483e703363c940a383c127d1298e05180a1081529862588107279e1c6c2ea85cb0bb24b8c9f493fb240e504408381d914c24b8ca064a6187fe1004a02807922fe298465785390d9212ac22284e294c30ffc971940527aa0fc42968eb7095e11d478a93331b0e298c5308602a40f041c25885cb25c61c6c903940f28232c7c5848b12a81f12c408393cf281b159438d940728170f4c4c5897d1d02265a657d3d5195d502638d824d142e2c2450c53fba5c60fc49bd83ed03a60904170852f0e324e5439092d10d924fec531540795021c444ff52078a5e14cc0e69206a80b25844ae871111b54fee8c886a90d622cda9f4c4b1020e4f3c2b2886aa76b093412589d68a934ed441c854916294f8608e886aa7bf178c34453cfa78212c29e4c65f166d15263928548a76b19a43548c551f421cea530d399143e2c445308b36a71f0d4420553178e5a1942989d047074d44fe3548da51f422b6a4e3c6a7138d3f0e511824d15012ab641d913e922b109c9e448e387a6294a388c6690d522ab2258c4b122d6238c7e185bb0e362454388938e922b2c2456548e3820e1cf48b588e3162614349c748e383460fb479282e126f609041f483f122d6041c48a85950b4e122c2c8850b0e2a4f8435286b10d522cdc56c86510cb6238a8b5c71b15be45ac5848ae2a2d72bec56f8725020e068c1f483ed07e20b848c886a90e7a2bf288fc8910e7143d60cd90b294674f3c43e48518e4a3f0439a44b18e3612c45898b09163e068c1f4937b07da0c0c9e3840126262a5c30d8a7e8963041c39e871b262e214430185bb09622c2458a44b18d5212c4392916a896312c450b460394322c0c590836f0e4a1aa43018a69049a4ed439b83f107ce0b8488f93a68c072c0c3928a191d5e180c1f88a3307d20f9c7a1819b1e4a29b2301c6a906de1cdc89193b4896312c465186031559214698b810703460fa41f682e106ae4f1c2d4821721a64bbc0e9850b08ea03f48528851101e43d29dcc7250e4e2a3298bcadf14262bf4392836f21ee2b8c2ce93b9048a09341d38a52a1ef041c0d183e907da0b841ab93c70b52085c97781d508ea019485290f7063d298633486a90e4a1674288873514c2223c98b86e1109e4fea8b5c59d22f61cd40c5888f22d60fb28bdc7250b3a14448bd8734a7bb02942da53db8d52470a9e3d3d5020e068c9bd8f290032) (q (ReplayFast.packedGroup 6 0x4e0421785b3279e509450a53cf81060284299852d0ada4f449e7858b1ea9285650a8d74940b085410081869407280c3588a04a867288450f8a0713fe284c2f38723072a1c7c4375423a862185430783e1201e3c9418680a3016602dc04185af095a43bc39e83a71a464e04a1187150b66159c7c0858b142a4d62a18c6e721c14c1650a8a1a87c30f8419486150656184c982911b043e4e8497d421f843e1a72982c3e106561854194825d04ce01f4807805d203e1cf4691842f2862047498286fb251a00849e7813f1d6e03ea982d42b260950c62b688c926b54c16a1886d3016a3c0c09f9304a86302bc1af941da83a0082a17c5ab0a2650a272dcea51cb61ccc750542d8da61bea5fdce2117f60a8c6ec542b86ba0a42a14c5ab0b2206742d984e109a61bea1b5c34906d549fe27085b301661b4a901c1cb039a0622743c0351d0d0f8603e805d24fe0f8488d92fb091e02c405b80b509b2144c85584090b1a1cf40c581cb034200842f886190dea0cbc17091a30e424e046ba859b15562c4458986b1240550962898591039a445a9ffca2927fe1bea1f0c3e1074e22a2a11c3c7284e0f0a9ffd07306210f861f0832f06f6508408e86f50c321c4c2f8829127fd505e010941b282e138a9ffcfbd27fd506e01080b9042a06640e954178b5606842c843e1a4fe01f4a0b82e1283602dc1888a29085e1cf408e86f30756111427185950b56144c2c891a303161c841f089dd07a228ea1f0c3f50e723f241f0541ba4fe2bd403b900f00ba508408e94230a6e1594a10811d00ba403c03b927f15ea508c29b91b32836162c03b93ff284a074c0bf93cf02823d52a13c35703fe1022a12c173242e0f02a0dc5ab283616caa11c11d1d6e14b417b80b9042a0622a10c07d085d507e55d86b115714e8e2cc93a2a4ff505c2f790e10d3a483c39e911b23660bfc93f80b1016a3c0c9ae90cd0ada4814691941d827e0f029e7c1cb01ea05fa93fd11b00ee403c02e87ff279e49fc85588c8a4ff02b401d911b0ffe144c08e85b30b1a49fc0bf53cf8a2602e49ae819d0a664f3c2c6541b833a08540e95417a82e5064377832ea8330d6418886e71451505e2f786e70c31504e07281d5033202e2973c199021e08540e8513f8a2216747a54e1f9c3e1aec10f82ff05f61ef42f792e70dce1bb430b861904c6099c19490830522018489f935b0072217289fc53303b2075c0f890511eaa03d489f52e78bde4b9c87d4d81948a29c45298a691b023d02a02c1d903ae08547aa52e78dce387a918c8e1281e1574973512d9552108c54d4e1f843e1a5c17d85ef225a098c30e86190ce61b4426a84e1244e387c2c58513085d489e03e84b29c3f087c3de82fb225a17bc13186190ce61b4405a80b10c3a0bfc0308e1f064e10bc75b8f030e7e045c91885d90a6d387e10f87bd05f644b42f782630c3219cc36880b10c3a0bfc03082e10d4a387c758842f1d6e3c0c08b87190e420efc07d818b2406489a70fc0a50c3a3c0c2178515022e14dc39f85651c3d480e1fa920307c14fa647083cb1e6b3cd454553bf843a1772919c723152945ae56d94050e6d387e7be82d49b0329a46aec59d14bd337e4c5859d1309261e9dd8cdf1aba35d41d193be9307103c2088d72930326044c3859d130535d66ba840f082a36026bace1f082235d2896d12d27d2348c08d9414a25b087c17d869722d617bc30c94170c3a0bfc0309419282522a689692331151506600b867f085e3adc9e6541780fa0cd47f684b2a82b50541e683cf12e150564bc83d513b5504e2f7916b0c32087c03082fb05fe19fc31d87bd260e0082a08c9eb07a2297aa07c9e707a2294aa03c3f7280b0fd454253e98bde45ac30c821f00c20bec33f863b0d8a1ef49f48077280a501c39f540d833a1642a05caa9155e2a6c7a08ab4a8130fd41ee8fc90e75489e9138aaea80f4c1c05c90c103a607ec0fc83c0a7d30bec0308335071e027c9f45405a2d64ffe1d68d22a7f72a3c5438a8b1e822a428b5c21f05fe0bec3de826706524fec8b55185a30a0afc15d82a9178d4fee69193ff0da20a4405a90cd078203bc9fd540181e61c629ffc72d26c14fee0eb80f507814fa60ec90c10e7d4f8605280b504514e5e027821b00a12a9610d8aa4a6c34f3407c80f701e60f1484381d0a2d7087c3de826705fe0bec030916b26c200849cb9250a7ab075c9de8126a79f07dc0e953bd83aa05e40eb53978e5a348a9b0c2670c7618dc6918fbd87863ef42045227a2f62aaa8b5c21f05fe0bec87bcf030da143d60b981d2935708a40e8421f8f7a17bc350806309b643d430c826304ce097410f86bb0d7e0a4487b84890dde0cc48b58077004202e40d085170b1a3bd410089aaa2d74c1c69150f78dde480210fc21f0e7d43d62f786a109b643d419786eb21ed43d610f861521ea26bc39f50f58bde1a8426d90f50dce1b4289fc3c11a4543d610f86bf0e7d349e11987ae96a70fd445e421f8bde1a8426d80630f7a1cf487b826304ba087c6938b53091243d439686c724a245aa87ac73d09b6122487a80630da202bc01081a10b1a172c9ae90fa96a717bc35084db0e7a43dc3de8263043e349c12e865b227e1b4431d9307244e2d4c38f83d113de27744f5933387ea4d5a913c06322d52d4e133826300c6489c5848a4515020284275838f0a0a) (ReplayFast.packedGroup 6 0x1e4a428c3e110a228162f7861d0c2e3f74a2548519a464c1ca1083e1135e403c02e91410c3a1c5c38985f111522814428829106b6008409f83c4a4070d6c1484a05a01e28128a0d42107c226bc8078269046e480c428c5671a464e04454940f0b7645041f883f507825104555941f025a2142901c269046e007c807945b140b159c45492030b1a28149e2d3c50b21516e69193810a161c541e183c70ace0fc40ff81472283503c0b1871d289a03f4a2c8189040e4502a2ccaab142e37ec52f545786be1b4aa2ace130e66383aa29c543232951462f790e10d4208e4a1b544f9e8629b2a26c71d21cd512e373869ca88b1bcc2574be997d2389c2268e2aa8431cf487694450bde17c403e805d2841512678180210a0602bca1654478896302aa22c07d07c2017430e826704ba0ca410f9421a702348c98380210a5a4a3628b81a122fe299e52685908b7716ec533517f8b16163424581a11e052b062dd8a6715c51d2e29693808d8306742c6461b82c6183e30d83d10c1d186e99d89f48c1f4cec53e452da81e058c29683d1148a1d2c534452d93de1d2c4f043e187c21cf4a10842d0a5a19c430781071fe6020c35d8ac08c1f19c499f873d00ee0974194832b0c1e1b0c36083ed07ce186c0cd917f0e5a4942296d421085a0f8439e805d0a5a041c04185ef013e0284052928d09121a8497d8307024242ac7688eb7284a4d6a946c1a30a2616cc2c6452da84214b413390aa8a5b0f843de8077284210b439e805d0a5a511412e83290656511c37d928d0a063adca21544787da0f9c30d819f07fe3c0c36954458a5a0f843de8077284210b439e805d0c321c5c38985f12886140ca22832f07da0f9c1bd819b2102102c14883c6a88b0c9c17c942ca88702c478188c9a6b6045ca12452d87c2508439e900f00ba185437a832f05fa14b49ad803b119204740c2452d80ba14cc29694250042234c1e888e8a84b067c07d81d302e62bfaa10c3e10e7a446ca12933f28420ca4083943b8d764382a10d11b0e7a407ca108106a84b446c1f0873d201e50840838ff321c250943738f430ade510aa12c3e10e7a5084083911b25f743843738fda9d17066c200821502820812501c9e70aba27c21f0c73d07c11e4e08a8ed087c30f842f68671267e01745018e8b1fe650ec2168083013e028405280d526b61bec00f825f0d764beca128f5527a214c43c9543b94063a2c7f983e10ce24cfc807805d2876217401f8e9ea877280c7458ff307c219c499f805d04d208dc217807928760e1c37d86c11a461cb4a1ec3c321020f1aa1dc0b70d8611045624e8b87c217b4338933f00ba099c12e942126b6494438a879294070f84338933f0ace10b42998a031fe6020c05080a501aa1bec35d92fb27a23a2ca17c3a904d13a2e00f8f55285e430a501c5670a5a0f842f6933f04ce1e4e8b48d228c1f19c437d8503016e13443298e83051d0f8639e860f07c20c4c7f9805d14061e4c12f943b287a511402e80d5070e02bc7458020a88b0c4c7f9900f0df6510e841885ca8773fcc02e842d0242020c9e8809f014a035401086fb034245dc244943aa87b280c2b7811b0752280a3c9c619286a17bc04f80af01621b4c3c94a038c1e0f841898ff3201e280c2168083014a03542d786fb22ee3f6c42e8313010602943ff935901aa034c29993d10b0e50f2a20cab50b362aaa501c60f07c20c4c7f9900f140603541c380b70b5e42ea109c6870425280e1f083130c1e3fcc50186fa8c1f1bd430a83a70c1d50fe426868a8c1f1cf41f0860f09560c4c041935901a6029405085b3287b4e046ba859b2821183e3078d22a79f0c3ca1b90e08c1f0f84189900f00ba183c2168083013e028405285b321864f3c9ad801f1eaa3cec4544dfb872a469a4c3c7f31121183e30789871bf60eec1ad871920a210241488203003e163c28c4dfb87c20c4c4c38ec50c2a107c7c085671bf6509c651850d282150e61e889ea9bf738746dc83151bf5509e1fa8aa8930f1854307900f00ba261c2b39307284e090c0109431077a22a40878184a8630f1c07b8718a84f4334a1381f5030e22a29acc0a3014210224c3c6150c1e0f841898ff3201e01742b3842f00f211147c0938107824c1c1e1871528624d641218021027e03bc07a81430b2208a42d58986a6b30c3405980b70b664d642c593a2a24b0fd48d54a158e3a44924eaca3b05d629fa1f0c3e11fe6275406a8083070e10b405b8a150e7a50e274fced11d1704541d44c239d16308c74f54398b5e403c85d4a158dea27561f08ff300ba275437d8a15223612ac26d8083245e1ffc04f86192872048476881a127a150e604180a3014210248078269046e287c4eb8a070cce0fd45fd4a1593aa0f847f9873d0df6403c50a83a704be50aca1c543b8bde1a845149436942b3f6c8bb8083085a2852a1cd18513ad50de35086bf061150d630c85f10756508e08a80209fb717bc3508fdb0c3128567f98a03a01e420c85d49d587c2275425580830146028405280d308121cf42d98d75142e166c50d49d58c2a0e9ca1194310c2a183c1f08a1521de1cf437393811fe6403c4ea84450ace3e049ac859b142d27562b38f811e7a27546e28e3f055a275a4eaca0307ea36e47298bf91bf60acc4ea5307807a02bc9834a1587c2403c04180a30142029406984090e7a))) (q (ReplayFast.packedGroup 6 0x504c01c939714b60f940ea5413915246cc030814f036e37a4a09895d0d62254aa09c021154a504aa41c4e31e064a342d5546d826213649b293ef815a16ca254cd230b760f841bd93ef095246bc37a842f0c2e3ef63898fbca6bf45742b386f926bd4fbe2dd873d0f7a1bd487e93ef0e9712c43a554658d761b0c18854598df212caa1dc1f11ea950ce0ec942d83aa03c409353e1a7c23dcca1653ef949a04c29d2c1a1021e075a638c25d0bde087c17d8ae500c2462430a802118e24b9c7fbc4f71fed4d9626c92ab154a0752992d28d00414c8657b86b115f531c691386fb18e21a5c80852fb89ee48227bbc5ef1eed411637986f5136a497a72ad1890622028c05b83591ca93cee2f790fa9c8f391c6f44e558a061bea254c3330952186451485ef0fed391e9298e470e66395422f8bf89bd338fc6108de919320a8c7ea4e1f813e02c42814a5b8042067c1f4498786660cd430e837b0be217bc18848a1821e40523fbc333066a0dec188461b9c3e43822ddc5bb0c364cfc33885ed2782228230dc5bb278216ec1f0861b085a5194216871715c9186e39e83e10b7622a4903811d1a464e042f48f3b130e1fdc20f85390a263604822885102c611dc30d498794b6520c38f83d107ea21f499089ea8fef261c38f83d1110627d44f587f71d4d261e53e8a5f1476166c75383f5130e1ce279dc11d020e3ceca4681d91fba46cc183915b07860f0438a81730a6d486e27487938b363e422ddc3e10b76486c39e87930ce21aeca1d948b007a1d9290dd33f0bda19c4450cd2304d21cb490d45bb87c216ec39e88a10f27041c3c94f4187aa25fa4d0d1a7162522862dd83e10e7a22843c9c793228122862dd8f432866234c1ea88b48f274c1c1d3825f1e861e4ca3e809d014e08a2307c3e903ea44ba2ddc5bb0e7a48c22ddc73d0b7517a69b28a448b7728c41f09381281e16ec2f4810702c6220c41a89a10c1e4fbc2e045e9a5f611d42428d810a1e16642f49325114136066a18a688bd34e944df45bba70228c42dd810702c6220c41b8835111e17a44d0c59b15560fd4a2c45e9a14617042748ad48b77503c9c0946d284216ec7a084750ace10bc2f483d106d229142118e288bd327ac4f0850d0bd116ee1f09381281e348c79d948d03163f748d983e5078236042dd9207025a0f444f789a113d552360d18f3aa8fb07640ea811528f9522e99f906728f64e84768547585d60c7297dd4751fb541162f790f50c393cee08385ef03aa4114083842f25f63cec04f80ad0451522623b9398a90f04748fe5485885a12daa41cab90cce2772a40c6bb0d3950963848738a1eb51447ee8489047243d297dd2fb284a444c7ee542580c60c1c75b935b268214cca12547f8b2251f602f8020a8f717bc99f86710d76514434e94799d8a1d927a0d4511e815176170945ca867512c1f093a12865512e02f806107d950ce2f78ed1004250d4183944a9ceb284c50c850f2865391e73a8e46a2e713a48b94c6da2ee1bea630cc611bd631b418d8daaa743067c08a81d6a73f36bc5268db5a1fa162c9d0848a9b5f123c2488c7189ee4e7a632cc651be631f418c8db498cb319418a831b18e1319663283171b5d437617090dc9ca7394c749547787ea0f7a6e1c7331b853a5e82c858e9ca73a5c3998e52a8eb438437484b29cf3027405483869ceb39d43998e78a8e7018c9c881a103a9457e0d0915ea8e30d341865443816e510aa37c34d06a61a72a36c5ef0dea43eaa35c42f135d518e1088d9e8d1f0284347546183f2051a7ebc0b31fad510e0528386a09f00bc827543d84720c3a7f3ce591a72379c6ab8fe71c1d502e0fc80f502894fee0fd8f54a60b007c1345253983a39d422f8e989e8317bc5504a05946228149298f4114d22abc6fd8b1ea4a7494c2cc940b07fa4fea929caaf07fa2a3a87ac0b706113f762f7869d0d421af42444f41940a1664a058fa30e121c8c8d38b34940b282450c8a13260a3d02296c9d513fd0bce34382f287c314b49e0852d07c226bc02e90f528c6281439e80771a463f7430e94610e2e1c4c2f891b305f2510ca1e4fdd80ba3f7412e83ed07ce07341ff853923361c549298eb6a1eb1cf487a5469878e0f0c0ff8146a1eb14b41f090f50c3a1c5ca32c539023a22a287ac52d1152047469193070a5a0f8402e85390a761c5428985151d6e15b411b83c728ca43d2a33c5ef043d519680781cb039a3d5429d81f9259b05fc2b64851a75a2c0c2cd8b188a5b0f84428873d0a5a518ca3383a721da041c37986e721da0ea408a9469039a03f402e90e108ea097ca328939125e4b3448c546980ba3c84041809f1da1519e0e781cb1e862bfaa31c73d0c2e518c2f78106947b2b445758a3d16315196a1181d28a5b214439e83e1135e017450287bd28c6348c296861d28c21c4c2f891b3078e00ec010813f115114b69c0807d06520fb40d1852ca8c71ef403b807d0e7a26bc02e86170c3e17c4194832b07da067ca2454618dea0cba919c7391e8a48ca502c73d140a041a428c73d10a1517e38b8590a7bb02849ee545d8d4a1a72a2dc9f507a229f2a10c9d707a227fa896d12d1f4528c638f8a30a40f1c94903512da84e0fd42dd912d19452146807805d10a2153c91883a70f263a7c01d941502360612428c851074e01743c991419e8650523c9c3a9260e) (q (ReplayFast.packedGroup 6 0x5dc1f0830f09261b5407a85671f0216ac5728181030a060c16181cb096613dc769941b066e0d841af88511c1e3a147518ea11bce3a4c313841d04252b9e3588ae707962a52638c5170342164488d81d695ff1c5407d4361830a060c16182cd03960d82572c10f0cee446c6d781d7059a03d40c243618966076427b86ed06c22a921f0c4b1026219dc2f783e1140b10b430b43e1826212c40bb8677138617bc30b861928a2446c2538483140a28f4031934125ce02e4552838507c128161be86bf0df505de25881310cee041c2f78617289610b4502856f10d605dc01c803d007e0b7437c885c82ef19dc2f78617085a270c52d802107fe10040cf8aff169e11140bb90e10d7a1bb49ec4177a236129ca19817710b9281608384b1026219dc2f78617289610b44e18a05007200f401f82dd0df242ea502ca5b0042043c0cf83ed03ae074c03c84ab242e1af487044b1826219dc4e184b104c60e049bb933f0c3e186419a80610bde01dc39e842f2892005c254941927fd12c639e84b0919317b45a744b1826219dc50289c30962041c51e88c9239e4c92464c1310cee281425889c3119217b45724b5d916e0f4c4764ae5820e28f418788cd1d6e041c5728b4f8e5a0a1c8ee4ae58b561c643908851280e2d3c7d140d181a2020a51ed307079123260988677140a12c408388c9260e270c51e88cd1d6e00849ad81170a9e14e46da86130b5611145ae8107061e1c64638872115ca07641038851169e47b47d183f515692d3e38f852d169d36d633b89c3119a008408b8b5d1d6e28f46da4b5d9c8e0e145ae48c9826219dc502886b023a4a1450281310cee1cbc1e489c31c3e184c4644e1f940a04c433b886b0962123c1e489c30c321c5c6dac11d0a6e11144668c7115ca0b7c77781d898e30e141be8c70896304c45028677138617bc30b86191b6a144c70f84b128a24c1c9ae9341090e14cc8af81a10b66050c07d44b18a26473c25892e30952121c9f74e1f940a04c46da91cf0cee17bc30c89c3079221ac9ad84a900420474a28915f0342121c8cc85b303a202840414db58cee17bc30c89c321ea3f7403084a9007200f405882dd09121bbc8704a05a8d62812672c85100dd260e4c18e1d082a35fa502c73d026219dc6728a051b6a3e0470f4db5a73e43f46da4e1f99ca041c5188e5280df32547078e3b1aae3964060806e9b6b50a46da4a05826219dc672810706fa28142178e1e9eef0fd47d14e5390a2481c8964a05826219dc672810721fa270c1e493e9140a28f4946947e99cb04c433b8f3a99330f946ba4a3d8916123c9468f02940b281451e4c21851a515464c87331841326664a8ce518391e7e72d8e531caa51543cf8c2198423264672c3191fa91e7e1a587330d0e32543cf8ce49cab2fe422c8e4a9c8f2b940ec93e101462d7270fc61f0c2e0b047de4de987820b0430c8dc58e260f126e1c5f104b236e613f824298e31be4377941696bb020c9e881d903e208a2464c8cd11912bd65ae8fa295cb020c88e8c6c931b050420446498c921c624c3c50f0a5125de0bd82dc8e230fd44bb461b840610222ddc72d0ca90f8602480e4826316ec8768130851b36e46e18dc4826316ec1f08131051a186c216898704ba12d403184b715ca1be438b85ef066214e457a93028c3710b425b84f9096a1ef444f898d255607549de8fa707d10a3609885bb07c2186c99f86710bda097469188a90e5a047492891dd236e0764388935b051a08540b984090789308ea328330936b1cb4464ceb70e31186e09883e11192348c4549307023a1cf430d81d703b214e410a874b8a2614547aa461b8b7604c446683e10e96087c4648021022e075c0ec81a101ea26d405b837b1ee6122419886fb0c3640424dad05105220f02466d1b7023a46e2464c1310b760f8439e8d2311520474a2581d703b2068c0cf85ab119214ec29c81730e2a1c5c1e283c70c2e18741ff919a919322a408e844503b24e5c3a5821f0042387c46489530cce234a464c85118451d2e37a89b489533adc4648020843f17c412e8618826316ec1f08d2302624cfc33885ed0e5a097492884a90e22087c466874b0661233655894650ca11d2e99f825d0ce21cb4928871106f651649b09340843f1cb42f6821f05f6419c9b080208e23512c9e6802101f203cc0eb44a9a8d604c639e83e10b7622a425481311a464c1c388874b18e20cc403091b3145223341ab941c98e3348c45484a902621d2c1f085bb260e1c441bd88cd06663b9c9af9458919b28a4188474b87c216ec37a83350c221854572471198e23ddc19a4131895222a40a785bb06260f840db873d0f7a4114918944b026212cc27b8edd0df21bb41988335236608e417c91850ace37a43a58aa50e211d2e4ae86b1119904c609884d92556075410a85b2895322a40a785bb06260f840db84a906620cd48d982390e961cf491892530622395405180b3016e0d5c1ac86f30c2a013c2b385b31c8d494e92990e10dce3cea929c4a90b760f84198874b05f617bc454873d1a464c1c19a823900c24d9487d86f30c2a494c552934d03b1494e2b3923127020294243804f2746494a3a5c5bb07c212a4198806111521cf43de82f928da504c87e874aa8270f842dd88a909520cc4030873d0f7a0be4a36856724620cd411c83130de61b9c03084452906) (ReplayFast.packedGroup 6 0x18126f2c71d106d377673e8ddd0c46379273ec6270c4a39f2953d2a71871416e367905b0da14a9e65a81bb19494a3694689f30cd227e2946c66f0cda2cca93fc94b11ba0934476521f804e487a933c35f0d9d495e0ab816502ce2e42929c5ef28de4032928d1a3061148c60fd83e5211d339e22b845919cd487e1578046a3cb028405a8504a38f11d42c5519587360f7a0d6c1fd0359462e0af820702c2495a8a3c4c10996321a309c61304dd3c4661a8c27185230bc7888c30a277185c13645b98b724eea896c23d06aa0a3a88dc34f071d43f607a9460a1eb02847be50d9858e013a85dc00b0022223284ed2a7235e18727c5c5ed1f15412e81282d4a08b0d741494ff7851609a27f3c02102220ea27efc71714ce16327dec4eb084a1b7c8fc860490d321a43154fa78be619427cdc84b11253e2e33986189f0722f47d092f69e8b3ac416b4e3b8bc620fc4298e3b0c0d3cce90f86889d8b3ccc2bd4e758e36471a733c03b07d203d40104e5b952a0f2c53e4e0f860a0be4083475f83e2017c0708f8a80eb1074261803700b607943b8876910023e7c3af84791f9a063c03a4de7839a06ba6f0c0dd0072080c7cd4d2f9e2a45bc2f985ae99b701841aa80b884830c3418482410d3528f60f6904a82a34a1c84e8150927317bc34e4773901a1fc2115c26f05b105e62f990b68217009401e803b078e0f22012c939004a153c01d8039021608ac4928559030e22d2085c0250e2a24942a789391c1e156479c88b4804b249473a8de70ace396c73a80b1015a16cc49c803f007600e40128d930422499c76288b4804b146c01e8e75007e02c449280ad0b66396c6f0803b1a5e00e46068de70e2a027c114822702f2053c0db8cdb079228f401280e902160f04869877307e224bc3bc905527d9396e49283c90e5a10f44a94de7816202b42d989390e2a027c01f803d0076399c7428de71a72246472d8895106a0f844628f39116a08a4a314e759cea2492764c4750d353b1608e817e9d47063c7e84e93872a0f7a73ac59b1271399e01f803d0076379c69c8e851cb626ec44a4e5b8e421ce439a83b70c5223d439689529cab1f541ee4e53807a00ec38983c69c8f05fc08f85669c774e9c12282e1065d387e39692549c1f24642a889389b77192ca154db5875209b26d7c723228d33b61da8fde99cb01f425a47d98e3e1f62433c0ef10cd04be019812e99ab00cc7c14c2187624b12573c057232926ae2e0913b0e7124861c0826105bd242638d883691f7082c2fe48f181c23eca3cfc5650a6d1e561b784168bfb143c08185250f2a3d3a258c35323150f8610785c2830321c4407852519460e8420f85fd1d9105de2cc8f4482631a74762865880df04c47ab8131096201bc03e8263268d01be39e8131096219dc4e1817700de10b430b87170a72045c0a18a3d0041050e02e8063096901be0bb8a3d00de04c425881770cee270c0a186170e2e1c4c0c0828d0042457c4f285b3040221ac79e83c4851b017c0318590830312c40a189af026219dc30b81810bde01bc2b79351204a3e047338c01288e307a0c0d15d1dbe12ba0a1c06f026212c433b89c30302050c38b85ed0c260a348af81a10b22446c24085b303ee51ca146c56f1f0216ac22288511d423a143cf84511dae3a620ccd0510789050e0988677138612c403781810ade050c28b915f03421644253848110d62d3c2d9844501423df442e4143826219dc037886b169e3e040bb81310cee270c258806f0ade18640cc828d030221ac0db83e101de050c9db43e18ade11142d5867713860c3c30c83e126b23df4428879f9d423a1422c8c1c87c316ac4358677078237a46768fd910ba12b4672428d8cee51eca28911b094e457442e8f7d01b207520ccc177026219dc4e184b100de060407a81990c32006c2b7886b169e111414683c126b241441be8a2a851b3f641418ff710b90606010812700be017404e80a7135501be25881310cee01bc21690d880df05dc51e8131096219dc4e1806f0c2e1c5c14681808427029c2d98c48830304c433b806f0c2e1c5c0bb89c307c212c49a8805d0042043c7c08213021e4d4407a81cb0ace060a037c131096219dc4e1806f0e2e0604146c28d268251fa146c10f22be068407d8591027a12042d9418180de184c2f6871302ee04c433b89c307c20c3c0a78297036e060400d80a7015202ac96e84090da6159c7c088f1078a029c05585b100c6017402f814f036e396c146816d18423952146c28d029e06dc0e881710f3d23c605380ab0b6202a402f830f236a0a547f3892911e2236447d892123ca24220c0c06f0c261c5c20f8177026219dc4e183e1061e4e440878f810302084e07d813f0ace084a0c0c71301ea06040c585ed080a39d4a038ae719aa214493f85671cb12b9e9908ae716562a5c7e28b1e99ab37fc66a8dbb18e30e8c4ea4ae5827e0f1a0c0c3c7078a0a0c828406f896205dc098867713860f84187818100ba018c03784b286c30f2c47c406f8156029c02f80631d2e16c4054840900ba006c0db93d5280a075437c816b19da3e0405580a70b6202a4204805d00be01bc4948926830304c433b89c30042043c63881310cee270c010810f0c3205dc0c085671f02084c09f8aff030a0b0c1e342138b56101442894071cb1060609884b10cee270c010810f0c32)))) (q (q (ReplayFast.packedGroup 6 0x46f203ac1b9254d01ae02e80610661014e3f3801328c6018c02e805300c2017c3f5889911f2257ca2591b512021fb41f98b9d17ae2dbc5fa8be1170e0bb417582ef0182130c20e81e501da01d404d8f7508ee1e2c03581948ff723e4054801d12ae0a543fd87fda89624023fdc7ed07e6189c5e447ed80c2017c5ec8c0717411fae47c87eb079a235a3f5d46312be23e40548061003a017c2af88dd0fd60a54161933f12ca0fa41b7890107e60bac6f547eb91f2196c16b82652375157e02e806123bd12666e986271c61004e00984990abd1e8605480a70805157e4a5865b0cbe255c2af87a10fcf02a4053840a8f43018447c805d07ee1e8416382c3065a318446e47a18e36194c352888b15b5157e46b83cd11f115164a78935129a24b457689028933004c32d894b018612644b2865d12ae1cb414385448933252c030849926c203aa24cc013018602ac054806100be257c21a83ef12020fd424c90cb11ba0bac2af828712ae1b4c3588dfe8abf029c02e801b00be0f04a278a6d118e3bdc0b68c508933017c03083ef1202017400e849904de0b34198449980ba018424c83810659126603088dd24fe0bac6d544358152029ca25840886c30f4447640eb8cbe255a061c09d009d004e009948c80d3018c03086a0805b2f143438bd2802702a4053806100be004c016872d256900b624c80eb00d2004c31084350152029c031806100be196c1b085450186193c2f992b5075e0a1c2af802d182a150c49188cb0cd6247a016c05d00a6017c3d0868716f230940168ba68f43018402f94811735157e46889410cd62562061c3610185151605580a921250d8624c80eb00d2004c1f8843506c217cc031893112be249c2a085450a86305423b8907195a24f422889aa86c3196c0308655002602a4053805f256a0a1c1b0449980c6017c2c784990156029c2d9449980c6017c32d85910e2a1c5c327873d01850d86a47894a818702ac054806300c241a2034c43500d2030c07591cf089610cc5c440eb8156029c2da40c38026196c05580a700c6006c02f814d0b6a0ee4a2f85ba80d3004c031806100be196c0348b9b17b62e145ee857506c101a6009806300ba017c32d806906c2030c5b98b6d0aea2dda061c65b002610d4053806300be03ac5d18c15099207a42af8621015602a403180530cb60ebc39683b90ca6416c5e682a90682222406080c318262f9a075c65b00260d84053801b01d611dc0a683b90b7617cc4af4361814e157c031805f077216ec38b82538b2624c2075c435083a130c0098621014e006c075825308f21fec3d3844b029a0ebc1dc87b71795094e02f844b173e15d460140eb81d615c40098621086a02a4053806100be10c41b087ed0e9e094c95a4361883a130c31080ab0152029c031805d0036196c21f814d0e5a0ee4329905b195a24a42598bcf0de20aa416e88d684a70ebc1dc87b7173215d45e740eba90610ca034c621086a018c02e805f17022dac5c98b8d0aea13240f4841d00d211e43fd87fd0fd21e2c21f80eb0a7a112c5bd8b91171204be299843280d3018c5c6805d16d6124c24c8431171100b60f280ed083a130c2a185751e1221e480287e70fd61e1c3fc8f072476065423c813505da0bbc034806b025d004e21a80370152018c02e805300c2007402f836111da0fa44808b9711f246d41fe8b8716de2fd45ce8bd701da0ed420e8bc9051e0a5c5dd8bbf005a08c418c80130f42094a5ddc06117ae01745b782c104c22f8418b88dc972f252c3968fbf291d0d864a58061003a017c1ce83610e5a0fbc7df890111ae09b41258bbf172e0f6c5dd548f8cda235a804c879201248eaa40c0ed1e122f72603c3db17e510d6a46906712be01845ec8063180e1a1c608894b015602a4a409069195a241c21a842517f952364ab948b8cbe252a21ac907086a11dca41d1cf1261520605580a7127a16cc606859b124d4f4e285870b27a614e2941c42d250643ba0d6c591035a162a193c32706a20fb40fd80b8a25312dc259841f08ea44a2a3fd47328f70bf41f35473804206ac1f4546d8902169c2c5546b8bde0c0485b901f07da136c0d58488a8c70184031901ea8c30c0495494558666035404054518be209748774fbd8cd23ef2a24c6591df61a6aa23c42b243150ce26d9048a853294c2158a44a83b1c343044f6d9eda1812a0dc755008d506603d8334a82f12b404054138bc23282082c9b9020a269a1bec37d05060b72a02c39505d60f8a9ffc72707fa470a9f1d3e322654fbe2f9869ca7c301dc19a4e3b86c638ea934c2eb18aa49a475545838b0612429ecd40100414f561e183c703fe50c40a353bd8a2614dc95dc5912576162a9ddc2fd07d94ede1338beea747098c30c50b389d61b926e8c42d0a6912c627084b09b6f12149774da989c2136484c4bd183fa42ca4e3c663138d2f0e6d48bd1178536a66d482a3053a36da6d4cda9055e37429a9c51303564d4a7e0c7251f821ce29cfc5650a753cb692d850d1e59475628891d4a72f1aa4345536589c2499a9b0c5f329014d7e07880f30b194d7632e86ab0e463c7a9a6c4f9095d4d1e35d9098a64b2c444c9855515ed4c8638a83c2a6070b0c11b83b906b60a3a37ec35906211a2637e88530d121f8437f888a8dfb224c43986fd0e6d4b8e33b90b4a5bb0a1c16b4e7d884a) (q (ReplayFast.packedGroup 6 0x3bbc61f45a596de0dde2298b6885330c5414c83768b070c0444f84d90b0513ce896834d077213cc5d18c2689e71e0c41688090f0220ac89683b9184e46cc310823d06aa028405a81db080207d4101838f156230ac62086d528ca1a0c62284cd0d72022c27986f9187a16f42d28543174f3bec61c44f38daa15c42cc8489092613cc37c8c3c97470ebc1c38301219a07ec0fa8c2918562e860ab8f7e973f00d43b8888d1002004423f4b99973a30c40308b9916d21054619835101b62e7c6148057111222341da822f184e30b484082cd064a510a5cfc351173a30c41f29050973b01649394b99806a05945cc8b9700b2015c1d78c311f7230a25cdc1db03c62b846204b998fca22343aa800525592e5e13d88891ef60004a0d4b91971a0d2431484cb0d4a09cc21c902701ba310c329895508aa3df461f8eef02ea30ac61380cb03be0ed44444b8d854a0a641518c43185a2da45c4902718792e262288c4308a62da477280d912dd2e162538b229707032c0f1822c9703130c25e8c3b187a018c6f04b7d8b0e3c52116c6d90c4a0a9419d822d00b2015c0048c3118523c3c13b83e506ae0c4c3d6830d0fba1a0c35c422d867600d4446876f0f8608b4119882b062630c435c915b1e4e1a0c9bd4b7983ee137401f86391886004c5bc909f017230f406c846b16d12dee6768c2696f30d7c5bbc40f1869056e613815b1ff92dce161901296df113c61f8eef12dd2bb60ff814b15da2da40ba8171187e30ac22a8b6d988642145b5c41518652bb60ff845708a630fc61e8ae189a629662e485b293373b9c14d8c2c8f8b08cc3e28c39054249123e2c23306923b946168299062a09dc310915d18761a1c3e28ed9187925be20a8c2a8f8b1b6c3e249678e6630d24acc0130dae1b6461e8c3306a221d24a7c6290832132c21f494d8e663102318c6370c61250603b81d8926b14dc79c9134925b24b460084531cd924b6223844d182d24a609283a8924725f41e98a4492070e6c8d347c5819e1f12465c8cb1766056467c48cb82d22e0a44cc64b2105222e0aa8138910b4b2c59747fd83be150409c47fb81d2335215ec2bd066504f609e80fa8fdb133444247eb83520fa23dcc6bb1f4d1e863dc87a08fcf1a5495a47b98422082c4cd47a192de083c4b3429f8b62065405c40c197860a7c06087a117860a7c0608bbc853f2f0c15882b7053e2f1a3d0c2a51771157e28885468933063c8bd416182c2462c5be4361a1f610da177c121236d0ba608d91b685cf01b408481c6830314340c042e588ee2442171c42d02850af600e82bd04d9049e0a383c4802b473c00a805d00360074092947d024d0af61c0826e8027004c0558440842711dc8888578832b02ac109405395c2151a016c71b14b1008e1fa91c28027014c0168f57291a014ca25802d0026010432d8901032a23e401190cb11ba1e841f982e312be0bac15e42e380c6018492042bd80c211646fc40238cb6004c020802d00a60654a25805d00c2315c8da88f9120200c4054809d00c60174030805f11ba1e841f982bd12ca0e341b78d4b1bd6385c63a8e191a120b9c17184c3083a02f401192a2857b1a94030936112be08ae1758eb31f922b6a0cad44b12020a1c86586530b760b7416d88dd0d4a177c2f98363048a257c075d47505d650fc3dc4053a37a004c01680410cb608ac02983810abe252c075828705b9014e8de8013005a010400e865b00a61cb4143924f04de0b6a029c01311ba08ac03089572916518c0ca82bd12be512c48082eb00a61bc422c846b1c0d0af64ab88dd28c6257c0ca8363235e0af417587fc857b004c01688ed237a0ebc14b806100be0af405e802308da11646d68e091a922d741e983a31f56330c0b78d04857b179c02e8061063e31bc3dc8623287d0656009895728c6257c2f388ed2896240417581950d4a1a2c42b87db20a6103c03084591bdd08ae8de8013005a00c402080ab01520274031805d00c2017c32d8965057a23741c6836f0456255c32e894b28c6257c36686a71c6638c46fb8d4f19021264261841d05d60b9417480bd00464a8c4808d1507720fba115c01d0e5a0a1c927822a857b00b44b282bd0cb6098c5f782ee85db01b425242bd8cd2252a0dcd0690d3d030615582bd056e369a016c013057e235a009c0ab0152018400e801328c6030401682912896257c4ab8901018647d446e82eb0da6014e02986250c46372a016c013005a157c46e946312be03044ab80ab0152512c48082eb0da6065648080a9014e018420486b107ea37fa029ce0d0c4e3732016c2ed0182014c009946300ba018402f865b12be255c177838111ba00b430c8713074e0fb448082eb032a0b1c1e38b5d02e205b40dc4195815602a40308bd90c461b4c5ef402d80260bb406082ef070223744ab946312be02ac031806100be0b04166819505d624041f794571bba1ac4016862718210bbe4ab866312c90bb600988d7013a02a41c391f506c106e662781d1118d030602980130152027432d85ed0b760a1c060838f0026014c32d8e830bda16ec37780c181820a1c02e80610662518c030944b12be235c48088dd05d60aec5ea40c386c2235a060c2870185014e0098053018206e48fa91bc837302a404e838d070e4cfc13291bc832b2f643138bc48183004c06087e70ff5030604e804f1eae) (ReplayFast.packedGroup 6 0x13340fd8c2900ae02d45b480c5056e514c60342b7867e0adc70c4293875e0284059828f225a0a4c11b8c31185a01641a290690fda2eec5b45069876630d282dc29716d2222c7724fc9814218ec83c91b30665222e0768c4316d202cc11b923f1872113461b86151b6903b65b482bf186a0ecc0768c4516d203140ed8fc9185a009c7d5804718521d540fe87791882222c2a1889918713f260768c4516d23f24803c45918713c2e7858c289ffb104c61a40ed96d203140768c2903fa3f964a68c349f9330d432591af1f4d03b661a82b71f7e30e426580ec9f7f02d42204fa7882630ca076c0ed00ae076c1d98cd4856f02d405080ad16d2022c1a2834b067e30c461a8c33242e07fc0fd82031856309c8b68c4102aa3c9c6168027056e011c3aa87792516301a793cf5b080246226e6c46b17b73b4c61e47ed83ea080c61587ed18812eee140804e856308f46188237185a007400c8bdb0c960ac45dd8c3897b7007400c90831872150c2a08c41187e138477a82031b9a46645ed80e49e1f0d14622833918660ac46e64f0d80260cdc43a8c3915c23bde22c8b689ddf0ce41a28c33188a038c26a8ffe9ddb104461a4ee5856630b276cc03d0e3203dc75b85189c671b5c36d8e1998860b246194c118596304270bc2cb173311446214b6f819e25ba5b6c0cf18562dbc3138b6c96df08bc0678c2b019a055c0ef803904f21ea4783813902662e6420a854322da0d246198c4100be311406d8ef48ed72dbc0678c2b02ae077c70b8c2f0dd61ea478381390266150c3b5916c8dd708bc92292d704f2311419b833b09aa1bac6194e17819e30ac76e8b6b858e2daa5b7c29b055a30bc6198ae181b6436246cc3b3045e0a6c1a382750f521e9c7838f97105b001c099476b988207f457045d1819e2f4a2dec3b3184d04de2a081368b4b17442d944558e66311206cc2c71059033e0678c431dde30fc2338455187a3b4c61c40cf819e30e42d285bc819f03640678c2f0596013a067c0cf0b7b30d446c8bbc8b4b2dbc62285bd185e2ef41698c330ed613542d24e09a5ae30b22dec0d9009e0b2c62185bd1872202461e8eed08aa30fa2dec03901b207d4009835b0172134461e84670b79033e067876a91b30b4c416c40f18651dae06c8ee5185a00e40fa921718622ef41698c33065a0c543b58c3916de31141af8b81017220b446c476b8072036490b8c311dca30b45de82d318660d04117829704e61dac13a87a51f3e458c9598c450d0e2f52067c0cf185e0b2c8b040cf89ae134426e84b9256631140678171a10a30ca067c34901b23b9461d805b188230f415080cf185a08bc13980d91efa05c43b58c2704ea1d3c91b476b81b230bc1da876b184d37fe2098c2a9bf30f6c0cb4df783d600cc1db80091f2e3ea43d3800d04f90026003800924490a6636d80cf066e0d6c1ab8c2f18622e245c68c2d1f3a3c3414c4de1852e0a8c0278b689bbb0cdc1a78351185e30d411983b71ba709f43bf923886d7131c1b547c3984e0ee461a42b180b2192c61c80370c76310c05d80a50142028c04e829d16d2037406c8be7187a30ac61984bd0dba0ce418a82b10f862f34684c44f187d0a763258d08846308c41a0829d04ed37360528dab1b9716bc61c4dab81b62da40718da788a630f26a7cc3b22ba30e26a5c4db099e311461e862318860b2c1bb4bc38a862f0a6a4cbc51855342661c863b1a0b11646214c61875e0ee491c8c2698af080c627c6970b2216d2612cdb1185d30563418310982717cc8b44c118c7e45842d746eb8c42189c36886eb18852f9e01c80db01712e861d783b91742309a5efc45308ae30f42e48c3e808330cc15c8207008203940c4814f01764ab490f8005185a2e6c30a924d185e08dc1628db4868701641a18f9697b32f645b48be7187e2f7c22b8c3897bf12e42d7803b17b22f9c0c484b1187a30fc5b48c11188a131c5ef8c3a982318e42368c42896312f425d84bf098230e461d8c41188a018c8ae84b116f230ca5f3c4b917ce30f425e8c07888230e25fac45f186d2f9e25c8141088230e42648a5918812f7e5ef8c41174e010425c813f02822f9c52c818897cf2f3c5f0c457187d2f7e2648ba697bb0cec1a08c33200e30c25edc4d514b12f660b88bd9187a2f4c61a8ed31872132c5c0835f18892f6625e84bb17af30e45eacefb18752f4e2088c2a979f05cc7f24bcd83b6077c0ee8c27185205d407a814697972024615845116d92f266138bc782ea30fa5e2c80922f12f0e0a68c26977f2dac6154bbb9dea4e1a5dcc23705860a4209bc2ad026d2e062648b8118812e8e4048c3c826f04dc6178ba308ae2da25d1c44f187a3b7416587fd88aa310a09bc15d06760ed45dd92d7188a1ea47bd8f070eaa48e43fe8137027230a46158003011207ac0f6805f008e30d4620880916d20d7c6f08c3c96df2dbc5d18c27210a30cc5dc814f177630bc1658bbd81b2013a5ddc33f09962e3431483b504f61ea43d68f070fde49bc09b4bb99dae16925d1c17110123b5c61e4b6f97462dbc61345a58b4a30f25b7c0d902e23b5c7bc8c3d0b4a0b4c619482d905a2e8c61381f316dd2e8e2a085bc96df03640b890fd0296488c61483af06a60d7c1ac835d1dae3de46198c35186230bc61e8297019e08cc7b4482d89c2310429e85bc9013114c2278b690b7b))) (q (q (ReplayFast.packedGroup 6 0x1112001c1eb006603240008003004e04cc6168f89235e114c61c864b188a13041a58f968ffb00d4119805901920a9c1d88f691ec230a43d39193068631040f081eb1856309c07a8bcf0fdb11a461f477d89be010c1a98be700261df4621400f985e08bc61c92450f521eb43d3874f1e0e1fbc00787ed188214f42a18bc88fdb30bc61c822f248a1ea478387a709960d240a78035019e30ac13c8c3d01921d6461f8175179a309c7cb83b510591d662278c38801f132c1a48629006a033c615843f0016003c3ac8c4104f230f4064844f0ede2f3461f4759829e033c61581e325163e5c61380bb019605d40278c33187e0b4c3fe46eb86a63eca2e8c1731f490bce16982c70ca50aa61a282f284f3134c021827914b230fa13cd05718721ff40b8cb6f02e107de0218337067e2f9c61941f38e9e1eda066d2b31885010e0218fbf1871032606480cd01b1010e0f98c3d06ee010c61380a103ee05d47be41f783e6342461e404383e630f425e8043185e076c0fb8c2b019a09e42a18c41040607f461a8c2922da0d1c1db805719aa053c0aa90f516d109e60f98c3d03ee30ac06684bd04f230d40fd8c290552055c57342a9808630bc19d8c3304f230d40f98c3d097a114c5b48043185e3b9c616829b076a2db213cc1f3040330f422985d083ef07cc61e84bd008630bc06781f103ee07d45b48c29188230d4064854310fd07ce0218c2f0402310c15487ed0eb230cc0f98b69008630bc05a8ee7185a30841178c3503fe309c1da82790dd6222e3108dca8fdb07cc5b480cf1856010c61787a91e0e1fb4613815720aa30a40fd8eec8fdb07fc61a81f30ba317445b4475983e62dbc5b442b186c60b5a100c1f316d2033c6158043185e0ac4619833b01960802158c0b305a63fb2100c1f316d2409c61680cf1856010c61782b102ae309c0ff81f904021fb461a8c2918821e9c02b88d923250ac60218c2f12da310446c875900ae001c61481f903f6309c61a82b1076e222a4b6c96d0402309a4b6c1fd1852080c61a8043185e0edc7e9888b8efe222a46cc4c9167630e2445c043185e07cc5b490271c111d660f98b69204e30b40218c2f006a076c04d876f1e0e1d3c3f68759184d1fb60218c2f03fe30d41d892d68eb307cc5b49027185a010c617803503b60ac48b681fb11b230d2158c043185e076c83e41f3808630bc0f98c3503fe07ec1588c2718521d6478390548eb325b462181f3186a080c62082b103f607d461580c50fda30e459d8c2900ae010c617803503b61d647c78c2d1116026a59dc4cd25663112445c043185e02cc1a0833b11151fb60f98c3503f630a402b81f5185603141018c4103fe309c8b682b112da310c0218c2f03b602cc264854325163a1ca298f0718660d043ac8c311f1e1fb461641f39676309c0f98bd296773e9c0218c2f076e0d1c0ed8b3b1b7630ac0628db09677010c61787810e9e0a9c0218c2f076e25b462181db0166195c9628f61018e30b4445cc3118661fb61928fea8de31bc428342b183ea07fc6158155184d03b68d183108087010c0768c2b019e07cc70c8b6881db03b43f68165008703b444587791e1630cc1638043186a2f4c0f985bd1b7504d606580c701b330ac0678b688087222c3bc804301da076c0ff81fb1676309c8b68c3901b204d462282b122e93c2e20a840f185607d461a4b6b88aa310259dc1db03fe07ec1018c2722da4a24620488b81da1d5459d888b16d12cee076896d18860b241628c33185a031c90f496d816a1164603404381da0a1c4b68b6900860b14621846b1e4d010e4b68b6901da0a1c1d78043185a009c5b58c330592310c7e487550ef22cec7854fc9808e0324793c459187a3b7c61c4f0b986a0ebc3bc8bd31b7707cc0f88c271efe30a25b5c96d16d2009c1d78043018e011c3aa877916ee2cee0fa81ff03f630ac7858c269333033c5df496d81da222e0678b6b185503b607681f3185607fc77644f382b22da2149c157185503b6050804f184e2da414980ed184d0a4e0ac8c2b03ea30d40fb8c41052636ec22a4293985607d461a81f11852010c05a80b3015a029c59d823d18620fbc1ed896d154a4ca44cc40ed96d2010c0628155052631146dd8237185a009c02387550ef213cc61a80ed08263f22279c1db03f60ac48b6813485272da40aa80c50086076c15b829309e60004001802719aa30b419f8345111630cc7938c3089e705540218293018a076c2798047000e46c2279cfa70062010c0ed80c505263eac7af8c29069607ec61a41399ef22da2021c2970142010c0a78f791f4e2da2021c2970142013c0598b6920f2310c021919b1dc9010e83c8c430c7631140218c2703fe08047f24043a0f2310c31d8c450c7e30e42658b6909e6010c620820303ee04e2279cb6901660a3c11b8ee48273416c61540439872150c622862103b602d405083af02721e0c3f7845310f210fc61e8c3b00861134005800f19aa30dc1a5833f068a129c61a8c33186213cc2455079857e2da26ddc0b3052218ec6dd8c3918863bdc0678ae1177d3f266218fc918653e9e0b28c2b03e638660ac8c2697af059461542b78996131c5eb40d981b207d461582b702aa1fb65b58b6881b330d406c87ec97773e9c61547ed96d2056461a87ed185607dc4a647ed986a03b462182c91f4d0ade5b582031882) (ReplayFast.packedGroup 6 0xd4326809b0036005c02184b901721ecc6208c3d22f240345dd47b3899230e432090828c9b005c00d80430176032405c84d51879080600b801b0086311410080bb0192193405c43ef8d0649246184201988a08044a680c7185e00d407a8c2900ae022c0f383ef0ede1d3c82e8c390c520ec495892d7171a0a9c6168c330c933b9c5b443ef8996131c6a74201988a031c617803501ea18841f7872d04020adc6228c2903ce015c045809b0f161ccc6208da903ce039c02185b50ae20fd40cb420181ea30a41f880c7185e022c00f924918620ec410043ef988a03d461481e707e2031c617803500ae03dc04580e7003e1c642f99249186208cc1ed83ef05ea1a1c61d82b701361e2c0cb85711df225321f7c0570116039c3d98f9f0f161da40cb84cb098e15c461c8f15187508060f383f1006a015c17083db0f6e0fbc54187a70d6a3e5a063c043018e04fc1dc8c3504020a1c2078411186641d461542018c9230e406383b9186a23c41004b01901230aa478c0c7077230d43248c39003e0a445808c45002e006c02188f117a52c0600b801b00860ddc61e864d01721dae8bc80e3177d193661e84d312990dde70b83768c93031c1dc8c3501ee0efc38c8645210616bc62284dd1299031e07b801f052a031c61c814b8c8a193438c40c781ee007c14a8649051e03d4614808b0ed60bcc5b480c7029607a462084d31b4d031e0638c330592341244cc47f07b230520a5c64905e62da462284cb006e0a5c02b814b11310bce21c80cf05e62efa3b5c01f051e005c00d804301721dac5b48e1701ba30f23b5c01b002e010c05c80bb01ee007c14a8649188a132c01b828f052e03d461480570116052c3b588999ebe11640138c43058a30b23b5c01b002e010c05c81dd1856114c8bc414b8086053c0a5429d81ba07de2288c3c8123010c51e8133027631042a085b3187e1734149408b80360cdc00b8043053a2264622801f0122022c14a86c5017218ec62181f71872114409bcc3d01ba3bda045c899188a07dc61c829d0122039c00d8043075e022c310863b0d8a192462180f70a2e309c2da8c411e1230ec34b8c3108a2308461e408b875e226462281f718720a7434180910132022c19b80170036007c1488297160230cc19c833d186230d434a869707720eec38c8c3b184e3adc07c841d18522c3c5b480cf05960b0c6158c2d216a2e8409b877b187e1fe43b5843308f645f461e4b0f82b23eac0138c2d23363412580c043160122660fb8c39053a024419b801f0d4a0cfc619889921320a44570c2c7059234145b44899869630d419b804308160a741a28c310d320cfc619834b186a1a940fb8c390122022c19b801f075e0ee41dd8719184e145c07c8c291132193c570908516d12b862268c371daa369a44cc291235e0a5c1638c2d16d2009c0ac8faa880f05fc43541f797aa0a74048809501160cdc073801f08ea101c1d78b0f186a0ee40fb8c27113231141a2833f186230cc8c48c2d21320a44570829716d205640138ff102652c3e048834b1a1107de1ec8407075e024404a80e70772309c5878b69019e30ac0ab81330ef61e1c0fb84df09ba31146208345247630c41f28c2883ef024400d81f7188a352e32585ae961f2c3c5ed4d0991323112587c8d90121101e23a829d01220cdc00f829522ea426214ec091066e007c021829d188a0cfc6198407051e2c0616482c718862da478686b388d630f22c1cc41247630ea203c091053a31141a28c3115620d2c61a83e518520f640738043075e0ee461380fb0a2e160c61c84071e2a310461d923b0f123e247bf8ba102b203622c1c091053a31141a28c3115620d2c61a83e5077203ec28b8c27067e30cc792832507560cdc3598c3b0922160c77c80a5099e0e3c6208c3d050e38cc6a58543161d1ace00d801701220a74622834518622ac41a58c3507ca0ee407d8517003e3adc61383af18520cfc619833701ce010c23a86b3188240342598c3d088e10bc61b46b38aea150c78486b316010a7614e84d509be315e61e878f98721d1e2298d088d9b03d41dc83e8853b024419b80170036007c02180b90e8e0c44618833918662f9c5b4829d0d9a0e141484747866e02443a386d30c93190c324474787b2024419b80e7008603dc28b80f9184e12446148c3b0da618843258c392012024e2da8c4081230cdc00b801b003e010c617834906760d046228c3318620244049830b20021b3a049cc2f068230c41a38c3501260f940488349188a010c3a38c4118ae145c2da4747985e0d046188349188a1a5c61d8683068e30d404983e518520f6404c80e70aea48ec3c7880108fe10748ec8c38812730bc0218347186a0d048668c30812330bc1a38c35066e010c2048349188a136c61d84df187210742708c41002e2f7461e834118620cec6198347186a0264049809101ce0f641f28c290aea48ec3c4878f100211fc3419275185a08bc3a380271a132f2c5b44bdd8692311402184d517b930867778341185d2f3e6c3939497930d242a186291ba5296626084cb098e30f461c8c3b00c621d23cecc2b03be1e740998c35075e298a3abc1eb0eae00cc064834318621d5400387e5068e0cf46178c3315c22da452c91b316db0b2459dc46b18852b9e20880df18552966325896d88a630e246cc45308d630e4621882d8c7e)) (q (ReplayFast.packedGroup 6 0x309c0f580590066022c0738233076e08043d88f9705ea3f34341836916fa3d8462087a90b423c1c1ba42018f4e40f43db40f78022309c0f583f105c200cc073818b01ee065c2b883bd045a30bc119836b18763c543418f110f5e0a94066820086d7039c0088c2703d603dc0cb808b00b215c41de822d185e0edc2cf8c41006616bc310836b188a2de46ff43bd89ba135c6208575187508b60458011184e07ac01982e1045a46744158d4b188a110c31086450c7e45bc6218c3b0db21a1c35c422d8972352c100c4b9188a131c6978c3a81ef004461381eb00b200cc045878b0136032e25c8440818f1e343da87890f4e08cc1db82f106d209d2008c0c7188a03dc4788011018e31141a98c3306ba30bc150835f186a0d6461890770022031c622835d185e00d407a8c2906be30d41ac8c3107b608cc1a98c33026a032c05b80570116039c3d287a71f3e1e1c7cb82f5032e130c341820081ef00440638c4506ba30bc1ac8c3104660d4c619813506be30d405b80f5185203dc04586210c8218c461c8c43054a313c3d58276818f00440638c3306a20d341a78c35186230bc11687a5077a18841d887b6877b08b43d28011018e30cc1a78c2f06a230d41a68c31077a30e41d8887a877b004405b8442845b03d46148011018e30cc1a88c35069a30c41ed834f185e08cc06580b70116039c7cf878705ea065c3418687040315c42488c3a818f00440638c2f06b62dda063c0110146378406341f7826a18a49368c2d17122e4461e40c7856e00d409a80cb002203d4614805701ee022c3b7874f018e30d406580f51852015c00880b7088230e431492b0818f04d405b80a306ae08b46188c4304661f149228b69018e30e2065c011016e028c07a8c2901ee07a40ee8c411856033c5b480c71872114c22c8bdf187a141c3798c42818f37344438c428023032c60381f7188a164c00d80170086032c05c80bb040230d40638c2f006a03d461480570116039c31484cb178a30ac0ee809b131222246a9888d0f1631041d78011087e16747fa819683ef164c00d80170086032c05c80bb040230d40638c2f006a03d4614805701ee022c0fb8683083630ec34983bd09fe1c6434a87e718620ebc1198f610f4a1e9c7cf87f91f2e0bd40c887b2877b010c1008c35077a102a349c04301ea03dc1008c3503ee106c61d86210c82226461c441b8d261a5c20d871883ef006c00b8043019602e41008c3501ee515c36786210c8218c461c8c43113230ec24584fd03ed22662c9801b002e010c06580b90176080461a80c7185e03d4614808b01ce130c44c8c41131207746a4498980ae22241d78aec913300d402b81e91112026c1d7878b081a0f6491d47b38d0617cc60a45938036032c0638c2f01ee30846218593110e30e22c9c01b0086032c0638c2f171a30cc5f3820888370ef495a40cb81960a5c0638c2f014a013c104c2a716d1032e0638c2f01961ecc61880f5185203dc1048c3909ba135c26f8c410b2630ec62281e90aea1a1c20d8b1e841308242e8c7471879082606587b3186212e40528201186a031c61780f51852022c00d84d12046134c61c8c45188218a40f48b9c8197031c61780f501ee010c064864d187a134426984cf1872164c44c80cb16d2031461585d117c1032e61480c9187a133c61d84d3188215d42688c45019e30ac0e880cb1866082484286528413033c61580cb186630bc0648c3d09a230e431489c113da08241668989001e30b244ccb8d18660a9c4cd8b688f6703d461487b303d207746208c2b09ba134c5d18c388f671ecc26b84cf187230f40528453089e2da45e38f7c8f6703d46148057011612e40638c2f006a026c3c5877110020fbc0528201186a039c00f8c3b08360c441ec923b188213742698c39187a114c5b48aed027e3df220dcc3b188a12e402b808b006a1dc4400876f10561a0c870841b0aea310426e84d3187230f4314841d0d7213ac23d441b897211fc23e841b092610c461b43ef8972039c00f84df09c2136c61c8c41187615d491d841d113108060638c2f006a03d461480570116039c00f83f103ce080432687b30f162a0c25c84df09c2136c3b88c39188230ec4008575247610741ed83ef08fd2a0e3d9878b0402193407a8c2903ce0fc40638c2f00ae03dc045801b003e010c54186210c8218c461c8c431842313c618924917a61a0c34b8c41187613242ba8b9e989f079c04580e704660f6c5ce8f9d032e130c3d2857118763e7c248868305e9308602182a5055630cc5f38b6897a7313c9244a838036005c02180b90f661e2c100864d01ea30a40f383f1018e30bc073801f09fe2f4c6108c3b1506492477c8c310ae237e2610c20117a6420c61c864d01ea30a402b808b03ce031c61780350036005c02180b909fe1dc4400841d0da6010c341847f0ae216d25e9c2010c9a03d461480570116079c0638c2f006a03dc00d8017008602e427f877110021ecc3c583f101ce007c6208bd3187615d491d83db186249243418c1588fe10744784bd398522a0c587c58d09212a0e01a86830d2e349c61844ff89fe310426488f1a10630e227fc043210630e425e8c3d0da213fc2d947b38402193407a8c2903ce031c617803500ae03dc045809b0f6612f425d8c39187619048ae47b381ee080407a8c2903ce015c04580c7185e) (ReplayFast.packedGroup 6 0x30a400f805900b630c40638c3a81b3024c61983530c9a004461381ed019630e42a1808b01ce064a049c011184e07b40658c390a86022c073813501262da40678c2b01ee311406c819382ae3e1a06cc01f00b2016c6188c3b01b21a5c37e40f7826a004461381ed019630e42a1808b0c522e3404840d9808a30a41f28ffc812704d404940c789b61a5c18881ab0921024e0088c27011607b46d840919aa642ec21f4045812601146228091185e004461381e50116006c02183530c9a031c5f38db116d1031e0228c45019630e426a85d0812700446138091185e0ed46198093012230bc0658c390022309c00b801b0086031c61a80d9097212f45c080b922f22da44368c2a81b330cc09a8045188a004461381e500ae032c61c808b01ce010c7d485430a82310461f84e10b9616ca063c093026a01146228091185e004461381e500ae032c61c80330116005c00d801f0086031c3b4887f054a064c3c387f90a8630c41ec8c4107de0c4405c86830d2e30ec20e847f0ae24f72063c0cb1872004461380170036010c25c84bd017230f406e917916d24a046154093826a01146228091185e004461381e5019630e404580e7008602dc1af8359186a30c41db83db018e0a940cb84c90ae2024a022c091185e004461381e500ae032c61c808b0c52132c06c80f7186604d40fb804516d20edc27f8c3481ef036405b80cb1872024461786290022309c0f280e700860d341a88c31186a08cc6ee83db076e2f242a0887b008a310461f87a501921e1c61e9299032d03660658c39012230bc3148011184e03641da809a81b300446138091185e0ed4022c0cb1872132c0088c2703ca022c02b80330ede1d3c0488c2f0c52039c66a888904fa2e341178c33185a0114324409b819630e40088c2701ce005c00d80430176032405c8c3d09a6133c6208f09187502460658c390022309c07380170036007c0218091013602ec0648135187a30cc1a78fff0dd6403414a8291099e311462083af059230ec62186231e11026e0c580d90022309c04d835506b60d3c6188c3518660ecc152409b80ae004461381e5011600cc0c5809101b2026c78380cb1872039c00f8043052a0a441d783771f5228f407d8c3d0a82310428b8c3f09a617242d640d9819630e400880170036010c25c84cb09923114620835d017203ec28b93dc8123062c0658c390022005c00d801f008602441ad837509e630cc07b828f075e03ec28b80d90972132405c93dd188103660088c2703ca015c04580e719aa1d0c0ab80d881ef13cc619818b01220d6c1ba8011184e079402b80cb187200cc0458583188a03dc17984cb058a2da43f28c2d0eaa056490f45838b0630f4048835b019630e400b801b008618ec26a8c43026e02e22c1c0cb06ee30e2279c01f09e630f42c18fc7058e2db45b4458380ae004461381e50116062c048835b06ea00cc0658c3909e630f425e809b1e0e039c02183af18c22e8466a8a3d0a8230ac0a78c41187e037c2e6822889e7062c048835b0196004400b801b0086038c37580f705923fb21bac621019630e40088c2701ce005c00d801f008602ec06481350c9a02e461e8c3301ee134c26782c91f8e310461d83af1e110246008818b15fe007c0488c4306ea04d427943758122310c008818b15fe007c1ba84f398660b241e28fc686eb30d40488c430c76311411680cb1872132c1fa8193819630e40088c2700ae0794073808b1f52150461f8543188233540a780330ed21e1c2098193185606dc7f742a5819630e40088c2700ae0794073808b1f52150461f8543188233540a780330ed21e1c83781b708263fbc6154091986a062c0658c390022005c00d80430cb603dc1ae8091097212f405c8c3d22f2038c6158ffd1865024600880cb0316196c07b835d0c9a309c0f28057187200cc04580e701363c1c1168a3d1882138404840f795fe193c38b80fa81970a94065822d1869032e0088c270066032c1ba84f3185e164c61481e50116015c2cf876f10561da43c3863f1886192c62280f7050a188415283af01ce010c4ac840d07b2052c28b81970d720ef43418f150b6a160a2cfc0f706ea13cc6178285002e006c02180bb019202e42688c3c8b2703e40a5436b80220ed461340f7854a004461380f706d513fe1a88357186630c409a82a3173903de15283af003e3f1c896828f186630c41ad8135186a0fcc07b44f38022309c1da82a4898f0a9c6174443986a45c4618441b8022309c00b801b0086106a1bac3750b5d106e83680e3186a3ffc1db8c2e86eb0a941d78011184e007c05b829506d70ed461742a5888213746208011184e12e40f684d1187a0324073808b09ae30ec02d8cd5029e02947be84f284031dfc3db40f780b20044613808b01ce006c02181eb01ee30cc1008c2f069e0dac7ff8be701be2da46158155045a335452c8d08845b00442de420186d6004461383b7046603dc61981eb00b200cc04580170036010c10087b11f2e0bd434186b5188a0d4c3be80b90da62da406f86391856310c0aa8c210eb503de0088c2703d60164019808b01ee30a41168c3b054a30bc1db836b04023e5c20984bb098a30ac61e8c4120e2068476d42a5854a0dae26e84df16d50a9607b8c2901f2052c221422d81ee30a407c84d7045a30bc0a585ae845b135c07b8c290022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c62084d3179a137461e8759187d07966218c2f0c4a1a9402d89551876135c329419396de30cc1638c2f052e05c462180cf18560cdc1a98351069a311461a8c310c4a07845ce84c1099a30f40adc279188104ee0f681ef0f8504e661381eb02b504de2f7861c81ef185416a40cb8196310c07b84e522f22efa07bcc3301ee30fc20a8c2b019e2da422b92b3187103de37484d50a0e30cc2eb896e81b32dec5b440cb98861ba426a80e30196421431c8b691872141c22b85d5187d032e26a8c430dd23b82063c3b912cd026e00480430a7a051c0b98c3e81272da480380c917b5023643a86b281173d54614404581c61baa008cb69011a025c04c80450116010c00883532019022e004801d00c6004c61d8c43098630e431c9242808b00f46124011985630cc7fe8c2b16d2004461784b90086002c2d98b6900861724853905f0c9618ec6738c388023023404b80991b61002e1ae835f185e4a0461a40098086006c00b8011184e032c61c80451852002425c84cb0992130c25e8c45188230ec61e858709123b6c9558c2b08760d741a9835f185e30cc61a827925022da2004c04518520044613808b01ce005c00d80430012310404d80d90126311406384e10172002c61e9179203203746158c3316d2055494a400b81b200246208093188a031c005809b0022309c04580e7026e30ac0ef81928127002462080d90016026c0228c29019630e40088c270116039c00b801b008603dc6199019187a024c14b81391856077c2298b6917ce036c26c8f791876053c02d8f86827303640048c41002e011461480f71866406461e81378196202461c409381b200246208017008a30a407b8c33203230f40658c39012630bc314800b01360044613808b0122077c58040f7819630e40498c2f0c52002462080d90016026c0088c270116005c00d8b8d0122077c09b8c2a81b3026c0498c2f019630e40088c270116036409c80f7188a18a46fb8c3506a20d5c6198c31171a0a647ce8c3d0f5a1fbc8cb894f18763b5461b4139816e026c0498c2f001231040658c390022309c0738089019204d461e8c3308360d4c1a6813b188a30c43c0862903e503de04d8093185e0044613808b01ce0d7c1ac8c35186207ac1db900a81b3026c0498c2f001231040228c290022309c04580e70b0e30ec02d80d901ee31141af8c3503d63fe207bc0d9008a30a40048c410b0e30ec2b8809b012630bc0658c390022309c04586291bee401461a868706ae30c206cc0b7013600246208011184e039c04480c9026a30f4619841b06a60d3409d8c4518621dec3fc80d88137024c61780091882032c61c8011184e010c2a08c3f0136032409a800b187a30cc05b85c908360d4c1a685ad188a30c431487b718a6036204dc0cb187200446138541187e002462080170036026c0ef8c2b01ee04de84f8ba281ef02dc8cc409b8022309c0498c2f076a032c61c8011184e150461f80091882022c07380f7026e3114063809b0526335209bc0f7012630bc0048c41008a30a40658c390022309c019808b01ce005c31481371f2e335444487a7029e2e3413e8c33045e40646168c3d08a63c5c5b44137801231040228c29002e006c021805b187613642c393dd017103de0048c41008a30a402180b701ee016c61d85870b6903de07b8c330146024c6178011184e00cc04580e71f2e33543d3814f026e31141ac8c311ec20a5c1518138826f032c61c808b0c522e3413d40f7812630bc0658c390022309c019808b06a60d346228c310c5201647b287b681270024620809306aa30c41ae8c4500b2022c1a78c33026a0044613803306b630d40f587711002036405b80430b6903660228c29019630e42b88587110230ea049c09301b22da40228c2901f2032c61c801f1c2e0a3c14891690c6a2e6206cc0cb1872114c049409b89c24662049c0091882002c0228c29019630e40088c270066022c07380170036007c0218c3d213e134c61580b903be03745b481550126150461f85c90b5a15c42c38c3b00b610743b487670ff200a40138479026e30dc61684932122310a049c0091882011461480cb18720044613808b01ce3e1c02d844d187630dc2c38ed48017005c00d80430176032405c84d3187900260658c39003e0024617809306b6002c1d7828f013604d45708c3281370114614809300160ebc00f8009185e0d6c14a8fb918620164310828f0022309c0f680cb1872150c019808b01ce005c7c3877106ee1fbc61e88791876055c3af8c2a80170024617809306b6004461381ed019630e42a18045185203e404580e7003e28f43c187ef01363ea402c805b001630c461d843f07ca188455882950d320eec38c409b819630e400f81350c9a026c61980d91889024e0048c2f019630e400b801b003e010c61a822d012602ec0648135187a30cc375834f188a026c06cc6230c42310c1648290812730d40658c3901ce0044613822d147a3e240048c2f03da150c019808b1f520d0c6188355018e1152004c36b012630cc0658c3901b2311431480f70022309c0f685430116039c04d80091f5103de0658c390022309c073834d06a230c461a83b7040228f206cc0931866004461381ed019630e42a180451852022c073804306a619340638f871f5203640a783af076e30ac61a80df0806067c11140c7808a) (q (ReplayFast.packedGroup 6 0xfc26880430196004c05c835f01b1022e0498c390276031c61d8c45012630e42688043007e04e406c917118621a1c0468c2f0466002c01a833b001e2da415180091f3a1e943d68f9f0ff21f7417a86b907b21b54282849308fa15c40c8808a8273031c61d805b012630e4268800b007e00d40468c2f0676003c5b482a3026a010c0ad8b9d0272110a0adc093187204ee3108ede8273002c01a808d185e0cec0078b69054604d40188009008622344448005075e0edc7af8193184d036661a84d1008607bc0f08c410b4a30aa063c093174d002e00580d91881002e01a808d185e0cec09a800f16d20a8c063800b027230d40498c39007e010c25f84cd098a30f46228c3b06be3e32005c0c7184e12e40498c39007e00d40078b6900860adc62280d9188212fc2628c3d18763e348ae800b0d86407461540d98126033e82b8c38818f002402180ce8127002402180c7012e024c067c14717b20532063c747187a003c5b480c708ae30fc0048043173630ac0648c2703da31042699198819305cc0a340c7811a30bc3a38c3d016200d419d800f16d20a8c09a80090086024c0a68147075e053c5cb40b18c52189c0658c44812700d40468c2f001e0362046c08d06b630d4048c40f0069023601e8035001e2da4021808d187a3e3461d809318720ae40484093811a30f401e804309a202e40098c430c7e3b7a048c08d187a00f401a804308ea024462084d319b602e4618801301963114343809309a6003c5b48bdf0a0d024e00980cb188630c409a86d5211a1a7c61682c511a102460468c3d006a003c5b480090086116422b8c43019630fc62280910276078c0f68c2b184e05cc0a24091867e1074261805b026a003c5b480310012010c7cb87e9012221e421f8c27018e2f0a048c33f026a003c5b4803119de1d540218621233630b490f814f1f4a2f5a046c00f11b22da2022c3b916ed00d6619803518860234022882d185d01160078b69054e024461e8c33011a00fc022800f16d2010c0498c2d019230c47ce87a51f3e033c0588c3b00c602e41a98351188a30d426087fc8163024c61680c9186230cc0228f9d0f4a3e7c06780b1012230f4046803f006a310c0078b69008611d425d87fd186a0d4405c88cf0c6618e43518c450d0e2342067c233016230cc04680b709ae137c61d8c451fd20aa2064c091187a30cc01a8c43001e2da4062d2c117e9024e0488c3d1866023401f8045001e2da402180928163024461e8c33011a00fc02280351886003c5b48043052e0b3c1648c2d185e024e04987551ef608c49238c31188a137c8014093801e2da4064800900863e3c0a7815901250246619808d007e011401a8c43001e2da402180cb0dee134462290030a0e30c41a28091185e08cc0588297059e09dc6168f7b004e1d5495685db185502c60218035188602342688091185e00fc8018c3104661bdc0658c45008a0e3c1c48351062630d405887a51f3e0aa41788c3b1852457462293ef16fa2532058c00f01622da2048c2c9069e18fc910408d806a310c62b86f7011a30bc164911a811b00d46218c570dee023461c800f16d2024461d80c5089a30da062c4a70a09024661c803518ae310c37b808d001e2da404880c51856003c5b484570a0e175c61f409180b600d462b80cb188a0d2461c84cb18861bdc0468045001e2da400480430136115c2838c3f17be175c6208c2b03c6222404883af178502c61538f9c8137003c104408d9872011401a809b016e0234621409b816e02c40558c43001e2da40218297059e0b246168c2f004e033c62292470f5a3dec3f78755255a30ac2298c3d201a133c6208c3b10f2465c04d8c26819f003c0ad8b68808b00d40078b69008a30bc0678c390c5231140adc0cb1b4d033e31084448127051c613408d8dea0e3a022c621006a310c164834f235e46cc0228c3d0dee0ccc1c540458c4211143c74035801e2da40218013006a18840468c2f007a111461c8623188a0114359408d806a004c02186250c4e311461c8353206500d601a800f16d200fc8034035801e2da415f8035188a004c32d800f0086056c0468c2f0ca6033c80180b91862024c1a880591f3a30d43d39057056e464c620408d801e2da404690068327053c0a2408d801e2da41a78013008602320b8cf530521056e0078b69019e16bc80340cf8026003c5b48043016e11640468c38806b004c0078b69008601141a98c3d0172137c4b6400f801e30e40b88c43053a033a007c00f188a1df44cc400f806a30f40078edc806b00d45e58c38819f003c0274035801e45840b88c430026010c01a8c2f16de30cc06d8ffe806b415c6208967099a05c46218013019e30ac0218b8318660d445f3400f82e2310c009803900862dbc6198035019230f40228c45001e21d41a88c350e66056a007cb6f1866010c0b88c430026033c615800f17ce0d44776400f98720a5c5b78c33059a30b41638c2f008605c46218013007200d40648c3d008a311431292470f5a1fbc00484cf09a630ec6208879184e003c0a3403596de30cc1638c2f02e2310c01c803517ba0d2461e8c450efa064a01ac1711886004c0218b6f186600e401a8c45008a1df461e819388a230e201ac1711886004c0218b6f1866064c5f384b9058e30bc01a82cd185a0a5c0678c2b0c4a491c3d381e51f2e) (ReplayFast.packedGroup 6 0x8ce1af820303aa138420481a30b6908c62ab85971f2108be2898485257614e201ac5ef008204dc9098239065200d2116c63b208908263948817108a46b2100c88f0faa207c97983de83ef125469241f3803e4e44219408581a602120f7cfa1243107ae04e80a7044d079634591c907b9078e808945707cd078607881ae832f034c04041938b32453a0c8c599233e15ea0adc6a10666136c3ff414da59e053459941558b521b020a6c5fb259e4f2209dc5f7008104e600f826a826b0c0419940eb82822c5a06cc6bb02f1033e35f9064819b13ac8e540cb8206439a064c0c919f605645da40c982ca055c5c940c78e2a0f12062c43d0c5d02c60598290813724b422f8c0a81332cf49944045807a011204bd2571195024e35386630dbd024620f847519c9023e9f7832f0d4a47ea046c10f22a1022e19a841f048a460202dc2030b65011e18086a0808700842fb83070083121435040359f32028c06b8f21061500c625784b501ae3e62014c71d195d009e428873480231c4c1e1400f8d4e179c075400d84c63e2a005c0f11bcd00261fb8710800f1b2436884db0d4100162419098800712ac0414001806a309c001906900060ebc0148c2f002200d4613800f16d2003461581550002002c05d8009000a3d6c61680271e1e011c6188755047a1de4018916d0f3900160078b69001a0004002800a8007003c5b4800d0002002c00180059866039419f8005188a30e422c80ca800700a461780010016027c04e8009000630c478780068007000c61a8029185e004401a8c27001e2da40068c2b02aa002c05d8009047a00c46148fab004e30b41608325285d000e00580e3187a00a46178011006a309c0078b69001a30ac0aa80010132025405d834b0006311402387550eae498a018d18f1282456a014c00d000200241a38341186a30c40148c2903b2463a014c035184e0ed400083411862002c04f8bdd187a0cec6198011001e2da40068c2b02aa02ec7d58029004e30dc61692c1167500460078b69098e003c5b480b11dc900360059179001e2da406f8c3312da0016000833f188a0cec617800b014a352a000c035184e002c05d800f16d2000404b8005001a45e2002cc2b002230cc002800b0826298c61a40118002025c01a8c27001602ec0078b6901c630f4006c00d1849001600080051872025c01a8c27001602ec05280a3013a003c5b483af002230bc01884c1188a010406f8c2b02aa1d6c61080cc808300041d78011185e00c4272800b013e003c25880e4806300d4613800b001e2da461e917901c630ac4368c328023002c006876b187900360028c39097e13046208c450c964172002c035184e002c00784bd0996132461e9179188a004462040018016027c04e800f16d200240028c2f00020acc003c0451859000601a8c27001e2da40ac8041001a00146178001001602ec0078b69006203147af4001806a309c00580bb0146003c5b4804300b2015c0478001000e30c4614804707ca1d543bc9043026500160078b69006a309c0ac809b001a016c0028041801600d461381df185645e40f68c411012033a002c0411866026c01a8c27001602ec052800f16d200c47cb8f5f1d0e1e9c0028277087a222a02dc035184e002c05d800f16d2016402b808f186230a4949875a808300d4613800b0176003c5b480df1856077c6d8400d806a309c00580bb014a003c5b48031186a07ac0208c3301c6037c61e8c2b02aa016c61783b70cae0aac3d18c43001a30b202dc0411866003c5b4800b01c6236461e40418082003c5b4805b055e0a8c0498c2d046e30ba02dc00b0176003c5b48035184e30d40f5805b014a022c61783b711120234048408b801e2da404580c5804e30b4058c2370016027c04e80090041022e01a8c27186a07ac0078b690062002c05d874900b7002c04f800900b2016c6188c3b011630b411c93408127002c051800f16d20a5c151828f185d022e61a800f16d200d46138159001e2da40038035184e07ac00580bb0766024a020cc35008230bc045800900b230c411e91db0015024e0998f71243d02460058c3d22f2038c5dd408b806a309c0f5800f16d20ebc04587431865011611b8020801b01147cb8cd50f4e003413e808d88a6222a022c00b01c630f40078b6900b203146184041806a09cc1e040358012010c0a6808d186600d40228c2e806b00d461c800f16d201040588da680830234619833b001e2da4151803518720024021814d028e2f640a783af001602ec226827b172e116461b84531ef6023c62191790eaa0104615408d806a30e46d5800a81172b9c005403580160294220400b801e2da40048043012630e40458c3d001600d426e8c4103c607b46158c2701921fb201ac093180d002e0058093187200d40468c2f0676003c5b48135006202447cb805b17a902460498c3908821e9c0078b69006200d409a800b011a30bc19d80931872135c61d805b0ed21e1c15180b7018e30c40218091186a102c86683af07b20f9413a8c29001a0ef40cb40c78016024c61c8035011a30bc19d800f16d20a8c09a8031008608cc5ce919d0c421ed48ae90830b5e30ec62280b70d0e0bd41fa8ffb1869022e0058093187200fc01a808d185e0cec0078b69054604d402184d10116032c00980b906b230c4063813b1739031e04580931872))) (q (ReplayFast.packedGroup 6 0x153c3d840958586013c0518bb90072014404e8237051e1df431a8095067202fc3d98ee7058601443d787b502ea06fa19cc039046e0b0c02780a31772014404e828f0efa18d439680951fb21e247a18b730c2a053c06e80a11dce2ef4807812d0f161c6475c80bf0f660ce41a2833f1a8e31ac6f88d671bda06ec3c2904e867306fc0bd83a8837f38fc19c8e12817f0b0c0278237051e2dcc0518bb90e5a50bc79287ab21c1025601c82c3009e028c5dc8051013a08dc147877d075e03747738bbd201e0c4c04a80bf037e112422784151b4605ec6da8615088e3632227ce9d1b3a324c0bd909b19c51126224844f1ce618543bc41bf9c72113c3db40bf80720b0c02780a31772014404e8237051e1df43e180dd1dce0cfc05f844f0892389c30a8692817f0cfc04a80390586013c0518bb900a2027411b828f0efa0c4c31a872d075e3b9c5de900f017e1b3c2a140bf8586013c04e82370072028c5dc8051051e1df431a872d0f120374052900f02f636d41d48615096e122434d86b702c5025616180510626025477387c506960cfc2df80bf260605d470e40bf8586013c0518bb90072014404e8237051e1df431a872d029e3b9c5de900f1a2233c4623817b0e32327c75b802b037e159c2db80be8b7f1f1419f82c3009e0c4c06e8ee70b7e113c68745bf867e0d2c04a82c300a2053c02780dd1dce2ef4807930302da428470d8d6b198e16fc01581bf017d1f161618ee7177a1f1468a8d772606104471147c5858601445de833d0fba1f1498184151b091f163e282c3009e03742278d368fbb05d420a8cfe8f8b34f49818e5c8f870c4c1618051046e0a3c1d78ee7177a403c3d987c30f5e1ed40ba8da3082a38fa3e1c7c3068a0cfc6b38c6b1be6426c0bd8cc08f871edc19c8e1318e635a40bd909b19891ede71f8c811aee05ec84d8cd28f6b3b9c3d78d07067234523d9c54f0586013c0518bb90c6a08dc147872d01ba0294050809d177a00e43d8c7890e3216d475b85dd1f011ebe773834b068a0cfc68193031bd51eb63d68e31068a37ba3d6c339067e38323d5c0630d9d1ea6734849b191d1e9e1f38f548f4b063c9f646898d521a223d1c36906e6288a3cec71b0e3a2bc23cbceb70a71150e63e8d732136333a29fc7970a8614fc72547979c9a150472c478f951a0f344f5478d8d9e060a3c5c72d07891e2638c87878a2e00823c1ca93079a27ca3c0c99d079a26a224ac26d0bda44ea0fbc49503ee312c24d8d328eff426c66546dd8dba0aec4fc477d846e3a0c3bccfe704d91dce4fc836f13ad1dc6687909b18f5012e0b680ef0096051a3b5c5ef0ecf1724157475f8a623bca3adc04709b642da3acc2631f1617bc57440e5809208840724757932e0f4c5404755814a02842d9474f8bee0bfc34e474986020cc23a3c26107591d0e28b80fa8e23018497546fd8bee4bfa378cf21148e436a375c89f21851ba64ce8661139d1b6673d8e030d0e39aa147c04f01460a3a367c03927b11b0e1268f828d7328745118f83143d1ad689784048d671c641d480f300411a661d487190a6210ca349c23704da00f403083a900420464219453d8a7a14fc68c46579f3212ca327c07d26a111be2a98f1d0ee611ba326c209105e1702325c2ff0bee36e2324c485213119166e8871721dd18fe2ab85110b2e40a22f5c5eb239518be39185990e71188638d92ec8c2713bc95745d7883e04da2e8c4db0911169641388250fb622542d245cd933a0dcc4e945c98d8e42622dec18f0a1e1316762919480af015c2ba84c51051041612a8020817b02f48e641038cd2274a080c5bd020a040c0808a528b7b25fc4b5810912e916be51d83d312f516b65078a708b4b5094a3b45a19bca20c438e842309d2157450a85c7037e482a2cfcadd150107060e089a68b2727cc2c1c3d114f115e659490a316550b261648ab1065913fe13189de89e71f4c26644d3831643a2266c3f51d2513264c883d314f1131e288859d0a8d0ade32e82b6897f154c4dd44bb8e4a2832144c5fb051107262fd81c885eb038c17a41f982da3c4a0e7c23b0c25065e0e78196836b07e40da44b981ae505a258c71d10dd11fe38f8a7a88fb1c7c42c44798e3e4f9a22bcefb1da612ca22ac0d32539110e2558430887f161c77c441b8e2a0f1a04dc09b125a115c227844917fd026e04d841b08c6116c604441b9cc211a45fe409b8136398a209c5c10bd615e2201c13f02fd0fce2cd89aa87df166c1fe8fa287bf16644d543dd8d560aaa063c50b2636031a1dec28b04850ee6277935c876f04740c443b38aca3ce21c5c18f14650dde77d84ae86eb17b4877436b881e2192065c71d01950d760fd81b086ab1c6c32f834f8bc23bfc73e4349885a26ba1a3c42b0a1a040c90e409b813639fa1a1c1090a550d06540833b87962a6219bc337166e1ac459c43378d521aac59a42f589aa1bc2179c06d1d820c8a178c67727450ae624292bb0a2e049215bc5e11d1a3e6c80d42b38d522ab490c42af8d421a6c1ac86d0855747ac36f405980b23eb2154c30704850a9e1ca83a482e30f141e3835b02e10a960fd840a8547063c10583f31e9e42e48ca429d855a315214cd013074d0a4e126883b0f921e5c303427d8bbe1c148f1869c84f7010438b90f084f30fd47dd42779fc609c213ac6470d4108f62138425158d) (q (ReplayFast.packedGroup 6 0x4954390803b007a0f041f88e1f007e00e40c38f37040e24944a98919087a14342a98c0b1bbe34b4012852480330064057c8f5079e22d200cc017007600e40c2811f0032005c057809f11ea249448c83cd0aa6234c86588db074e09944a384330e7a109c1c692711c51006600b803b00724964056809f007600e411480971169005e4748039003200ec1e988b5030e081c0c280fd07a2234c01e83c907820fc420d801702164c2410e8953025214d419f841f007a00e4447889710761f243f1841706c60b7416a865b048a18541d2941d128d0d6675d833f8e7a22f44b040259016205475d87e30e72105c2d18cec803300ec01e83c907820fc4729841b0032153c9839309078e1c8401288e907a622d44a989250aca10f448c833f068a202c75d88170e72463426385950d4a1ac4497895d216e16348ad869c868b14342a78524867f00ec01c80fd021205fc10e88c4867b055c5d64339815a027c01d80391e86089c723818685871a9c36f428fa4c21c5c86d426d8a7e3472134c5e10cba18120fbc30707d907b639583ee83bf077c333866d165d077e4f9865f13e9074634d86a106b249420dfc4f709fa0a7a0a8c42d2509052e23a933a81f310f474740bfa80214c47a440bb8be208dc30c40958cd22af203acb310cd22ce2039c05f113501563e09474805711146088001007200ac22080ab014a013c1408eb7029500ae5f7843280030b0c02780a5088208dc161828f009e028c5dc872d013a00e400086430d6600e411b82c3051e013c04e80a3177200043218ee701ba18ec24a89b50e5a09a4807802b0e921e2421789a3096500ae11b82c3201e3b9c02780dd01462ee400082690c7612546118039051e02743968643012a107c1898055075e2ef403a802b00e6324469a909b1b3501ce18983af00e610543b84073846e35c415d89e714861e244f7402b84d20c4c02883af009e02ec05080a31dce2ef480780bf01f233f462f802b02a201cc3b08f89246a10246c1415189260d8205fc269062601441d78ee7177a403c05f80f988a21b741a28d0c817f0ebc05f909b082a31fa05fc4151a2501d611b82c3201e3b9c02780a317720004134863b1846014402a8bbd017e062c07c815102f601d465e841519a1054601c823705860a3c028804f013a028c5dc872d0002190c04a8bbd0f1903e602780dd1dce2ef40288339196e1054666407583a2114403a85cd199502fe11b82c3009e03740518bb9000218ec147809d0e5a190c01c80210e321b3c07c80be81d33a1474c84511d4102fe6528ca908a2329a02ac23705860a3c02780a3177200043218bbd00a902563c48ed880ab153c39680dd013a00e43c487191d6e3e04019d3dd0bb9000601c82c3009e028c5dc8051013a08dc147877d0f660b0c0288ee7177a07dc000817b1c5a10546c84001867e07dc0df82c3201e08dc14780511dce013c0518bb90e5a00e404e877d0c6a09b404a814f075e037405d8bbd1b6a26bc0198c5b191e31e400081df228e1b6c074896319a900ce19f81f7037e0254161804f01462ee401c8051013a08dc147877d0c6a1cb40a783af01762ef402a8033196a365407484c119aa07b419e8d9280670cfc0fb81bf00660b0c8078237051e0144773804f01462ee43968039013a1df431a826d012a053c1d780bb03be054466e8cd71996130424d802f1e0a0c4c18b80bf198505460ef805501d2054466a84c10f510cfe0fb81bf0586013c0518bb90072014404e8237051e1df431a83af01ba3b9c5de900f1c56321c73f8d8f02f6336484d8313062e02fc70341f78586013c0518bb90072014404e8237051e1df48078bbd1dce0374396863504da07dc19f8c7b082a317219fc2c3009e028c5dc803900a2027411b828f0efa2ef477380bb01ba0ebc3968635012a09b40df81f70672053c02a833f196e367407484cb19aa07b419e8d98867f01541618051029e08dc14783af009e037405d8ee703be105471c8ccd09961fea19cc17b1c6a10546cb426d846e185434c826c83ef111c19c82370586403c1478051177a3b9c02780bb012a06fc0fb841518b10ce611b82c3201e0a3c0288bbd1dce013c05d80a3177202540df81f7097a00e404e877d0c6a1cb40a783af00aa111c19c817b082a32cc0748cd503da362c19ec78927b90ce620a8d8883ef07dc0bd84471c5107de0a783af03ee111c63b41f7897a01542238d6d1992077c3fd41bf80720b0c02780a31772014404e8237051e1df406e8ee7067206fc0fb8d0f1a2205ec6da8615088e342a0fbc0390586013c0518bb900a2027411b828f0efa0ce40df80dd067a05ec6da861503ee34dc2238d2883ef0b0c02781bf01ba2ef40fb841519ed07de19e86db00720b0c02780a31772014404e8237051e1df40bd8db50c2a26bc0df86350e5a0374052900f0f1212dc24481f715b10cf60df82c3177a105467c43399dce0b0c02883391a1a05d4716433985862ef40df841519e906fe16180511dce2ef4981817513050256161804f01462ee401c8051013a08dc147877d0c6a0ebc7738bbd201e02543d680bf062606fc19f8339260605d4725833d1c590cfe1a2833f191e3a246ca909b02f633721a2ce2d1ade31e40bd877e867334c419f8d0c837f0b0c02780a3177200e4028809d046e0a3c3be86350e5a037405280a1177a) (ReplayFast.packedGroup 6 0x518c3db410b8e52042a3d5c7ab074d25a63398b8291df23bc4b48211138924de339893697431c543f74989866a0ccc1bc831092db25b424580b5226a2622544c37905ad28465088a88973f1a949f84af985022e7a553c6a90975284657c8a1124fa2a9a5c4c12121562e2429c438b8a2216741c54495892a0ea25cfc2fd04852476009865b0e2a24743674b9d83f63e4a5cdc3e907ce066c70780b8973306a45e8858e834b0f9c1f482f9034a02e25cbc1ab26f52e4e89a83a897230e9c12b891891a7194c81a88d294c30d641d548d38b161c5446942a5874e29841528f1894c329841d3477f833e1ecc0eb83ed03a603ec03b85d9247a1dfa563c42d158d2a0e1c084ff04c62a0c19a4b8d884628525c4c25f0d9d2e0e2f68a04827b069409e4b8191d20ea25bece55111d2dee20f893696f30bac651870b23892dde3f2865096e703440ec4b6fa80204925b6c7b103b12dae2f691dc96d34e545744b3b8026196c30f8b3b0a692b1e32d81510c3e045c5634b3b8a2a2c5a580c3b326e51a361759405245a1a32505d0a31602282a58bc259004126ee2f6872d0026196c4dd4ae18d9e2b82580c595238d2bfe34e83ff000d2bb62f888e8954b185c0a887130e2e05c40778147016607fc5524ae98bda2582573c8e922152b863f4879e958f196c00986170e2e1c4c3f64a8389722a0a561cc951aae06ec6cf4aada36650ac34e4aa58be20a440084a83810203546364a6f852250ac9074a5b828210041e04a59a10e0f020c2d401030929360c1818500921d8a523ca4d113d28f63478f4c941f004c32d878a81771c4c05d4a0d830a2ef40c140bb878e0f1405d920293db10b40a8861713bf17c43f449c789fa13dc05c49c1814a02d411349bba3ba0a2c4b049b5821251324d1c7550cad266e0328330933343f41e04989a57a13644b6424184821a7a4b7c04f02fd25b628992ba92cf1b3c38c49638a261c624b0c6cf22d12576887888e92b305cc1e3495385fa0cba4a7c3ff080202e24a6c3c7028e03bc1d449478d9e24b2497c5f5125d25062d981fd0b2124be38b892d8fd214da492c7870b1524661ac83a8843308640c348f58a2640ea478d06106450ede10e83b68033143400c48e982320082065c50d0195236e396828715ca1f7246cc59d0a220f0c1e383f1025a3f02469c7170ca11d0e0d0874291a31f943c448cf827e0082465c3f5118b166c89e46db87521b6c1d348b58866497a44dd157226522661d38f19075222360788124911743ac0cf86b69113068c86f83ef110f080c897420187fa05dc2cc818f0401220603e81d490ff0bac8c8487b8b2a447a432c18f10c921e608f91fc90eb44b43b2486f8ff601f41e4486d85c209f2321c6a90c85219643e87d31f6d216610e81d3036a060a422c6c50d8e02e2416d1a3061d0266107806d013120ae38d8ca0905320e442693a68ffb14e41d585150ff9209e051908a903f0de41bf80b8902b028c7744809a51e089a1e4d1170a6e14541e481d69003307c0ac8d3a8fff01f40eb819f236e0eac3fec25b00411fee218853a8fef1c5c5a747ef8e2e4c7a05fc1fb14dd005e00b80be8f2f005c3cb4711802e1c423c4c0170f111e1e00b87868dfb005c37e47ed802e3d22082c01702091fa600b92fe8fcf005c5614275802e09d20f9c01703e51f9600b92b68fbb005c9cd40cf802e033a193c017064d1f2600b947e8f8b005ca3947c3802e432214fc017053d1ede00b92528f6b005c7f347b3802e296a3d8c01715491ebe00b94348953005c25447ad802e4d023d5c0171d3d1ea600b935a8877005c21d478d802e411a3c5c01727211e1600b90168eff005c90b477d802e400a3bcc01722e11dc600b90008ec3005c860472b802e3bd236ec01720311b6e00b8ee28daf005c76840b9802e02e2367c0171d6d1ade24d90b68d67062c2c746a7a11e163a098c5f302611a6643e888314863cbc41a8693883e104a02ac05518a9191e03e83328c871d4471d86e080ab015442146278dae12722e6c0170bde121435083070f0e005c24285ef0d420c1c2df9472837f005c87881a921b612149a68f2109fa06fc06783050d3d16fe00b90f1035612141f282748a870c1c1f3453f81aa0e32295c4331e41148627085b28983436c6db8717090a0104918858e8043005c0104043802e10c487881ab008512f638c849b802e191a24ac111089f005c989444980ee1d221f7c0172226434c17e8786879f1c3434543c9a87607621acc017284501ce00b807d0666449c1bd838322a2075c03984f7244e120c26c8481068a1fdc1d5889e868b007c17e943a867f037c1a6838e86730a2c98b422981de051a085c5e7138d02be5ca816519f902b60ac8157176d027e286944c807f1a9c8ac403d8ae2122201dce5f1bb6189c72840398d4e29fa012c53f1a3d00662908ca2802f009405780190a9e005c47a83cd11a600fc01e83a707523cdc122826501fa24644a384270a56204441f918121ae18344ae89530cb619a432986bb12c1009600c8017015a027c01f803b0072387c1d4892512a610f4012856b116a048411188c504162ebc0ac8cf4804b005c00c8e1f12a600ec01e8925075203f41e083f11e6e0ce448c834506b2202a00cc0170032387c012803f007600e445a892512a6156c21e8c0b02b234b2012c3a901fa)))) (q (q (ReplayFast.packedGroup 6 0x44bc1f48bd11f5e07d42ee80970e7a2dfc0fa91e5098225ac66f8ac2854705a42b542238232512c010416982c203261d4944b019105860b480a7013a088c8da8161012e22da0b0c1690156006c20280a7013a088c0b08125088214cc8da806300ba0a8c19e84b50a0905a6636856f075231b46188c6d0866005422d85db080a0b3c6368c0b012e002422d801502d213ec0928f9901e225ac5bf8c8282d331b460580fd16fe05a222dc2cf0136116c63680150e7a19e4319863d16dd15be3a3826120d50b3e636856a82d31014a038ba312fe2e344be415982d234740ac8bf882d305740b48b8685471cf400a40c98232113a00ac22505460274a2584351efa058400a91b50156029c11285b1059e2e8c06483f511fa23fa167c8a31162229444e8201115905868da805d00be05840048c5111390a8e49082cf0546226415182cf0ade101411285b91efa036c95089828b73101495085b9080a0894a038bf902ca35fa2dcc009254225cc4bd8979132a2d6c481456f854615ba11ec71b14ba19a4439823d107e182a151c2cf044a0a8c1d383a91e320a9413280fd18b2062c0518f7d0ada025c4b5898f13221c6c52042a38752046439f82a30f1a3b5c4c042a3823203f439f856d080a0b3c11283a704ae099436785b90546501c04b8bab1efa3b9c16886fb18a645dc23384510c82392a2dcc97b12f20e6c5f842a3880a0894a05907f257a501c2dc8ab5131e2c6454882a313912fc6004897312f626444ca871b234d2eae68d81571af9260637986f905bd0b3e167892184c22604490873e97472e8c0b28157170d2e8e6798159175524861308ba30cea24824c0cf7d204a036c19a42cf98da15bc1d38c2f0752049407980f121e2302c1328225254216ac167912f01423ebc7be809713022b0c4b542cfa54215bc09280f1044a315c81282ce94bb1c6c52e433d880a2fc419e8008985f0e9c132825718da10cc6058021075203c4950856f010e0894167912f014202d43478f7d185d0b3e20282cf1dae025c0048c8312d52afe33a9361268e1aeca3c42cf98e62afc167898298e73b9c4c14c6d874e095c5c04c6b9d76318638d887c98bf1c6c32f8eff22953176a1b869a98af1014613856d012e002462b4c5b816602841c64c59a81640dc1f44c578b56260472c4c539a42055c6c14c4fa66251321a3ca23068e265a625cb2b0b362c4a623c1950041311648d893d0aa2249a621c309000d17f657e899713a62c842fe8abc868f2b6457e89d316660d1c58a4c23a64a308a620d3b91f4530fe50a8adf13722b8c1c58aa887bb1c8c1ee4c3da1ee300226cc4d90d3d30ee3678b6e98731ac40f24c33a78a1632611cb1d23a62bda60dc3a704b6246255fc43308b515262128427157d0cf62a4833c90cb273458d8ab710ca2a4a2deca9720c616f25ffd44b0db52fce1af908088db3a546198e1088cb308c4fb445b88b61194236846108ce2ffa5f8cbf117e6113422f8e4897e339145f884531c85301622f84531c49116e2328c0508c6116c60d4c05980a11a47384c1f92e2158c4f84c17861a090a235c0790a0d1196235846508ba117c60f4465982e119474d48758d764d1c43a936082631aec0984bf78be218725f9cbf3088e2fda5cacda102ae34ea400c80102d205745ca4bb1a30e1a825c7cefb21064382116d12d045a24e25c5c9970cd2264219ecbb1067a055c5c78b8a986f14d417186ce981b018c24a4007800e1a7231ccefb0c724382601cc03253e303261acc011e063b82600c69d0d3e018c24d446b9cee39b42358c0087630ca41f640af815e0ed41d88d1c815f34046eb40ad815a02ba2dec9d115f62aec2de8b1e98671a1c7524c3184ca41ac87c493b864a24ea617c44101352536396894c97cb3c0c2204be397c6111c5f2454982b230bc2a4433d867a1522617c45f089a34aa616c9710ab627aa615cb150b3a2c82614c6a90555309e61385630aae2612613c98f0ab62c1a612c42d0a01308e4f0847713dd3086337866313e930561758a12982313a456c4c0b9dd60ea21d6d06b0759302638e8873107e109c302870b194500ce041911d0065301e41d884f243220849ef4bc3823a2f0a5fec1a100412fd620786e093bf0b8c94189df21dd2f9e2f686730c2d2f86302870b0a512f7e691800d04c60e049bb86771e890af6030805d057a0cc25eed1f70ee24f8405c4bdb80de1cfa35ac7b30d6a0082541c00d0cee2a0a5ecd00f210a0cd2269c3e109a632e25ebc2e328a21b3c6e84bd58d5247ba5e9c2e3179b10b46e893830d9d2f2e4e18ae09793178c7b64bc787da22ec0f04953870204144a94bc58dae1e2a5e1c21d22a21fee2b287fa977f087408e85651edd046e08d910a94cf144c53392bc977b0e9c1f3824527e92eee6a2861e9773097c1d3433fa24e0cfc3234bb786664d0c19a4bb59df2227a08bd28321de045c3e146b5833e02fc35a4baf8f5a489a5d6c4ef05852e8e1c08ba28f5f47d43d74ba78d9e0bf49254ba3865e0cd4758904a95db43bc1718aed25052b9e8fa821f15cd272e2f089ca834b006c0d2488ba896222a3ffc1210ffd0ede2b283b687df31241f744c78e4a131a0f9c01d03e52e261778b88867317d419c415b82b61a7249ac71b10e10c9e02e83268e971d2c49a47c587d61f124e2c3eb1ccd1f261f587c88f6f) (q (ReplayFast.packedGroup 6 0x9943ce802284170e9c12280990416032419b86c9029a19e45b38022841709945764023866e21c441e85fd240e008a064c09921960ea45158f57019204440b3863281931e7407e82b9041621c443e80c9101e3aec6118e8d0d5635047da45fd95722adc97b8abc8b032aa455591491569158699885288417274c2b08997041617f221bd3eb10e1032647f8bab0cba2ae457b8b1d264a23ec4c94099813222c406443478f3a313c4398af715e24eac57e4211a0a2421c0ea40c98192432c04c83a7287a09141d480fd1eae4f047a1821082b3509c0ac4211886e0e6c5bf856b1c0222642c0903f0c81032604c80091e860ea408a81471721026631e944b092a0d1c31e873d074e0994064879d21960ea407e8087048a302c44685692542089404c83ed07d2481c108809705c20fc430582d10002470c44281490c4a358a1a3c0c90c7a0e9ca258265048a432c1d48495111a0fb41f482e107e21e7435c834706de3b0a305c79d0c162b4c4e6934b14390326064863d8c7a00248658697010e3cdc7ab843707361e741d48111113a0e9c1228257287a2b8c0d6878717623c0c054801312be0b1436986d8913b1a5c1d481111eae0e9c1228257171a1a940108013124e255c4a58725087a22725d8c787086a4c82571d15d17622b8a34bc69716fe15ac7ab843707360ea407e84451cc6285460acadf087a2bda34bc63d0752046434b4ae395a6273450e8b0d165e1604036843d18dd1a5e8e7844e8c7b18f41d38265048a2b8c34b871b106e481c423842515aa2b5c565865f2719301e13c8b1295c71a5c51ac71b17611a5e51a8ae28c7b0ea41d3824501fa301c7ab863d0f3a1cf41cd8f81187d18f63ce814d106e21cc34b888f107e22148a5863c981b1c6c8174c07a1960ea407e8087023e301c39e88510b56089404c856d184e08446cf4c07875228ae004811f0232051c24d90cb1eae0e9c12b8679180e310c051946f1455301e13f82831885182e4418873102620fc305870b0bc214a457b45818b022cc25fccb1115ee15445944099844a0262163c001058e319247fcb0d132223fc2aa8af0868f0d1c4cb4bf18cbe2ca25d8ceff0c810eb617f83ac868f274c10583469757273c32e89cc813325cc4be896b0132263a5d4c4890d3d2e8e1e3816d05b52e560a3802086bb0d741e0499993320fa2160c25705820ea40888c0d0042317421a80109307033c34e42c19e86095c160873d07520444606802118ba10d462281eb1b8a05bc4c14b938866050a30dd0510c36163257ccaf900d12e3660080610041051e053843500d2051c6e249e38d56278a5c5c2af10ca135432b4b8789c20aba5adc6ab22b12c3e2728c0695f31c5c146498b8e3622fc4c54211841608444e44ae396622b4c597948916352b0e4e88a411655284638d941293c714248ac49b98342126a4d0c5f515f12606856937e92f70dbc2b049218bc63ef2481cff30bb6076216cc28105b123fe4c88af116362adc47d89cc82c305844b548fd8a6e1c5499148a5938e195a0b3c5f702cd1e362f985c91761160655b82eb143914c682c89a285470a8c29c444d8b0212d2130cfb11dae3df413084b3014202943aa8531226a2c3a130cfb11dae12da0b3c49b0f1a01846004009914a1cf4004415d98921e1c2c6415995f646ac57b4149972a05740b38cfc815f103c2088ba91ade11346b64009801222c40048405219602bc5c8806100ba02740548013071a501c13088dc815f00241d4812121960e9c7ab8f430292101416882c516fe15ac0578405280e05644bc48b1a8962e42456c0b71af5229617480089147504c3108b34913b178431591450c0d226657d8c151551188e31286231ba90ba65c882e92371147e4398a15194620fc28f486581460294368478d8d92126c34a80a918791a5e41b8f01111e18f2068c0d102fa07621a9c353071908f634b830e8013002411e944b09291db62a98af08e8f038c1c6423da19608f22dcc88f0e7116c63548afc875b5154197439b8b6216e4578423d875a1cf47ab8009047a0e6c79b91e109290e6e79b879d280e0e6c79b879d0e621f6c438880f107a0e9c122874715f64c9c5894747920a278c3348a10847b3d5c11e463d956e2ccc5a98b2e847b002411e894b0929116e780918100e908f60048f37074e0ea4122823d0e161c6c438880f01fa4cd422d85b11e01116e3348afc87372adc5498b310736116a2dec78703590eb61d3826504ae09141d68009280e18f42de8c4700361ed22dec79d0b7a21c4432883d13c62bac5458ae3155208044dc4641a1ae460459a463d874e099412b8245001218cc2ef87b5002629744a5463380d212522dcc423084e2b4a2d8c425084e2b222b7c8dd05d62402260caab1342285a22dcab7234e28721d6cf3700110cf64cb89931f0626420a4d02d02910b3e2f0899285471c5c03486ce84c337f47108317190905a62f08a5c82c3083c4c7414580d2033c60040159652166c588400982d20eb413081611efa02840b483ad05a2099406e8a63204a1db400a82a317260514004873d12d62e2c6c18c85037635520a2c14505470ea4446912e828b0eb40a282a3086612da151c437280e0a8a0a2d02d02890a8e5d58c5308ba345c0ab8d7882d305847be809d18d905860b083a918b20e9c8658015054605a409280f11e32) (ReplayFast.packedGroup 6 0x1cb41e183c50516233a647d00f009e037425b4c8784fe095416b4c858e5a159449791dd0516251a3fbc7f7190710c45804c8185060de416e40e589f601ec1bf80e498fb107c7804c77907e1c6c4394a8985062a22494cae5004112f60cc84bd05062b92093c01b014e10d409340f38e5a302c494930901e618d438c4c738e5a4c241e18659119b050481842118166296c0a0821107810b1603e8bc3023a23348a882150c4a0e04039920104aa0b1408284a9027e43341e04c6d8cea1cfa05fc11d028202fc1e04c6582820f1a62ec6e70e9e10c43cb49a1a0ce211416046c785821b1c362843b0172207c03d80e492cf1594143872d15ca24bc0828251125a31744d0896698bb10240a08762925b02dc1af931e8ec70a1c98442cb8a261f72164c27f0596144c8e782c9188e1fa403d813f202a1d8c0bf43bf8d9e24b40cc83bf00421fa480a817f138246640f890db0361066636784bd027e044c0cc901498b3095408287e9027e05fc1e08815210d0a36146946d0171314638a87130a6a090c20f82e112b526e600f827f28d109de913806300fa449c60d827683a3148457c84850a2650340e889b91865085e8f08009244e120c62b821718a1315e03e942d22a1314e17f864698a31d8440f8c4f85f64802621c26f0472410261fc4b30d361a8403c8710987b067c1f642af855e16a44224c37847209ba3b3c4850b4e16a4259807901721d9c38b849b034243c25c3cb870d3530c60bd817d22a1148687987170a4130be6118c08914f21c44538a5c961f1aa48998c29161e223a60ec0b7090630741204c23833e043c0e94c1d8906135425744bd8d9e12f2604c69d060e00823d9c69d0d36383c15c4521890a49846db8b990a410abe24292610f66211415747b3890a06742c745438a861eca602c48527792e365c68c4c97eb063c6a842a1854236ba314ce4f0c5237625f4c71b049a3b0a09ac301255204d41f38327915a0c9a5f1c30126fd010e02181be9763033c34f4bab8a1614da091c56d024614da5cac6a5213116fe242804721621c5c2df4b91860205e4363937e842716741094b8d873e29725c5c72d0be60a1c9ea4b81850e0b023d1c5650f452de61fa886c96db0b844d64b6987e242c2316c5e1107a2124316914a8a47177c2914b678d4a0b0259ac8450d391736a3185cc95c709544d042a98bee0aa2552c00900a1254e2168c368beb00744a943bd8bea0ef23d7c2670f5d1d6627f875894571c745bc40198e3a00624c5c42d154922268db8b6c8aab512c44441e9813a2492065c5550195015e0f4805692f73124010476b816e1daa164c2c505910fce39283f2864f0354193496d86da0bca109c511042525362a792f491ff04541d548fb860242dc45d8845000d23be9ee92d291b7473c2898b688fdf144c8b44773814a459c3f740dba67e19cc3b98287269e0b6c06d8352916f1eb449248b18ea2148e8f78523113b1a947644899887a3222442d12b221a1fa42b6423f84fe0aa20b8c713078605c409f823e90ff1cf433f41718e2e05c2414c445091e138a3d1c96d222d1d2e289874a8eff0bf44b047738ce64b72186c72d1e4a0c34763882d016e1fba068c17b01a102ee05d86188e971d2c619470f8f521b3c01085330efd11a618384a888c7118c23482ec8db3107c75346a7890a498402382af09c202d4353415b8602056a34bc4851716498231ec6ab17ea4632319d0971f9644d2312d02103b1182e14583bd26124c842fec141219908362ac820c82633bec09844c587fa063c2624201937a2aac1008a8c8b030da46f544c184b60d6224ac7a30ee508fe11f87c301520a42227c7c30f110d1e8ae90830d3d0ba64ce89e100da275a160c5f328910ae624180b884cb044401042619052315212bc3cd1529088e2778f5084171c5c34d41ff8a2231320b2c3a704b62e020acca1700da2b2a092c6cf0f3d003e1e689e68013003c092944b00120a1c98483a901de113a0a3c6691811049600780090e5a0a1c98483c303fe10d420480b706be04943f788da824b4c2439683c303fe253204ccbe9180a2f8a011c43b0965003e007944b1722003c86583a70752512c0a3800f289612540118099001e1cf41d382570752088c7c08f57024a302c1128569111a03cc1f490f107e216ac4288d391b3e23bc0ab92071316263a011c00f28962e4400783a70752432c011944b028f3c64078844e8047003c7ab90cb074e095c12283a92896026411184950f3a03f4092888d01e60fb41f490f105c20fc435c834712f63b0a007c0230012432c7a183a91eae0e9c08a824504ae2e54007873d05d1032682c84b2801f0cdc0078abd14462ccc59c920707ea21fa007c337001e03240a38159166a481c1fa919082b34bdc41c8ebb16a5051e19b800f01920fd435c8f8305d62cd2064cab9140e17f432e91f922b1003e55b8b2f143a2cc41b7800e8047032401190cb028e0ea407e83a704ca1cf47c0879d10e2203c2c0815907ea513404f870f0981051e06480230012432c04c83a9074e099439e8f8105821e7415c82250ad216ac4288d9f0822481c7d140c980460e9c12b83a90232032439e8c4681930ea41d382570192008c04c873d023e432c1128c270ada09842d588511b3e23a460e8165116d032600483a90232047c0a3844e8047032410583a7048a))) (q (ReplayFast.packedGroup 6 0x287a14fc24d0c0239f452241d194e2043652f8279147502fe2898c32802b00542fd80bf023a454410a807d058a1cfc1c09201190e12a43d48c311902222418889c7241102fe00a80bf04aa04746488796817f005408e85fb0a7e16ac428810d0e7e0e0419780bf1512321c16f86cf1e7205f40e981d1070232620e8d0511ae902fe1c0832f023a317405f8e8b05f21bcc373882917b902fe08e886f156202fc16a90cd0d7d04362fd8c6d0fed035652f93ed14d1020e58e8ad5162213a41184015821a020c06a830d023a0054428829f03a10c364db8c9317e10a7e122811d0cb61c6c439890910fa20fc4188f2f27a63b3423a824f0a76153c209424f848a00242fd841f039e09bc5a782390d42190200ac245001217ec88682cb11ea30dc20f81cf0e421cb40208bf10c8220e475d884d0d821ddc2898a0b00290356041810d0012093c06a85ab10a207441868bf107721c5c367829f0bf90ee62228f390a9e1c6c8f68f91055209342288dbc8553297c208935683a319a432f8b2119262c7206ac11d0bf6144c16587430fba07440a64083821a047438d85fb194e020c1228ca510a221cc43e883f1e5e4f4c06a8b0716324d5c2bd83f107ea062c1f48ab481ab17ec0048c830a2a3cbc6528909111e20c442885ab023a035474593d1031615ec5348b031f760fc420787a705c22fa206ac5fb190604744c6843101a9020e086853f01061c5c1548107047e1b3a154c9d50105035629d80d18a9e197c1544083823a3ce442883b90a9e196c38d91ed040e03440ec808301aa0b7a29fc11d0bf632821dcc9b70cbe23f459442a995aa005495c410d8a7e0474004871b0bf6043412782450772237c14485430a76153c50d8a171f6a0aa246fc24507721c6c3d9ca1714324ccc50343b9823a4434165841f140e286c50b860d1f4209e2127c71b1436285c2ab859b049e0aa650c8a3f26ad093e50b8a1b0b3604742fd851305961d0c0e887dd14460ee450f410d823a14fc00485fb021a16ac12782a905123a2c46f87170a2a150c39f87b300f211a40a247b383b212dc10d86ed0f65150e08e854318860ffc24184ab1111237e08e80090a72073c39f84691886260c76a84ab070a237a154c53f021a093c15485150e2a0474585853b0d9e09fc990895927f6074a4c6c7170e2a0a1c75f8251125a2632585c8510e2e1c54122841f008a1834990841b10720fc40a08ebb0e7210244969206945f145438b826f008a310c11c93210836120c34e935917e50aa6122811d18fa14e2127c24f051212a413f82a8849f093c4eac6cf0bfb09fc92593210bfa106a127c24f1926002408e8539083e327a46fc04923cd229e6548718849f0024186824e853f08fc144424f8b5617ec42886791b8e09345408a71077229f2086c11d0a7e00242fd910d0a260b2c20f810d19261d0c01081d1047204ec12288f5053e183439082931072223c426824f0eef1cd439c83f5283d1b066038aba849f144c00a8a0b1895074608e8743004209fc6498513222e0744389824f0d823cf412183c128e228ba3a1c13f0e851b0608e8513222e457c86186c10042120413f87e704860b547b186bf82ea0f0214fca7f14fa2754453424fa4c243c486d86bd0d7e06743aa829e83a30474289911703a21c642fc827f07860f1c30d817511bd043608e853f0596443420f8b0b023a144c0db851b029e0a5c2fd83af061a19e46388713195e1b2419b8dc919d60934127810d07ae1f443bb4cafa1b612145c34c71823a002438c8ca9105a1b2419b8e151b9231c46754ca98bee12f264fc71b13fa504c53e453f8e36327c29f8ca7994e286450d8a1726ae21f41f883f51e5e281c9968fd0994f047488b854f1436285c90d8a08993f1c6c2fd8245194a214452e8f010e0a178464f8c94994b0474650c4312219327e90882508a7f14fc2a7811d0a7632462fd84308a7f002438d853f19222144484888f193e29c452f91ed08223eea64fc71b10e620fc4fe824d229623f464ac42515a93246004811d0e36443420f941313fa23f453e453f801232442d58851121220c429f8a8114e24ba4522453f8bf627f4126841f1b8e14fc33c4c91823a1c6c886841f13fa2a041b78ea922412e063968b8092b7093434848a78d62256a120c48304811a4638d88a681df4c240779468852720ec149869124b90a6600482988ee71f743f2860a8def1a9435482c114fd0b2e290828882d744ac886817b05b60b5437b93af096d013616b82db009a012429b90892641013616b82db03f2012484483c0802f15944a3827f003e1cb46428251125e0b2c984892d028229dc21d804d04720b4400b818904422cd478c8408802f159400b816b095e3e542ee404da72a09fc984872d19221dcc8448f9905aa0134757413182624d1a649c72d050e19d45a78ae50fc90ede08e8565043a0ecc1db9487128e14ec38b804910b207640018289060e1a82186c72d050e2b9401087e5077a09441e3814119220a241864c91877a0d5c11f84088f7319d43dc427184e22c042b284310a6a14ec89587e9046e08e4990841b178e05040fc873d0a6a1c5c38a8b730cf23f3c16e4b73925a1022580c21d023a2dcc1db48fd823a19d414382db01a223f229fc2870e5a0474580853b0e2e3afc990895902ea24b40ec853f05a9049e3968126919f) (q (ReplayFast.packedGroup 6 0x18f20c8c2c302eb358408540d189de42f205fc55d0a1a166c7a5404990ca0d4a00ac0150e7a0122041c1410431012600a80490aca251c073827f04aa17ec5e1800912ce1b2419b814d0cf211147478ea505b604f43cf817d03f2314469f85411625012600a80bf0bf6012400b8565128e09fc04180fd0012053433c804d048a0c3205fc015017e00242fd814d053d02fe2fd8565050e020c08987e500921fbc05f800901a207e43b140d180120a1c2fd827105a902fe4779089264227ea041c56523fa1e7c02480090bf6020c4a38017029a19e413f804d08364c841228239028229dc1f886b9017e0b747d880d10d920cdc64d8e15062e3902068c71715fe28ba05fc79f0e2e0d447e780071e31020e2fd87fa80930edc580401580921cfc04180bf01a2044c00a819102f6214438d817483230e040bd85130012311c12a827f0af60b5438981f904860f0417b861a82fb00243f4827f05b607e41e341459d52304459640d182261fa4082864a817f020c08987e50e7e19d45a7408380921cfc04185390a2a0414010817b0bf9020e05f80490e7e0514041844500120e042fd80d102f6007c28a93531e56251c2d588510e32153c44f817d0e421c6c43e88831d7620d42bc85c109ca441c37d417d8de61b9c25984e300f6253c0d2417b8bea0082068c73f017e020c0248145002a1c6c068885102eb06445668b2b13a22c4c58f817d1575034620f80490702005488b80d102ea091451a41758702321c5448311065d034616480d105a23162068c51305aa05d41e0861b1e7a0d5c86184ab065902fe04180490e7e0e0400a85fb01a205ec05f85ab10a2039c01086cf097a40540b581b1077607c46ba4191939e2ca45888ab9163a05f610785570a22063c0c8417ba1620c04875874903f601ec2218bb0817f144c05f853e8107012439f8145002a1c6c0be887310fa214c75d8199221a020c0bd92e106aa2b5a0ccc71b10e620fc1c0841f0c8209149b3865b114505f6024873f028a00541c08c91221a05f40bdc71b02f6020a0bec30107da1d2453b8455258605fa0bdc71b10fa3cbc1aa83b8828b0e0439682870cea2b9408282d6827b095413f8ba70bf9039e12a864a81a314e428a81050c960a8a05fc713114d0126068801500121c6c209873f017e16ac07380fd027a21cc41f8145113e00c420f82c50cb6093c01887e904fe002420f82c50cb601243898ba28093002420f82c50fd2196c13f824305b6296c18180491149051638d887d1d7621c43e5885102f607441d282a70e12507c51c413d81ce044c07e873f01a2104c37e813d18121af43f4800904fe08fc52d824502fa1f9c02482dd0cb60c3209ec0e70dfa044c05f80d10e7e0054004817b004209fc09e85fd2642106c11c93590282051209ec113004209fc37e8413114e1c8409e853502de0f049ac8f99096e1bcc37c8976827b09fc004841f033208e434e86a50dde1b9c16e81f905620f02073c73f01a2005420980bf10a216ac004871b01ce21f44418ebb106a15e409e889f0366073c29d84af0a9e43120e7c71b10e620fc004841f0c820b1436782450cb609fc16d82d71f6251620d9c8510e3621f475d8579110620d4439883f0a7214dc20f854f0c820b142e185ff03660aa4534413d8e36220c41a887d1d7621cc3df883f10a21b040bd87b32302107c29d93510a9e01942e184150645039e00a80bf01ce04f438a87170a2a1b3c075823f035e3c6a09ec0d10e7e039c00a8413017e21442d580090a7214dc2a7813d0bbe1c4c0e7849b027e40541e2818b07e203540d98cbf0742091c4cf8a1b041e481c89e41b38e3609340d9413d883e111442885ab001217ec38c8721040a04f413782390d3a1a9415883e6827b08fc6de8021027a05f402484fd1782114c6e042058012091411f8021027a05f4024838505be196c16241b39436285c50c8a1f073e18fa0bec983019e0c1415c869a81cf02fc39f80d1002a00240bd80e70e2e1b3c2fe827f04724c8420d88cd0d39039e004841310a216ac249851b029e17ec29c8537114e107c3898721036609fc141826f00420efc65f80e71f6205f463387751abd06ce2d5816b004206cc0cc82390d3a1a9437786e705ba01240be8175028a0814158c3f10e36470a0ccc24305c2002438d87b3058a3b0c32d82b082f71c6c43e87b31d7609340e8416b827e0d7480a40bf81a21cfc00a84130332134c05f871b001221cc41f811301fa144c623827f0af61c4c299816b225609140b7817b061a0f0432d837d0c3514ce20f85330c821d2c12280b3182d15ee1e186331e7a4af2269c5130dfa14fa0ccc5130e7e034400a841300121c6c2fd9117221a153c20f81990e2614fc05f82c510e621f44418bf1107e3aec3cc88350c82074412683a309a6267a2a1c24d0a86460205fc00926a61bac010875504fe296c05f9059087e195a2a1c8390fa60e5417589ac8a7f436c930804121e21d540fe87108333445c00488f512c614fc13f8283004217e49a981988a7f0f1c0ba82db0dea0b52209cc930e7d0ee65658ad1153626cc7518ace861b1c6c439883f22961a4453e40d180121cfc649830d0e3617ec4418835053e2fc421880d122550a7e162829f19290c3638d80830cbe0a7e38d8873107e0b148a5829f084a2822041c08316510b1638d8c9f2826) (ReplayFast.packedGroup 6 0x1c8c355862d10c61b8415682a08597328c385882a858b1c8c39289e8839f073c8a54115874e0ea408a8229a02651a2058c0b124064bf4a3440b1878a0f0c0588228805b11342804015801200545ae802c85730e043a490b121d60c0403b84010562260a15bd0b121d60ffc15888fb06fe1122158c19f0935094e0c78e9283ff07fc1538245066a0cbc03282e1038e42e482941ff8f8e1f343e9879920a6071c170899a83df15b46138ea083b7029424184f50cad0696430888f0c79040e424810a812b239420a9310805b040c39e8009002a07bc0d28757005a07ec06882310a1a2dfc21389cb012a076c42341ef801200543ab802d0e5a0a1c0ff81ef02f108fe392823e83df002400a80d10462369441c8ebb0e4a07bc899423f8b3a28e20f7c3f10785048e35487370cd207ba016c015020608fc0048231024600240164123801208c40fd8729024623042ce873d0e361d5c3558a388247002439e81fb0e361d5c0d28123050613ac491423f802a0024118810303fe00b60bc873d0e4a1c6c3ab86a9005a28e423a85950b3a430c46041ff802a2e2a091c51321b6165421e82b6820700540818123001207ec00482b901a1048e00a80090b5a08c42cd810303f61cfc0ff8c270ada08fc21e8355003e26e42fa8923088a1c547428123059616aa11fc23103f610f42b68c270b5a1ea411281c1088a083c6c841ff80120054081920703f615b432f81fe8463297c1e9898483ff1c6c43e94131d76107c0e885350a1608fa0fdc99307a629f20d2c75702aa19741e9899282070054004871b04a20fc40814179a69229fa081c87d1d76040c1e993848207263c7dd898481d725cc1e989fe81a3238c4bf40598e360d3a00ac059002a249ca2589010e3617ec068891b0a1a154c9878b93120d03468e791bf12620e2c4634059802a01644ab800911da512c48089270e52178438d839501a224c48e7891b188a0862068c72903fd016602c89270cea24f4143872d0156029c031805f23ba155c2d9871711b2094a02cc92712ca24f4055809d0e3617ec28384ef046224c48e7891b0866159c21380d0802b0ac439e801500b101d618090b111760ffc4a7843b0906006621984ae802b0ac439e8019034a2b8c12883ff07e21cb41438ae501d60ac400a80090e3605e416280e50d8e10ec5d78871101e01d49938a5e80eb17ec38d8871101e0c4403a810302120cb420f81fb095e11d4344432d8a521584285828c858b005412883f102f200241968a5f058a2912196c5fb002a0e6c396828715ca09441f8817915c61c6c160865b10e621c441f880f065a116c1d188d10ac10cb62f980471df616ea16ac725161d05e638d8afd15be1c948e186a50d5205e457d41a585621cf40d242c58aa62fb20d2c01904a20ffc1f8872d01d60a1c158801500120b54162831106a610ec213871b10e2203c3e5832d034a0e8c084854f181a040c38293e5277d0d4e2fd871b10e2203c3e5839b034a153c19680fd0212040c10e8a54865b14a49b8850d27ed0b160048a81058a27fa16acafd14a6284c56f87250cd2093417b93e305a907e610e807d244e4efc2c381d482ab2a0432e8a7c80330ac439e8018828f154c0fc40198032016602c85fb029a0024213871b28260b0453e4095854629f202cc5fb029a005457b8afd05462b7a00cc2b10e7a0ac40aa8015001201640a380950cd22a0458a83950aa61c9400c4147802a0ac40aa805900120cb45408a5f0aa6051a196c0150562055402c8311884e0b0638d8f0110e20e8c41e880f17c1076e41d880d0c1a0e8c2934059850e1cb42fd8afd1552509c02c839b15be1c943349427050e1cb45878afb0d8e0504984405995be1c94334805915f607bc899405995be1c940048a53072a19a448b83130d060b0435282ab0e6e13ac27884e7111e224c564883b0faa1d443638605135a1b840ed85e506ce01620aac2b10e7a0552186c553115505560048155150227fc51d83f50cd20b1453e86ab0e460bda162c0090cd21cb41438a5f0e4a1bdc17b41558bf600540048155029a0c3421382c4861b2bdc57e8a1315520fd43614155802a1cb4143830d062205545558a170cd20dbc1269269122a2d9c5894155802a0ac4188872d050e0c342db814f06a6055428684270cd2154c98789b5065a267a1a9c50d012a281c213855306de0934964930f14861a943548a9b155e192455d4155872a0054158850d0e4a16dc0a7871b0bf6109c334855317924c3c521832d1432288450484850b9214ac4c6815508750cb6392850d049a497441c884110863aec40987e30f82149c1fa836f0e72105c19185a320c10c463968287061a002438d81fb162a3f0c2a9851e861b2bf456f8a131552509c3928669049a49a457d8b6705ef47ac8ac42d596ce2bea164c95d09750ae632f842714210ac615c842705610ae600a82b100120ae2161c72d050e1ee215ccf810e3606944418a71097e297a158c01515d62b7c7c082a98e3606c2151c9cb053f212c424889310c618f2141c6ab239505d60ba8bac84e3484c60e846b1e41093e2a881b0847f17845c642198a1a29ac04f420590e60dac8e141fb884e2bf20fcc50d0e5212c20f8c59b24f63eea0e7c83910763aec430863c8367155c0d8c7250b364d8c85741a58e3628541d1851e833321cc43e87511d76))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0c3968f3707520a643da87ed02624c240b7814110ce08ec39683c316e608e478d939d212a10ec2ee41318bf60e6c9468f008233015405686db054601540568f4301aa0054160811f04ca08ec08c85fb257e091439e85fb251a19ec24a838902621a5c0ed869d178e412452e82a10bc22ae2098cf0114ba1784965411593ee4cbc4f340b1884e3032056c0b10e5a015400a85fb015a0e9c1d484c1022902b609880b101aa00540a480cb06fa3d0402a872d18160f141f883a9074e0914077800101fa00545b78635015a0b2c5bf8790815b1cf4188866b015a0b544c2414980aa05940a440cb92e2032c4ce41498162015400a85fb07520e9c80980ee826302c439680550be64f54145891900aa02c439685f327aa0a2c38c8c3b075104662fd873d251a0462058c5fb002a015405883a7048a035439e8311251a054c60d81488163035400a85fb0162077c02a8015074e091439e8311066e054c963837c823319ec24a8389041902c600a81310582035402a801502c20e9c12d80b10e261cf402a83a704b6005455682450bf60c4433d81530232302c1e083f107aa0cf2056c8010bb202b208cc25b155a04640289185064a30d20b0c0d500aa00542fd83a7048a1cf4188814902a7073c4fa41498e7a0e2433d9013154a4612065c9eb0196279a06ac05501aa1b6c0a9805501aa0e9c12d83a901fa0054077800111d215a4950816902920afc15d8beb06562dd41ac8225181622345d98097174a06ec4b5414980aa03541d483a704b6054c474856925420d641128c0b01e605240b08da082a701541d480fd002a054c0ff811f02d219845888b2902be2bda0ffc015045227ac60f82a913e1054e02a83a7075203f40a9811f03fd054e0a98055075203f41d381ff848a07fa0a9c01500aa03541d393c1058a09140a989f1133a27ac482835d13ed0b161628153848a054a165c3d512f9054e1ea82cf14b9035602a80d50cb61cfc00a85fb05961cb4151813902a60ea43f6829901fa106c5bb816900961bbc8c2415382a63cdc02a415381aa054c15142298cc20da20a9c01500aa17ec11493c10752045495080fd0e5a05a43308b111652264c0a98af6845300542fd813906ce19841c2872d04510e1638d8b111652264c2ac81b0869f0d3c4eb42cb802a0354098c5fb03bd0356151824500aa03547a1873f0e3624141c2813107521ed407e82391e364d840c58ac282631cb4484888f02620b2a1c2c05501aa0a8c79b8245075203f40ff437f9436285c0af8a1286fb0f544ca436987aa264a06ac055002a17ec06a93c1074e0ea408a824501fa1cb40ff416993e2279c0af89ea81ab015400a85fb074e091409c9013121220c40b480d486cf1e8438d89f1183e42bc4f5434f87aa25ca162c7a113e20b1460f89eb11962772188c9f907aa265a106c6c904190b2e3608b2a85830ea402a42a3874e0152077c72d01dd0a867108df507b6353489a9097016602d46e280070da2083619b8e4083ff1c6c52e88710e1617844078af717f2149206ad4690e5a264c59489cf041a2c4202ac0150186035400a82c100aa07fc4ec866d0bf61a0454082a114fa321452984270596154c52f41ff802a01542fd81ff0e7a4a320ffc0550e7a00542fd8add0d0207fc188940e83ff0f4402a82c1002a32144fa82a32871035639e8055802a015406a866d13b1035600a938128721c6c0d9405583fe015400a938105820d9c1a7871b14be03540b1836906d7093c5294369823a178c38d81b1129a20aa06ad0eb2162062c0d183f101a90d9e00a81ff00aa269c1a793810e36297c392859b06ba058c31081b110fa3e8c20f854f11c23cbc1f8912b07d23d64534435d860242c49b683f106ab225c7dd434f802a4e040ff834e86a70fd42cc8bf5031e16921a7ca3b07ea1c6c98c8a5e8567166c7d141ff802a4e040ff82b318c250e400a8ebb1e5e3eec1f883e921be062c7e88d4285670054a1c801527021c6c392859b07a23ddc4ee41ff802a01549c0871b144a07fc1598163120a1cc412283a30f362904995820f031601941f4833507e20d8c23f42b3802a289485883f1060250e47dd824ba6da225a0ffc0152702289402a871b0496058c0ff89048497005402a824b0e3620dc39883530d21092e9c08a250e3607fe12583a313ba083c1fa81ff06c629ea02ac0150e7e0d3c4ec89ff04920da438d82b300aa041c52e8ec30bc20b849b08a7c80ab09241b4871b14760fd402a8a7f12122974761888f10d90d3e00a9381069e0d549da8367020e00544848a5d111e177c38594390e36220c41284bb1f761a941f8869b0d3a437c1ae4367802a0d541b38a2702c50d9e00a8355276a1c6c484895b0e620d4e52e888f07421f6c1a9434f802a0d549da93811212223c48281630e36256c4fe888314ba0d3c07e841f104a177c382870b221a009c352869b0d3a0d7623a82e11ed62fa41b489ee86ab0f444eb42b393fe29c438d89a7120a220c52e8a7f104a177c38585e114fa4d1c9b086bb08ea0b847b5934b05650d4e1e889dd16f226b21a7c691281e0f44084899c865b284c084899e8583005445441538a1a1c942cd8152856729149308a6881230acc0488f32855b1d4c405415fa272104460c415788560b020a9c15302be055c8f9914882a714342e1914d1066054c9f942a18cd6) (q (ReplayFast.packedGroup 6 0x15ac5bf843d088a3a24024836f1c5901fe063873d002e0a84063807f13fe2a041b78a5f002e29f49e180bd0aca2f345228b0109d6269c75a806d10c2218c3dd880310920c7c250810b05c211d480f8a7e817b01fc52f8a7d15024f0c4ff89750ab61ca421e86ab05ee45641f883f510c6217c2d788191092082426380c50b2a230413992bd03522c94536407f802e0a84063801700fe15945e68b010e3e04ac07c80bd02ea2c5207cc873100a287c59b8ad506de13ac54e82ed083e2cea05ec71f0256021c38f887310962014398879b087a05d45118ad900da02f459d841f088a48342338c88817b01b421e9207271a2ce45c78c8d1912118c5b882d105a6318c63c83a3082a071a03fc2310eae03ac0fd87250d56198c8ac82f710c60fc41fa88490b5e03141398998802f00440638017002a29e40088af10e7a00445868a1d166600441e9894512920ebc0384017818e005c0088a79161a4d5410e83b3290e047439e85650e2a1c5c9cf81d903062ccc58087a9120612ac0a0827f277e30fc99085b509ba4d9459886590d5203e200bc0c70e7a005a026c73d018d005e00883af002e005453c8949128a28745868b3315e20f4c03840178022031c3ec8a79143a2c344e68b3306de4d542b2804d125e005c569806d09d621c490591210fde2064230844b098e2c6a026c0c7002229e49aa8565166628741b783d3161a2cbc0a68679087a0a5c1d78947088a09fc7178de3009a0b3403f8239181e32347059039017904ae4e789d31366033633186ab019904062b5810116fe04ac15142c196fa1cda07ccb2f029a19e436480f885470cdc3648ce8826310f4098423b848a0b84761423587e209420d6c677138600820a8c5ef000d034624281ac818f031c0b08b2d00222c9c07480d127022c1c3928a710e3e004459386770b5a05445758f810301054633b89c30e3e144c3f48021202a4d4c0c58ab5029713cc43e40e98e5a19c4074823a81a3031c5838161165a2ca421e93810b5621440088b2700de11142d680d10ace3e0474240d18cee270c4e48a1b02a2021c568806d1915031e0a580d102c208d4540801114f201bc4d3829714be155c392859b047629f43338193041e0f840b1913d106617bc1f88819018e3d2c29f870101fe17a211dc72d0ce24cfc7fb8b6a83271c940c94229938e12ca0c9d0a31f364e320a5c14b045201bc11a8a69134e16640c98a3111c22a8a0c9ca6900de269c52f85570e4a083c08c819314fa1a94338833915d108d61e880d0845300442c180d08297058406882970b3d03460b080110452034453c89d9150219dc03789a714be166c0a58a3106d5052e52f8557138627fc1628885148a107c27492b922060bb2068c71f02c2004406889f913e601bc0a5899d13ce04240b4414b82c227e4114801113e601bc4f5859b01fe278421689af13ea00d4018814b02c503fe2ab921a81a308a411d823502c20a8c33b88c901a103a61438b6a81a308d40b082a300de0b042b38f8101a21c7c07480ff0cee270c5cb802081d319dc22289c300de03fc18782c701d204fc3d685bc858f2c445559125162503a62b38f810b361e4c27280e910ba3cf47d882c7078103fe33b80ff1e750b06196837e847b3b1c34a823d279d0a8e38f8b15049e2bf211dc2290a2608d40b0823b0a9e155c6138f3905822c5211dc229046a0b1438f8161047619dc03789c3110a107c151859b142e2b2c4d289bc854701bc15182cf89d23e4211dc71f04762c52162c42d2706221211dc1450f2508d6008823b0e3e08d2114c161045227645408a69002229e403782c50a9e23842b182c112e90b160088a7900de269c107911910620b145188836858b004453c867713861b3c0088a7914be04649e68a7c81a3034411281c102562a7a154c50f0d310a8633988c884530584008822913f227cc4f7806f133a0a8410785990e3e0f848b9883113c2203415489e70212474a154c42d135e27ac08c89f48543155c4f542298e3e058411482a10552153c2ab8b1500de3e04160c6771386008436787e9027e293480a42a985521cfa15fc72322790aa638f82a903622c0a154c71f106e20c433b89c300de16647c892b909ca0a8c010813f0ec605442d58567088a03a20a8c7e902a10a8e55189b28543004411a823b8aae2c3208cd13f1036046211ac01103622c32114c71f02c200443ab88c10b324d5403781c10452153c2b192a1179a25f410784e90b8908a6008935500de070446085990e3e2a8a0ffc5131df907965ab912083bf10b49c181cf8fd21e5a0bac71f0cc606620b7c66302e9036e39685ed01b60a1ca188b1682c31b5439f40ad89de02b20a9c3191bdd05262f792608267439465d413185d6383205fc7230b3612fc05f889510321ce4419927a81ff17bc85a853f0a2e2c5a044c3f107bd01c62a9850d136a1c941b78af31946220c43987310432027c214842110361efc3f180ff07463aac19182350e8a1d043bd875d00e24a1c8278089082e2acc89081330e66112c2a64119912a206441981f081ab0e541fa81e4815b198c14140558e3e0e2a00ac71d0e3e292a008c055015a004c1d382450022419c06a401180aa02b400e8015074e091400980a9052210d4008806901ab24144af40ad80aa02b436d8119015a035402a801505461cf42fd8139048a) (ReplayFast.packedGroup 6 0x5c17885f109fe0e04131802125c619dc16b937715621b346e283e508020b7c015802700de2a0a013c4ff083e0bc438b838104c60cd433b800d085a12b461986fb0d4a009a038c011161a1f6400881b3164d014e03880170e7e014c006826301322a0403a80c7166e2ce42f38b1515fa0cdc364850d087a1ca438f80cd0c3e111432d80bc819b10f420f844501d6051a063c759083e2c541868afc80eb003459b80751672179c5708dc305c20bf419b80d5157902f60758868813302f404c801700a6003413180cd066e481c072861d0c3e177c32d810101ce031a080ca3101ce2bdc10c8a7c81cf10f414f862a81cb107c07280c70aa6039a075c39f1b7d039e0ba8a5281cb03944558af681cb198c518819881b7087404640bd802e014c00680bd019b297c0ba8b10817b005c0298263216a196c04c8a31001a02f40cc80c78aa62bda05ec01700a6098c85a865b0eb2107c04c8a31001a21c443e8873101e3aec3a8925b0c7a2bda04cc071002e1cfc029800d240e02f404c871f14bd02f600b8053001a1cfc038844500ea481c19b86c901321c7c5b0843d14f9026600b8075001a0cdc1318ae1003e283c102407581ce2b82013c5ab240e159c7c08851004e3a14447910f1829014e029807500222c34578850d0eda2bcc569405380a601c403a80111666159458687d915a60264275814d05062cba04cc0110fb208d49ab81c31635014e008807516662c34593801101320534029407f8aae046203ac07f00e2005c39f821d22a2043c03e845700222c345e1876d01ca053c14b80750e5a0a1c3f282110cb219544d086a50cb60044392821d22a22ccc3ec8b31046a30a411f84e5163607e4097925e80ff0044586807f0eda29e44e68af10212027a03ac01116662cbc3558b0d087a053433c8017017a01d436484451d1d02f600883af14f22bc455b80af8a1a02ba03fc071002e1cfc4b3801700e21cfc2b2894704aa09fc00887d90cf22a2416d813d0f3e05f40b687130782090c17e861b00fd02be21e86ab0cc61c945a983f5111e22443ea881910921334829854b2056031204cc4ef0aae08d41f9407f961a273455b838b163501c600b8071001a01fc04c81fb0eae248c11892070d5613ac33186df1e3e218c2ca859d109223049c6915f02f2039c4bd4099802e01c403f800d03f61d5c491823109d6198c04c87571246198c275819102f102663ab801704c600340fd94610b5e0fd41ee407f8e7e01c400b800d04c607ec3ab807f088a1aac08b8b7f0ad602643648e89087a08c204cc2170bb6315a03fc071002e01fc0068101001a07ec3ab86ab04c617bc3ac86a702b6070411885af0932230203fc757002e00340fd8263085a4a0c87787590e2601fc1f888bd112208c4081817880ff3c4c1e2407180221322029c87715a62c3459784ed0b364d12024c083160101162b28bcc802f012400b80c700fe50440228b010bd228c4a07888310262922022c01700fe014c024806f00e21cb42f6809917de477498280448133005c063807f00a60124037821d00e2026427a84fb092a167c0418a31281e17b4a08855309ca02f46c080cd02c61c941c4865b1852180c1f8859521be457c06d8c8f1da602ba06dc6150ee622da066c5ed055e052205eca432672448204cc0c700fe005ca0880530092020ca07855300de01c42f6872d1462167c3928495013236048b487890516477420d83c30cb6050449680bd08124f1c2f681490c7236dc31d8c72817b16543b381630d521b842848734813314342ce8a4310423b32041c11d085a4e7a038c59f28221c9424a867f088a27b4518940f0aa601c42728553224206049e140718cfe12541c48071083e290c6c08083090a3f6a041c6c9066e083471884511c7101fe00b88a88093012402980e90092005c029937928420e2424a859f00fe17a403684eb01064b6459f82f3153a4834122865b16f5020e0438c7a80ff005c0638053115250842cf84950712504402485ed010a2eec30b8245191e196c04c84e509ea13ec37288610f763794191831d281e0194170856511b612d4041807e81330ddc04c4085883e10b4186940e80e3323c04c4049802e031c02988a926f25084903873d071212542cf804909ca02f404385e900da2cfc890920d05e6196c72b4049a842167c04284950712504490393790cfe01c44f68445017a503c2868553136a328c53e93c3088e012205ec59f092a0e24a08867f13da28c4a07855303024f0c0f240718bd2167c33f807109d638da042c389092a167c33f808509ca30840f24085a842167c24a838904424de433f80bd010a17a4038806d0cde31fa05ed37913da3e642228a31281e12dc20f804f11062174409854f1e3a0d0c52f407f966a1242038c9d913ea27e44f0871f0199014e00b804d8022164a00bc04d002e036c029807f14a62a0453e93c31bca0692029c0bd00fe031c00b8a3100e204ac10e8b1515fa154c2868b37087a1c9402980eb15e62b62075c44501d61b2419b8d95082a10447188e5118b60d449e38fce80a72c5457e850d1856014a095cb1515fa154c28689b513a501c60a78a31075e05d450f8b1115ee25544a8807081f31044173404986de1aac17b84111b2a01246b740eb8bde12140208caf170e1dac9778309230e17f205ec07f046203ac3ab81fb0d56))) (q (ReplayFast.packedGroup 6 0x600080150012512c21a80111296518c8fa8e7900c2235c48088dd00a20fd42c04015802a1cf400080c30022252c1508017002a009c00080c3052e053c1d7944b12ca23b44ab89271202246c2a980ae804f00048e791bf004e000200ac001002a030c00080610022252c9bb80e9005501462b7895e8057000401580111296518c33b80ab01521b4c62294630026018c02e806100be159c037846d1ab2325c0f588c303763682015c001239e00aa025c71f1bf500ae0008011129601bc013d44b004d005600080c30056012c396828700a20004008891f1266243c00a824e8097000402994630095014e000802b0026004448f89331286243c00a8551012900ae000801100561cb4143894b00a317b433991dc80570004015946305c60142025c04b12ad014600091cf0a8a012e4af892712ca05bc49e402b8002473c008891f126624ac03f893e804f24044768927118e015449840178002005c0938009000202ac05480a7013a006c910843514d9005e5ae800180561cb400b85ed0002009c99f89af04be1e249e6875f0751005e01380010022002400b805301fa047c03a40278002012c0298027009b2ee4132404b80561cb401385ed00a603bc145804b0f124f343af861680970004015805301de009c14588e90f5603ca013c02700021b6c00880010012014c4f9838900561a0414c804b2611009e0138000805700040158f43004e01bc000802b1e864f045bf8001001200ac7a1802721da4f0424a83890ad6014433f8beb1c7a111422c8e2c8097012c8c2402b805600040428053001243b40268089012e044436b4097810e2dfc2b5834f088a025c04c82ca81130004015808500a6097c474404d800200ac029808504be026c876826501fa0024605856b00a2022439e804c8137002408f8953131621fc2b6409987aa26144c9896b087a01b4644409793ea27ac1748c2d113102260b482251e82025c4c7815f1309013633f8b7f071212541888e3d0cde032a015c02b00a603f402680758e7a01d2042c3a7000101d60088b0d15e2057c593405387520002026c001004e00041d4811f0f3a00249468011165e0664599402b80023cdc013c0090022005e4f983d51321000600080bd004e005c02980110b26504401580c5281e154c28680850bda1cb410e807d01b6075402681a32521013610e808901b6035402680208057009c00080bd0022164c00b805300de167ca2d867f0176198c03a940f083e00aa029c027282202fc062940f0aa6014c00880bd004e164c2f680170c2e107c10f87250e5a01c43c4813f1b020f142ce929b07e20ab2029c027282202fc062940f0a1a154c029808595e617a2029c017018e000405e8027017e031400885930136014c04c80cd0252323c0c44053802200040138593017e17b400b94110e5a014c0088027010a164a04dc2210bb617640278099019a01345f2809a819b17b4396861501f60bf41de40c7817a009ca0880bf018a503c28685530022164c00b8af30bd20334072809902520624807804f01ba031c25b40e5804e000405f9411018a503c2a9850d15e617a406680110b2617b400b872d01ce014e0268c8f01ca16742ea85cb095e3bec02940e7802202f40138593018a0352072c7891b0103562f68615119e45a49ac860b0f0e3bcc02784030041033605e80010442009c05f80110b2617b4396804f0bb203ac2ed80c706ee026a063c5ed0e5a18543b980fa818b004400080bd004e164c2f6872d002e2b8412e828b077a1dfc1e18c65219902fe05f873d000102fe01380bd017e503ca2d94110022164c00b859f0cfe01d420f86630057154c01540bf8022000405e80270b26005c39e80bb8cfe087c570408d8d8a24e2015c6ab0a1a10f4394925b1e5a11bc408880b0b4613c43fa884b1d76205c23880c5117a29d42a5400180562f6c0004075843e01d430b920302e1022604680708003009c015873f28224e040738001281e022439689af0ce217b420f859b0e4a0b245cf8f2c8113009ca0880e70002516ca0780bf27010006015873f002e000499f85ed04ba2582000c0270056516c0739381002e000400f825d28a2283c0814001804e00ac9c094110b36516c394843d01ce005c0008bd70bd213a495c89ab106620bc1f888191d761534851812d02c629bc1e040018056009c07388a92702481c00089ed0fd217a427480bb004204fc06380d50111031e06680c68177516c45480bb020604fc50740018056009c903801728b6039c9c0865b020217a427481030c2a00040728021011322a409f9353078202246c040018056009c9c080e728b6196c08081030c2a1b3c45480cd0042044c09f888502fe00040b541038bd250442cd92b9032620cc0b187f30db204da080c8a9085a073a07dc021027e500450640eb827e0612073d3810aae5042072d1b305224274051937c81ab46cc90183e6819b20540b9829114b1014e029890c818f05fc4b7800126b20f0205ec027115102662f6872d027e2b940c2800117b22fba03ac6170e2624a2038c21f0041014e601845308be3992026c5f104ba1872015c04d004f014c39e801700a60e04038826305e213fc33b937725c60cd438b85f105ae2ac401086cd1b8a10041f280fb004e03f4032841f04622c1c4508113137a2b7c619820f158247fa013c07100a6) (q (ReplayFast.packedGroup 6 0x2342904057885a2a2c38e805715223cd4309408595322a4c02b8a91036e021403f8c77012e107c1348a950be614fa04bd0f121b607f42ca848511f2279401a8f2124262a4c27280d7017217249ae8a9480ff144c5458a8d0b36154425d82c9112a107c41a90c51e41015e24288f900fe17cc9a380411532015c11c892500fe12149a38a9900ae09142f9804105c2426435285c911f216a404b88450046223c032807b0f760c84500407f836e1cf404787170bde436c03f8a92811f1a9c34b407f8e7a2a6438d80852772165451c405780ae0314549871b026a501c3988a850fb601fc51684cd20a6062c0c782e104f62a3a03fc057018a2a4c38d87310fb621cc3a88135150a00244ed807f0cd62a3c047818f21b9015e500836f0be6015c549871b01363b0c170869d0d4a19a46a04057836e03140ed8a010daa0dbc065800900ae0e2454780cd074e2a3c00489db0cde17cc1228a8d0b3a03545aa8bd10b690356099945d1d85033636a8009071228041b79407080a2d449ab8a8c819728b469189690ce62a2c83d8109083e28542a98a8c818b0034061d0ed1a4502663388874812b1c345b6827c812726a403e80950126516439e8475090a2a445478599151a3ab4412889504f23eec5b48a848127276c03e8a930e92480413b912d09fa1bcc2029407009e024a04ac9a900fa00241c08a2d0e92480454282e1280e414c39e87db15222a3444b8278812719b45fd40898e3e1aa4344883710fa223c3e9873b0aea133202ad407150a029c516809300aa16540444055810a029c516839528121cec170888f112e1f543f184cd031609ec02a8a0100fa48040ea83631cdd024e54280a7145a1c7ca0380930b2a3102049ca87014e024c54580c71519024e516871f257a062c0a5408d890a43cc6db8b990e2e173c61f405786de0c4c36a800900ae0e2454b80550d522a1404983f10119024e00489db06de23e41f481ab178a196c65d88610f762ef2046c6a90daa4ee48e18b5116b222b4933405780121b541898389014e26a44ed836d00ae1014a03808d150e021c0368c74811b2a1418986d5090a02b404640578bde002436a83130712029c4d489db11f2009c02b8b2501262a1c0208307116d024e1b68313092601b40438b3f18d20a6c4b640578bde1b5405388f90b5244bc2c381ab212a43845c386311789015654b82eb0d52030c0658a871526026402b805515161c742f5910080ab025454b80570d520bac0658a93012602640618a8707b20c4c02a80c5287a00c423a8efb22022d3437f84471e65025654b86a905d6032c54980950125015e35482eb01962a4c04980c3150e107c21680571515032e04d866904c1030e35480c312422a4a04aca9700ae2a2c17586a90daa0f641898e751526030c04c80c5150e50f42168b4b1c0a380c09986c90ce6276a02bc5b705d61aa4479871d220221cc41b8731238a28ac04a8853111e1f6c386855306ca0dc41c8805707c502660618a8705d61aa432d86630cde2a544ed85ed1706002430b8a8b1462107c1b780948127030c54386a9152213bc04c809325e21b7c54a89db0cb617b44b4861715163cd420f8a2a8133217c75d8aa7151902360468a870bde43bc5458137083e1c7444188131e3a2a32046c0c3011a026454b80c50cb617bc5458423015e201445840c587b20c4c0628a2d0e3e033454380cb13522efc43540cd8daa0f641898375085a4a0c8778645152a04dc2978713088a2a343558a970d9220b409840cb818613ac90685d7152d031636a800915da276c24a8389150e1014a03866f16a22a7204cc08d01862a5c2f786d507b20c4c24990b520f602b420f847521f601544d4808700da4cdc5a3871f013102b680f876b230d02360468a9109da1b542498501015a1c7c5b18099945a19bc04c40ad81862a5c046907b083e42d454883d90626216c05684750f1a2a52046ca9109da030c54b86d50926196c0468501018a00247c58a2d152a1c7c14140c58cb60f644ed822d044603145a4408d87b213ac0468673152a501c1ee408d8c2a184412286d50626124c4ed867f06da02ec43087510f7602bc79f947506462a2c1708a9700da1a8434e808d135218dc5c481ff091103164ed836d0daa0c4c202940707120a6c6e740c38d520bac06290e310ae1f0406582450185032e1758eaa818b0bac23a8477151e4ee40628a8b0e3a47143988a390e1a1f6c2ca86b307c5031e286855315e5031628990c30b22025c0c5888f0faa213c1e783e281871aa48718855109e201c4308bd509d6198c33786e3152a276c18d8937083e127a05fc73d153102f635286b102922a5a05dc66f216502be38e8872814f00248a0409b849a092451680998012276a04bc59527721cd204ad1c5106e1c2c4308ca30dc6119c3704089950a021404a888f011102561ca915f11f21f5442784cd135a062c170858d0b1e09ec38a8475152e4f7c3468a931402191c12e844e81134ee48b5407f810a00244ed866b06e601fc54586e11bca2182042c6a50d521aac54b8649152901fe00489db10f20f544bc4075823a08740ec405580aa2efc4bc4055829e4f044354053823a4e7a028c485006a14846728270805702cc01540258a7a0092015c0a1071d009e004912d26fe0d6c1f34017a6fe0d441f3401581be0e3a008c0a320e5) (ReplayFast.packedGroup 6 0x163c6248b2502f604a405c412d973212cca2c80eb138d033659285bf113e120406681a90ee204a63e4802107ca096c19740cd964a0fb404ac2fd004102463548090806b00040938979145a00d4549800111f2013602683a8806b000451689db024e25e40948a01006a2ffc542403580021c6c47c8035153219ac1b98f371516379443988610c861b8454b86a50e9e1ed201ac0010e3600d45438837111e04b4000871b10fa1f4c439883f07b2501c21580cd056a303496a8095152d00d61ec8001280e3d0c4d48f37151600d439e8a90806b1c6c000820f06a62a3c01a8a9710e629ec41f82bb053904a600089db0cda00044bc8129025b3cdc54541298002026c5824127829e015a08dc035151d033638d8f01110620ac122881323d1015e066805682330974a358020822f4d447cc8d5b0061043e000834081db1c6c76640c3928216aa050d0eb1f3102462f1807d225213940484089a89601f49d08089175e096c07a8646811313dc27e894f173501c6290810680bf194432a84df19c100b61fa80888057043c0169151110203c402f80bd00de00b48a8888101e201c402f9127022e1e2c050908500420bf401540a1a24e0d34016888100be4544078878b022e0284037807100fa068c0ce80ed0b12421491380231962002462b856700024132050c06f005a454444080f100be1c54389810f0236449c3c5834d0142067408c8481103e19fc8b480c28233489c36e858a814301bc087802d1102017c8a880f10236008417e91270f16421408b807100573d540da80a1016a00ac8d28009244e046462b85d5030d046e0169151110203c402f80bc821f00b48a8888101e2017c05e864680e3518c05e8c53004100b65ed802d28c601f42ed946724120bec3b0402d80fa04a410a821b023600b425991f100e2075c087825d04c602f40cf81a1024e294405b920100de0052087c07d03ae12cc323912700e61df419f8481068a26240cf8bae80e301bc094821b00fa046c01684b324be47c408780bd0c8e0854893877d090211d4216821d1f0200041a09403221203142778912805b01c4000802c80e304a410e806f115e01f4038810f0c4900b6094821d00de22bc272821b040e01f40968117005a107ca018a3727d2171c418880d1e3a0312096c07d0c2a02f49d2864e8257098c05c412980de015c0048267067d049e5fe84908233141c91340478f7a011a088d46f26f9040e09087fc82034b6c37786b681f7067c9d083b111fd03d617e8307051103ce23b868881b7000472d80db001227d2077c001115903ae17c833081cf06ac01040e58a2211e206fc599137e227451c40db8002095a06bcbe321620d7c44540d580021e0a068c7250d523d1a066c0090109032e0008a36804b009413640c5800202fe4858a5e8163055453c40ad8ae216aa053c2030ef1029638e824e808f17bc2df8301216e011c1f3943321d622ec5c88eb91825024e2f787bd060204dc0ad804128c101fe000840480ab024c39e807f091e122485a80b7014a02d426d8fdd0df628a48c483251dce01541c383e9138a270400481e11bd2101a03fc09300fe1bec91784db09161aec00080a70a262072053c09300fe1bec91790fa80ff1cf405392ab0b1202b403f85ed22d23d6c05886bb0ec902c624584db11a501fe03f80ad014e1cf495580630162457c58b80bd28863cec24540bd84ba0082058c0ad01620e0405e40b180fe02b40538063017e031489a90970e7a3cec24589c10162510a062c1a7162e3f5a05fc07f015a029c39e92ab00c62c9436b8f3b113d01fe05385890e7a4aac03180bf164a1f0c03f8718817f02b48c486ef1272122c05f825904ba510a05fc0ad2312029c3778939091602d405285890e7a4aac0318785004245fc404935f01ea02c4a2180bd84ce02e60008d2281633b9c004817f00ad02b605385890e7a018c30c933f216a177c2f8848b014a02b403787850f861f14040854f01ea48145db8dc5017202c416340b98e061c7c53f8a2d147629f429683f7187102c641b8831111e07440f89374815b10bc30f40a7815a186405380ad8bde3f7a053c6ef07d2462449c8a6721f5024e39e8b2320f642d42678489012617bc1b08f730a06144c95e80dd014e08dc3d6878501e203d496640a780022c8c83d84cf0bde12241b085130e32110494b872e8127024c39e90588127133c24485a90d1d0216000941480ff00043974057800221aa02ac06f00a308e41378009257d00d647c8485006a2a649a38a9500ae280402885cd1526178404d8093181a2a2c20f8513037d014602b8051152200d454c8055090a4d1c54a80851516024c5498149203e08f405e801f00fe0342049c057140200d454c8485268e2a542f0809b0161021602a8057140200d454c8485268e2a54117841f085a2a4c2f0809b1819015e01a8a9900aa26a40288a91090a4d1c54a88f90b7e501c546820f0b360afc8a1854f180a2a2a02ac0510a422a140db8485006a2a649a38a9500de1c8c54985e1280e024c50080a7013628b41ca80551516144c86181c510f501560288a910a422a141ca8485006a2a649a38a9500de2a4c2f08723013624246268c0d1062142c20f851d0de1014605f80358daa00d40428054806b1b5424285ef00ae00d430e8ce500a20234056405780ae01564d48055012f)))) (q (q (ReplayFast.packedGroup 6 0x46a0ccc1a32226437c2aa83ef05f206642d3876125a2253a0acc71f10f9035606a800902b1048603e87ff024215b41e441d380fa1d2415b837917c505d60ba80c4836b04644d38a3b1d46297a0d3d44b21620c0409f872b09b1049612c8263268e1aec55f87ad1df608840da40538aca0ecc03a821d00a646fc5e1871708863fcc0e986a1024a1774183858482bb16a40d3815c84432c940d588870f89079618083e726fe22b41af8ba883a3079456d41cd8ff207420e1c07d01d6512ca2c8229240206140cd84012491040608e885881af000454783cb079a29a400489ee8113040404480d681cf1a9435581c2806307e4073842d006101062fb801f060e07dc02088b882ef002400089db07da062c1f383f1002e4dfc531833106be0734040873d1116444c4f889ef08ca15fc0bb41cd8002005c00489db07ce0fc439e8027240227c44f7899d049605da005c3ed11760eac19783330706073400580270101087e215857c84373d0c02b42198cc6036a10bc5b115f5085655e86a9157506b60d68d50822306243de811080ef01dc858894f21d60ac43ad410186020402108c50f0b321a4c94d420d86f6313a104c11d1111081698588be83c743b40fc4093808e024a08dc11b152d003e1d7873d0ce2078c38e800f0012046400681e1170601bc0ce8a45010e2d042748a63115a140c5a1400f83c602e438e8671001e2e0c0ffc04313cd003e38e800f0ce24edc99f806f010e1cf41d781ff239e299c36b81ab080a2d041e682e883ff21442d583cd05d22d120f1c1e30e7a1c9c7d183cd13e2166c0b141e38e4e1cf40048119263a3e8a042c0b9009b002446b804d010900ee0f1803a83fb2b9c0fc41fb80de089a0fcc00117bd07ce0139131113d07ae1c1941883d319dc87680b883cb224c3a893d683c7188c31441e18012032a09cc1391ee9074609c8768839f04e43b7415597a61cf433b81550ad9071e54885571519071635486ab14fe070e9f780da82cb05948294043852e010a0e0c317063636b20dfc427019506e64e986a913a106d64d78ed51589040601592010c8e0e0408041b38e3a1cc20d6d22923a106a63328576834b4b7c05791010ea2125a0ceca45134e01b44ff41118602011c0884199a2260bf43c3936e827304e41e588eb0012010c46a419580024e3a0b2c7db06a904e600088f68037002400d81650271022639e808883270c0485890eb173a1a7a0c1c5150a26060c01041918012043a05bc0b7048106260308063015202ac0dc40bda8c602f41d68020830f26cc1078ad082b3056453c41859fc20cd20c1c5f7030505fe030817e83070bfc0bf418194c64df20bfc69d0ba21a820bec99d041e27c20bdd47b020d05e611c88b91e35045e5eb8083022d05d60048162822f10b4895811682e717ec029821d00ea0ecc08e8bc3095a074c1448585277d05462cd872507ea083c2ab913c822317bc34e815110ca0442081c2ef020505c60cf849b07ce2e7434e416f8b32293a0b6c3fd238105ae7ea84a482d300044d44093a8c6024a021c3d10085039e0738a46808b0b8c022416780d2260a0b1c0010f1d057e000878082b700049ba415980024c520aac2e313d9053e00088b2800b1b14002414d8be6059a0a5c54f261d05263ea8b6c828f1d44402883f1cfa10942914141a2a6475209fc94f21610466000940281d70dec07540938232024a09ec10f073a002402189f881770dcc05d413382b226f2097c21d00ad04b6153812980022a1201cc0391501026e04d8a00822b178c60640e7804e2ed2067c6a914fd03368968f5d065d01c60d58a6680b700049fe4043879a00d2013c02700b61cf40388485019e2e642984027804e010c02d873d0199009e073804300b61cf40388195000200c424281290042009c36b8bf6804f009c3798115096d009e01381159f32028c1524027804e002425b84fd0df2013c1d38009048a461408a89f281cf010c88680c90e7a06540218513037e016c066c071025a00c2064c11f00ad010e02d873d032a107c0668513085a010c09480e7025e03243ee83a7004e091495f898107ce02dc1af8cab0cb604cc310878282673c0459840c9825e039c39e8195019a016c289842d008619f406490c309022e140f186fb00020e9c95f801681931cf402d80c8825f02e4073c05b0e7a06540668513085a010c03880090dd604b45e88530819b016c39e807101ce121406780cd1fe6268a073c73d032a039c02d8129035a10ca066c73d032a12140668b9909660c144e340e781ce10ca094c01f172d039e094805b0e7a06542e680e703e62e5c3c540e78e7a065402d85cd1e3206ac073412d8e7a016c064889e8253016c39e80710de604a432b80a3000202e49bf83a70c2a0142094c65b0e7a107c02d84850192227c1d382450c2a04a2064c0710eaa3e640648485090210fc99e40c997320322067c73d032a1214066828f17320c1c0f480ce82533c0406a40e7978a02e2066caf904f604ec073409b81362a4a02dc05b0e7a065409680cd025e01f40949095018504c61c080b8825f016c05b8b990002102c3e441298b224eec3c3405b89020334031805b0ee2080c3f5405b80b603342c38063012a3c6c0104095812a0cba02dc0cd0902007c3e2873d00b5033662480cd25de163c3e4923102520dec000937e8253) (q (ReplayFast.packedGroup 6 0x23b40afd45102a32b8402b404783f21cfa011c02b134e17bc011873d03d204640478a05263a28c455140238056269c47680471476008c08c815114bd008e01588ed008e28ec2f789a70046035c1fa87a514bd023e9e581188047121404785c9004503a60b98a3b0456054a06cc73d073a1c7c0749441283e481c51c402782e607e406a87d90bc6057c4d3883710e620c4429816905c2009c06b91d1148a1cf40458119041e238488c402782be07e406a81730fb221cc41f80270e7a036404a8a531e62511c122865b26d202e20b4c00b07cd057e00583e70016437c06b873d012a294c0bd811905c2383c0af8a2d07ee3f140c5924882bf002c0af90df01ae1cf404a8a53023205cc0fc80d50bc60fa40e1818b035a29120afc00b0e7a227c95583e882a70004516413f87e20fd48588a3a826b2c0402b4131958e19a406a411d8e3e06745a1410591364e5a081c001150d036606c806b80d6291206cc39d00b5005e00b80d918de0c5463c40d98382054a066c00902bd01ae004806a8183269c03dc3cb02d1008e03d80230041028600590b08113010c4ee40818aa21e4a031c0c713fd013e1ca83931509006e02189d8802f36b463183171b65002e03180c10102013c39e8017004e022c00587ff11760fb400d81ae802f000403180c10e7a02540608063010203540b9804f0e7a512c1d38017020606641f68245083e035c428818b230215f441c8ad1193a2b2a040c1e903f9018e000804f0182018c4568a630112020488a848903250226027810480c7033406c819300c6078c06a808901420416075937e8143010403184ab004204fc07880a0819b0e0c8b240c1809e03340608131065d030606680c1009e1cf41f8811d020a07a479d4105a6c2036c06a82bd048a28c408285e128523032082d36101b61c8c2f0824502b2303452e87311f463aec2a485950c5e035c88a8b2526da0414374411d81820334122817303f2035402d8f3101950336060873d009e0fc4a25800b07da0914133818b01aa03340cc80d7000207940b993ed01ae2144565821f15bd033602780c10002005e00b81808183013c060804302ed030602780c101aa4ddc05c40c1804e035c027873d018205cc9b080db0cbe17840df80cb019a091430488411026485408c40cd83d6036409a40c18e7a1a0c08e404f8602013c49d83a70262013e180817307ca0b8439e804f018207e406a85e3019a035c02d84251cea244441586a508ea196c37d8b991d2d0336170830102e6013c06081f901aa0b9402d40c1809e1cf418083e506ae0024000840b115a080c34780cd01ae03040ba40cd8916163a060c1730ae216642468e9100d7010c4f0404f8e7a0c041f2835700d60fc4440802701ae04740048001019a102c3658a63040605d42cc804f018205f44ed8cfb076a3592060c1e301aa0b841808173004e035c2cc866d27721ce4447883b109e315490c90a5048a107c23a9445018105d602189f0823b009c06b81f901161f64438880f0232035490a80ca81df0f2c4ed406b83ea065403540e183d21ebc0fc40d38e7a03840fd406b80fe1cf40fa806b044e034c19883e50002183a035c06b01de0d5c1ff80eb24020cbc0cb81cb1e361ad2077c05700d603bc3d84095823207e43ec8073011602fc0ba8557012902fe2ca86eb10a10256441883523da4ae40c3408b83f21f640b980d500e6009c4398853107e1cc415e88510b56227c04580bf095e139437c811d003e05e404a411d8d9e14d42a78f91023102fe20f84b923021884122865b0cda02fc1c092a5133a4db44f840bf8bc61bec9fc832e811712d4a2c808a80e707e415e80bf00fa01cc01385ab113e3394a2c81850e1d01ce05f807d03f20af43ec80012772501c02b80b9023204740398255117e075c01081a101ad060e1e58a84817f07e406a87d9000202fc062818307962a145488c6b04f102fe02d800103f21f640d380bf02e6035c42885111d9d069e0d18a668307046451d87250b363dda0b9c00102e62a5a0bfc00d01b505ce02183cb13ee002453f40cf819e043a07bc0f705b905ae1f290d482bb144c06b40b385720ada051c5f300d2028c05983051669055e289871702fe060a0a1d10d01ad04fe0a187968277111477d934681b3512c06c8301027e069c1a3812389061af427b84e280e701f4039862480f70bfc09d4023890a1e1c0ae802300f60a3203ac58b01ad014e95e80d6806704742fd821d290e159403a805302e600ca080c19113f10236046839d00ae04045e180ca82030e74046873d021e03541898127008606dc28d81010a9e031421386690246016c98684eb0fae20443f8880502d611ca091c5d51169040604681010e7a053c02b91bf043a048c44081d300fa066c0d1815709ea10ec40f939282af3a049df4123873a1cf408780d500b619a40ab40c780024be2046c101073a015c06a81230a9e15940e480cb018a109c0638a4300b6023406b4123873a025e00080970245088639e810e824708747b74097823a032c09180d7018a154c06381c9012e016a091c11d019603f438d8871101e109c4c34101873a000402b80d50e7a043c11081010196501c06293b902450406a43810082471434000839d01aa154c2138af3024508860009407073a153c2b280cb018a4ee406384270247016c0918a430796) (ReplayFast.packedGroup 6 0x4421d922681ef05cc2f1871b0e0e143c57e82172766214c44987350ae643fa079c01115b62a1a071c02b025e038a075c68b23a20042071c1d501a600ac1f68329074e023400c40dd82e6035406d83370e464642015c02b0282038439f402b805643ac01580dd01c3002c1f440dd81a603540b985e301ba0584015871b15b211dc57783ec80571cfc0c5802b01c2040c1fb93ed1595038600580e1216205ca070c0d301aa002c2f180e11046214c8aa91d081c311dc8688ecb160d0376015873e81a743b407980e121da00643de817301b60cdc2f3871f238a0b84867871f235102fe6118056811705040c0402b80fa002c075944b216205ec01580fb07d22ebc0cd89c68057002c858808b03e600ac2198ce48117002c85887ff0115027e87081728133154c04f4075848a3e2c04d405580262d0a026c197147100ee4d48253150900d652f806914a5004e08784eb148900463548ad8801f00ec0098011001e015c570801f04be283a007c011006a02e401d80130cb6003c07180dd02a2096416c400f801e004421680b9006a00ec009865b0a0a134426a865305020542008c0d50cd2003c008403b801e309406a866900230644946400f8e7a00d40078ed3123a00ec026843100221a3c000840d20b2196c02a80752772501c9d68af4809b00ec64880d5001e00d4000933f024a004412c800d06164dfa01dc0010076003c0048035083e10b425384f709f203543ec934702e6178c76993b9123a030c03a8c0d110621f4412804d011602fc9d4809a809b4ee40da804f0e9a14441008b068077004c007803500760a14140806f086200843d484f9095a271c973856c80773b4c01a865b0dda194a007c00f006a196c06a80b9083e000443a817322460452007c035008626ec4ed809907ee0f2c0074035806a04440268118806b00d4074842d00b600d4074842d02223094037868f01a612e40fc8085083e00ea042c71f134e06741078b3c807713947c289bd241a285a01ac03b073a002401a404d81b603a4333804c80770fdc1d780db02223b7c32d80e90cce10b4008868f010a102c4e182950076135417a850301ba03da0c6c15d0a6d044606d80e900ae1cf4333866313f2004c32d8bca81d3036c32f80d4819f21f479780df137e1c8c23a934701b5023e0ae8074808f00644ff8047033a023c087836f10fa4b7c75d82e1000228b40878adb0d4a0712023c047044200644ff836f0daa064c0c589a711ce1cc443e87e31d7603a40c681a1019e1ab435780e705c24b7c0dd80670f2a073c1fb81270fa204420d0cadb02a503a643e8ebb10e6214c36a89ff034206040cb8a7f08ea03a43f08a652201064e047819310fa3aec0d18152832f043c35280cf0d56065a0d1c10f15b649e435280cf032f036c0bc909883271cc43ed8197032628ea0cbc01913fe011c047810f032e081c02b88ed0346294c2b28ae10bba139402080cf1565068e6ae8028832f006441b87df13fe1e54000819587ee28b2047c73d008f269c08c820f008e28ec0cb81a3106e1cc443e8a4110621e6c79780fd008642a4032808f020206542cc91191aa228cc2a78bab14a5065608c81a700ea12cc0ca938a834f05e444f408f811e269a0d1c9a7023200644ff922b148906860bc8180832f062c0238a3b134e0464107801913fe20dc43987df0f7e065c0d0805314a6060406b81790a16065444f944d021e06f43ca8a65217d06860d08118811f0464277808f255d068641b888f0b32066689b8152832f269c08c820f106e20c40c58a45032e13a4778419780a6046452f88e1215d06560ae88e083273edc0a941858ae2146206bc58d01ad06062c780d682fb164406b4179890a035a0bbc48701ad05262d380d6828f06ac06b41418346035a09fc51701ad04c6a3181de8127518c049407780ba01da08bc565022d02cea2580b28223010c1eb410b8e3610da034c71d047d009e0348c2e804701a460440198032043c01180a1004d008e00c810f14761cf401187d9008f20dc44783f52709006636a8019019e008c06a81730bc61f644398853106e223c0008a2d0e4e05b40828a3a8033008c3ec88730216035447681110be619a40a38a45008e16fc24291cb147613949ff80190fde28b2088c0230fb220dc44780db0d5604fc8c6410b80461f6443e87d3022205cc08580e705c20c0451d8eb302a5024609880908223008c3ec80d510e619a4321410b81ae008c3ec8081847e297a023c6d50d4a1aac067864901b5008e0f1810f008e008a038c4770b3a0502023c00d0035008e06d804700461b54088817300e2276435586d5161206a2038c0db02e6179c3558a4514be084c06b80811022224c746859500e22924529407184c601c48618a0f08ea13ac79940819096042a023ca3b008e28c4040873d021e20dc1fa888f117a036c079c00d017102060118a45008e294c08c80810b42269a040c04700462914040806f021d02065188a53023213b40408a5e808f011c0798513029205d61d9805682d326ec06d414981e6297c3928a3b07ea008c522873d021e23b4275814900ae2b8400f874f04ba1a9450782aa82931e8c02b40f39476035c0fc810f004629141fa8a5f01e61c942ce87a526ae05cc39c89a70e06223c0a494668047008c0b981f9008e043c0b48a31106e223c8c1815282d3))) (q (q (ReplayFast.packedGroup 6 0x9c04980230796020c38f887d00863aec4ed8b5301b60034046873e8127060c011c0930006008c51d40a382f217cc84c86a10d4a0b841604093843600645168027021e28c443e87d31d660b8441b888f07b214b4073816c804f024c518873d0146046441b888f014a009c08640a59462011c2ca819881471cf404980cb02b6029406240a18002501a04ac10900f5024e004804313ce1c7441b8831111e1cf40b18a0303e227c2044c13702e5014651d80010305008638f87310f9e0004044400b800e014400583e9028e0f9c17e83eb00410106003873d00820254064805102ba024c06a80410a720eac20f82450145014600080070e7a024c06a871b00a2062c020817300160f9c17085e321fe02849d68a3281431c1c288857300790146070800680830284003c00101ba298c003809300a20c040c480d501be4aa49be8245008200848758b9101e2036c1d4801902160cea06fc0df064e037206fc0dd00a20c043a488bb271d03768588051800205cc09e809301aa178c38d93b900a2002400c92e510fa214c75d810480a3024c06a85e30e3621cc43e883f10a63aec028801923ae03ba06bc71b23861c1c99a40518012041439380508127024c876801881270e740fc839d012605cc00c871f106e21f4447884d01724b840bf40d3800203ca068ca53001207fa067c70d181902fe03689c8816b036c0b983370d922d6479140b18b2a0602053cde5111e0662051c11502e5025e08c84ef021d022e0ca93e5008d02261d280430726276a041c39d021d01e608c85970189008e004808880070004001805100060f341e5821b13b1000e01382970202008c015871d10e61d443df8015000617bc045836f00ee091412c831d05c230f43d686a080ef42d47c5865b00d72d6c06d4003802a000c011802b004e00040b9871d011601ac3548d411566086432d85ed0c2e107c2338a4280d72a641e68100804f01bc00a4023802a001c037873f026a0054037873f0106015a00ac0d5000e1c6c0138003110620940838015275a008c9dc873f268e11d4756803da7522a32011c00701aa009c08380150436000c9d680b91212223c1288b8107e21a9439d4015802a091406a8c5f01b5005606d8027002a001c08380d50e360e9ca25800311062094011809700561c8c01e82051aa100f601381188047007c01e401580d6009c0118015000e512c1358a61017101ae01380230056000c003944b020e035438d801f03ee0c1c13a818b08ea29ca011c0270e7e000c0038107015a01ac2228123004e000c9d680ad00ee1cfc003944b020e025c00f85f703ee0c1c011819b02e24e740b386e700f208240f74097804e512c254406b804e1cfc003944b00d6041a03bc0270e7e001ca25810701d201ae234936080a3010c4ed403d8bee00f2013c02700d6001c053819f00ee1cf40018051074d01de04b802784360354003828928961cf4045871b016a00ac03b887d12123aec43080b1014617cc002876102a60354003828915b6015c3528026812f001c00180d5026a015c02d802b012e143c0a540b5800e02ce06a803300ad00f6010830700790146028814d007b300435084db007902c608780db01622d6a053c003000e0fb402880d5074e0fa41f8871b26ae0312035c003014e023403540a782e6035400381c9011611dc38d888310e22444403883d014e0c6421284a2814f178c9c486068117001c045800900c5022e003804313ad01de000808b079601dc543408b8a3617ec0a7808d002901de12685fb073a1c742158f3102e6000c43e8c0d011a046479785df0e0a037a015c1e103fd00a62cc89bf02de48cc23a8b94802b002408c8029002a002451880cb000e041c39f944b00de03540018057110620944098909106221c428780cf04221c5c2ef849b0aa211f44508a8c805300240c58119019600a40014015802a1cfa001c14100050056004811914a600540c5814100531664014401580de03540048a530006143c00a8a4500120464529855d261d005600481190b32294c518855d0551000ea258015000607dc015813f004100ae0fb80d70ba600aa001c00700061c5c38991a08007005403b873d000e000c045817d07d20fb478c80a71e524d940038f2505c20fc439e80b317420372059c15d1541000e00a8077000e0fb478c937b09160c0c07a8f290ec203540ea80030c3901de00380b50292022c23a817709ae136c1f4912f02e64dec1f88bcf2732036a00ac007020e01dc00a8177011605f4270820a80ef383c1f64015800e041c0fb8015005702fc01040158f62015a008ca8701ca2b2a003c02b0e7a512c071819b0282067c068816b002205cc06983ff00ee02cc3a48015071e076424d86b7000e08cc60992d30a5e0612069d44b1f261ada008c0e3005603440b583f10282066c39e80d301aa00049c7920101d64ee400884770d5244cc7b393de8023178c0798a871596004444881d10a2211e44f08009003103ae071802b01a21cf41f8814103164fb458a40d1805603dc068850b02e9034607b83e70056038c0a0819b0316512c39e80d301aa0b8418081730bc603ec075885510a620944498ebd1596034456c40fb85fa0be403e843b0e1e12da07bd0b107ce0b8417c80d301aa00ac39e80e3028203dc0b9819b0316512c38d93b10bc61c6c87f8e7508ea) (ReplayFast.packedGroup 6 0x5c003802900820054016805b023200d606a8425002e1c6c274804c805b001c0ae801d002e10c40a18535023e15b2015c01700b500a60148075017100a6004801701aa00ac014802d01b6016402d402d800a0b0c9a38675280e101477d8e4e8057007400b80d50e36001c0a28883005a201c21280590c42127406d817308ea013a014c01701aa05cc310842500b5007639e8007003a010400a8029000200ac03b402f80da018a015c0d5002e4dac2128935068220f41e5866924ba2802014c007002e015c218811f273d007603a8017000e00a40008135003a01da014c019003b005c06a871b000e015c04680c500f601442b2838b02ba27ea00bc075018a01d400e801701aa1c6c1e580010232071c0d84025a26e071a00ec0170052035438d8119134e297c2ab926a802f00a4003801700160094017839d0056023c77d801c805f005c03a8018805700a400b800b01aa31843e980010796501c01d4025802e002c03f8029002e002c82b873d003a001400480a1251a1a04727401d804a014200bc075000a018c015801d00c2017404e80a9015632b4137838d0882005a015c0d500c6001c02b802915c2000406293b900ee00ac0ed85f70882009402883070d4211d40bc85110b3a03b2015c24d000e1c6c0458173000e03140ae859d010500a6014802b000e4f0400c4029805202cc0034029802a001c015803500524f040028a5f1476046429682790b36155c44788910faa206493289ac805300ac01a8015000e00bc0144035800e00647a18120805f4eb4056873f002a0284002813b00fe3932015c015011a00d40174029805200ac27080b6805f0e7400080c500a2018c08c9407005d00d601a808d000e001403e84570e7e083497d802b041202b49d6856d184e3a1201ac08d073a001c06a8173006a01cc048813c806b035400a839d00a21c6c1fa803500964d5c50b4035800e05749b9841f0a86031a017c0d5072a1c94003871b1f76059445f888f005e0574074829280671c9439c85950b3a014a002c005002a035438d80070002015c01b821b003200cc01a4037800a0054000940701aa0e7404680c5023231ac7dd402f8e360bac45f80a302e50016003800100ea035421c802500a20104031807700d2057412680c500ae1c6c43887cb011604642cd802f048e0e942f085e301fa036c0b9818d000a153c167805a805f035438d8075000e10e401280510082018c41b888f018a015c0008077049a01a40ae808b02323eec25d834b09961cc43cd807b006e1c341cc8397074230349958419005e0fec033813881171c6c43887cb0aca1e7c29a80fd083e033c1d24077a772035438d808a80d3001c03a80c50b3a144421c802500a2010403180012772035403d824d006e1c6c5198fa310e603b451c81e7081e0fe43df841d09862fa417983230d0e11ec03381cc804b01d4062800107b2501c01280690f4a01ea012c00107b21014a03800700ea03149dc805701aa01dc2b280930b2a014c84b802481270004a0393b90b72242406a408394ae088203bc0c50e360acc08c4075800e3cdc02b40698a2228ec4d38a2d0b3a1312027c15d011e36a40614005800a00aa026cf850266482a01aca5f023228ec0f68a2c805b2b2c7c28ad0805705740bc80c3005305e40474027887a157a006c0db066e4632003c027027a0034014871f005600b4003800b0e620f2c3e780950259001e016802b001a00a438f839d000e1a0c00083cb00f6018c1b782f31d862a1c170811b01ce01a4062402d8052001c122802d048a1c7c1ce883710c200041e580b900c601dc04d402d8052003403d80290e3e002c4418813106e223c39887db000e00ac1ce81090796000405c9407150a414c45e82e101b6039c7c5802c8053034401480350086002404c89ea806b03f41d480298e3a00340238595014d001e015800d004e001c0148035019a269a01ac02b000e05cc38e86a9106e223c56d81290e621f6c41b888f07ea1a248e1873b08ea1c242ca94770316063c0c040298e3a05cc39887db106e223c01486a90e3a20dc44780a102120e7438e88831026470c45e870701b614a420f80b917ce00b606b80d4805305cc4d881b907ea133401686890e76062c23a80b0800f00340038009018200ac38e8173004e20dc447802901a6001c004802b009e003438e8027106e223c56d8075008e297c01a85950e4a013203ac1090132017e0008a8c809f1aa40b9400782e61aa4013802b0e3a001c41b88611106204c24a86e30dc21174337846724b627aa014c02b02e61c74354804f005220dc4478adb025100a638e8173106e223c0148173004e1aa438e8007106e223c56d80af10a621841f8807500120f9c24a838905c23c9437080b5272e069432d85df14021cb402f4075801a1c7441b888f014a009c003800d03661e6c06380f900f5013e38e8173106e223c1fa8029808644cc392802393d60024062400d8002000c011839d0196009c011839d021e008c0278093280e003438f83cb14020dbc1e891a713b605cc438883710fa21cc093847f0f96223c79787d30f7e2d4ca3b80db03ba020c249811b00ea00a4478812c8107024c011804f280e00341e5871f1402469c0b98a8727721c7c0d980af23861f6c40286a50d56414c06d82e10be624e435180d508ea10ac31389fc801b)) (q (ReplayFast.packedGroup 5 0x16c001802f001d000e00180c0801f018c004873d001e0dbc09e400f8002002439e8003010e0044007813c80232d0c59f88270e8d003e002920b05e62acc20f82450d520222004c0010006021c0048a5f148a04640ce84e901fe021451e8b4280131c7c00080c500b603fc08c4003800a01bc39f8007026a000600280070002057488282e300ae02e44ef8113162d0006002801500061cf403780ad0012011c062800910fa3cbc75d88710e7a4eb486380011d59002639e93ad015a1c7c0ce80871689000e008865b002a0024002800700261c7c52f8a45021e01c40b98003010e41ec0ce800f00a9004e008865b002a006c009836f002e020400a801b0022196c009836f002e21f41e58ebb218e017a00bc0050d4a1aa40b990b5047624e2009c005162a2b6428880168023005400d80050022036c3918013003a1c7c0ac88731e5e1d440358b151d96167451c84750d4a438419b401d94be043c2ce89e31d19004e06280090006005400d801100b61cf49d680ad01b6004c98081728027001439e80db171e021c21e8b5f191603fc05f4011802a006c00480050022297c522859d003a043c1b7807102e6000c009819d010e448459f8b45023a316c3db401d94be1674002873d0ce201bc0568b65008d004600a80c50b3a144438f81591e5e3aec4388ecd218e000623a80050d4a43840b991d50d0a0004008401b800a285c4ff8a090a221c7c00bc59d0e4a28e47668ecf0d4a11d404f40158012005c00a8062802f000c0028007085a1cf41a4815500624eb406d81370e46091400d80210e3e056407e8837102e14ec418854f004e2c1c1f089bc802b005c09e8751000a001c216801d002a09141ba813701b600fc0b9401d800e00740024017800e00140878017003b196c3318b8301b5005e439871f000e297c002804313b2015c4b48bd30262011406d854f023201e404b843d0072193200ac36f000a001c3df875106463ad403284e5290900260028009155628ec39285110b3a1c7c51c8ecd1f461a9423a940721c2036410a4009818a0fd400287250f4a4ccc38f89a700de0024087855709de0f7a004c005000e015c0248118800b005400e8017000a00940118acb030e1c942ab88c4800b0354002866d003a00b406a80050cda005c01489e1001200aa014c21b01aa1c6c07f80c480470354002866d0e36009407f8022804b0354002866d003a00b200ac0d5000a19b400e8025014200540148035005b27c400481188053028400a801d002e035438d8acb15a2061c93b402580160282002c01d00524eb400280d50e3600049dc887110fa00f440c8ebb0a2200942a34029803a) (ReplayFast.packedGroup 3 0x1400090ed001200040038003001600340ab8174801b002c00380050002000c004800f00ae2b8400f80bc8017001c00280010012003c0af4003800a002400380030012001c002800100321c7c005873d106e2184447800d157a2aac54d821509d61c948b586df0cc605a2006c0010012006438f887d0fa620dc4478861000a1cf400383f502561334006818b1f1600cc5658b15017627aa007c00100321c7c005800500121cf4a318927120225940b9872507ea4f6a004c001000a078c39f400180ea0002001c11700ad0006004873d00060004275813c8003000402d40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43857 : (runProg 6 (evenMask 217) (s43857,get4 s43857 0) p43857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 39] [57] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 33] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h46 h54 h60 h63 h64 h66 h89 h94 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43857 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z749 71),(R (R Z5220 u60 60) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1591,Z6859,Z1591,Z1591⟩,⟨Z2570,Z7663,Z2570,Z2570⟩⟩,⟨⟨(R Z295 u66 66),Z3875,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z947,(R (R Z5415 u60 60) u124 124),Z947,Z947⟩,⟨Z1899,Z6991,Z1899,Z1899⟩,⟨(R (R Z2718 u100 100) u124 124),Z7824,(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z452,(R (R Z4416 u60 60) u124 124),Z452,Z452⟩,⟨Z1058,(R Z5792 u107 107),Z1058,Z1058⟩,⟨(R Z2077 u100 100),Z7223,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2936 57)⟩,⟨⟨Z594,(R Z4868 u107 107),Z594,Z594⟩,⟨Z1221,Z6748,Z1221,Z1221⟩,⟨(R Z2321 u61 61),Z7458,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3428⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3737,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z802,(R (R Z5308 u60 60) u124 124),Z802,Z802⟩,⟨(R u36 Z1714 36),Z6880,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2613,Z7703,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3986,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z975 28),Z5545,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7056,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7849,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z485,(R Z4608 u107 107),Z485,Z485⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5835 u60 60) u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2151,Z7263,Z2151,Z2151⟩,Z3018⟩,⟨⟨Z632,Z4942,Z632,Z632⟩,⟨(R u28 Z1291 28),Z6772,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2418 63),Z7484,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨(R u65 Z856 65),Z5367,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z6898,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,⟨Z2651,Z7732,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z337 7),Z4106,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z997,Z5711,Z997,Z997⟩,⟨(R u7 Z1987 7),Z7107,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2857⟩,⟨⟨Z525,Z4680,Z525,Z525⟩,⟨(R u7 Z1141 7),Z6065,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z7295,Z2198,Z2198⟩,Z3317⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5031,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6803,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7558,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3827,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z901,Z5390,Z901,Z901⟩,⟨(R u36 Z1832 36),Z6950,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2670,Z7798,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z369 71),Z4286,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1023,Z5762,Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z7164,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u28 Z560 28),(R (R Z4722 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1177,Z6649,Z1177,Z1177⟩,⟨(R u36 Z2257 36),Z7414,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3375⟩,⟨⟨(R u7 Z713 7),(R (R Z5146 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z6830,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z7615,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,(R (R Z5266 u60 60) u124 124),Z769,Z769⟩,⟨(R (R Z1603 u96 96) u127 127),Z6864,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2584,Z7669,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z954,Z5470,Z954,Z954⟩,⟨(R Z1919 u97 97),Z7018,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7829,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z459,(R Z4556 u107 107),Z459,Z459⟩,⟨Z1070,(R Z5802 u107 107),Z1070,Z1070⟩,⟨(R Z2082 u100 100),Z7239,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z598 u92 92),Z4878,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1230 u96 96),Z6756,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2339,Z7464,Z2339,Z2339⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z809 u96 96),Z5321,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u36 Z1727 36),Z6885,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2632,Z7708,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),(R Z4014 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u28 Z979 28),(R (R Z5549 u60 60) u124 124),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1954,Z7066,Z1954,Z1954⟩,(R u63 Z2827 63)⟩,⟨⟨(R Z491 u66 66),Z4624,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1108,(R (R Z5845 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z2161 u46 46),Z7271,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 Z3032 57)⟩,⟨⟨Z641,(R (R Z4964 u60 60) u124 124),Z641,Z641⟩,⟨(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z6782,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2431,Z7499,Z2431,Z2431⟩,Z3503⟩⟩,⟨⟨⟨Z184,Z3787,Z184,Z184⟩,⟨Z877,Z5375,Z877,Z877⟩,⟨(R u36 Z1820 36),Z6909,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2657,Z7777,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z341 7),Z4126,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1003,(R (R Z5715 u60 60) u124 124),Z1003,Z1003⟩,⟨(R u7 Z1995 7),Z7120,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2872 u127 127)⟩,⟨⟨(R Z543 u107 107),(R (R Z4687 u60 60) u124 124),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u7 Z1148 7),Z6381,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z7336,Z2212,Z2212⟩,Z3322⟩,⟨⟨Z679,(R (R Z5040 u60 60) u124 124),Z679,Z679⟩,⟨(R Z1393 u89 89),Z6809,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2485,Z7566,Z2485,Z2485⟩,Z3564⟩⟩,⟨⟨⟨Z262,Z3833,Z262,Z262⟩,⟨(R Z911 u66 66),(R (R Z5395 u60 60) u124 124),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u36 Z1836 36),Z6960,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2678 36),Z7802,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4306 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1030,Z5770,Z1030,Z1030⟩,⟨(R u36 Z2041 36),Z7169,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z2910⟩,⟨⟨(R u28 Z566 28),Z4745,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 Z1193 32),Z6713,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R (R Z2291 u107 107) u124 124),Z7433,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3384⟩,⟨⟨(R u7 Z720 7),(R Z5160 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z6834,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2524 57),Z7629,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u32 Z777 32),Z5274,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6868,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2590,Z7683,Z2590,Z2590⟩⟩,⟨⟨(R u7 Z309 7),Z3883,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z966,(R (R Z5492 u60 60) u124 124),Z966,Z966⟩,⟨(R Z1923 u97 97),Z7029,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2745 u61 61),Z7834,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z469,Z4570,Z469,Z469⟩,⟨Z1075,(R (R (R Z5809 u60 60) u107 107) u124 124),Z1075,Z1075⟩,⟨(R u57 Z2095 57),Z7244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z615,(R (R Z4892 u60 60) u124 124),Z615,Z615⟩,⟨(R Z1234 u96 96),Z6760,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7470,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3451⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3759,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z817 1),Z5333,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z6889,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨Z2640,Z7717,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z329 71),Z4024,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z983,Z5567,Z983,Z983⟩,⟨(R Z1972 u110 110),Z7073,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u63 Z2836 63)⟩,⟨⟨Z499,(R (R Z4644 u60 60) u124 124),Z499,Z499⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5858 u60 60) u124 124),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2171,Z7277,Z2171,Z2171⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z649,(R (R Z4977 u60 60) u124 124),Z649,Z649⟩,⟨(R u28 Z1346 28),Z6788,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2451 u127 127),Z7513,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3805,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z884,Z5379,Z884,Z884⟩,⟨(R u36 Z1824 36),Z6923,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2661,Z7781,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z361 71),Z4176,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1012,(R (R Z5736 u60 60) u124 124),Z1012,Z1012⟩,⟨(R u71 Z2010 71),Z7126,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2876 u127 127)⟩,⟨⟨Z547,(R (R Z4701 u60 60) u124 124),Z547,Z547⟩,⟨(R u71 Z1163 71),Z6497,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2243,Z7366,Z2243,Z2243⟩,Z3335⟩,⟨⟨(R Z699 u94 94),(R (R Z5052 u60 60) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6816,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2489,Z7586,Z2489,Z2489⟩,Z3586⟩⟩,⟨⟨⟨Z269,Z3840,Z269,Z269⟩,⟨(R Z916 u66 66),(R (R Z5401 u60 60) u124 124),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u36 Z1842 36),Z6978,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2693,Z7810,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z418 65),(R Z4336 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1044,(R (R Z5777 u60 60) u124 124),Z1044,Z1044⟩,⟨(R u36 Z2049 36),Z7191,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z2914⟩,⟨⟨Z577,(R (R Z4766 u60 60) u124 124),Z577,Z577⟩,⟨Z1198,Z6724,Z1198,Z1198⟩,⟨Z2295,Z7439,Z2295,Z2295⟩,Z3390⟩,⟨⟨(R u71 Z733 71),(R (R Z5176 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1553,Z6848,Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z7638,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z791,(R (R Z5290 u60 60) u124 124),Z791,Z791⟩,⟨(R u1 Z1663 1),Z6875,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7699,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3966 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z971,(R (R Z5506 u60 60) u124 124),Z971,Z971⟩,⟨Z1931,Z7033,Z1931,Z1931⟩,⟨Z2764,Z7843,Z2764,Z2764⟩⟩,⟨⟨Z476,(R (R Z4582 u60 60) u124 124),Z476,Z476⟩,⟨Z1082,(R (R Z5821 u60 60) u124 124),Z1082,Z1082⟩,⟨(R (R Z2131 u97 97) u107 107),Z7258,(R (R Z2131 u97 97) u107 107),(R (R Z2131 u97 97) u107 107)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z626,Z4907,Z626,Z626⟩,⟨(R u57 Z1245 57),Z6766,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z2404 63),Z7480,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z843 65),Z5337,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z6894,Z1765,Z1765⟩,⟨Z2645,Z7726,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z333 71),Z4058,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 Z987 28),(R (R Z5579 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,Z7078,Z1977,Z1977⟩,Z2848⟩,⟨⟨Z518,(R (R Z4666 u60 60) u124 124),Z518,Z518⟩,⟨(R u7 Z1132 7),(R (R Z5869 u60 60) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7287,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z653,(R (R Z5019 u60 60) u124 124),Z653,Z653⟩,⟨Z1384,Z6793,Z1384,Z1384⟩,⟨Z2459,Z7535,Z2459,Z2459⟩,Z3527⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3823,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z894,(R Z5384 u107 107),Z894,Z894⟩,⟨(R u36 Z1828 36),Z6938,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2665,Z7791,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z365 71),(R Z4220 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1019,(R (R Z5750 u60 60) u124 124),Z1019,Z1019⟩,⟨(R u71 Z2018 71),Z7153,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2885⟩,⟨⟨(R u28 Z554 28),Z4712,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u71 Z1171 71),Z6529,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2249,Z7393,Z2249,Z2249⟩,Z3355⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5086 u60 60) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1447,Z6822,Z1447,Z1447⟩,⟨(R u128 Z2499 128),Z7603,(R u128 Z2499 128),(R u128 Z2499 128)⟩,Z3595⟩⟩,⟨⟨⟨Z288,Z3866,Z288,Z288⟩,⟨Z941,(R (R Z5406 u60 60) u124 124),Z941,Z941⟩,⟨Z1893,Z6985,Z1893,Z1893⟩,⟨(R (R Z2713 u100 100) u124 124),Z7814,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4364 u60 60) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1051,Z5783,Z1051,Z1051⟩,⟨Z2070,Z7198,Z2070,Z2070⟩,(R u128 Z2924 128)⟩,⟨⟨Z585,(R (R Z4811 u60 60) u124 124),Z585,Z585⟩,⟨Z1209,Z6730,Z1209,Z1209⟩,⟨(R (R Z2316 u46 46) u61 61),Z7453,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R u71 Z742 71),(R (R Z5190 u60 60) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6852,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨(R Z2556 u97 97),Z7653,(R Z2556 u97 97),(R Z2556 u97 97)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z751 71),Z5230,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u96 96),Z6860,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2576,Z7665,Z2576,Z2576⟩⟩,⟨⟨(R Z296 u66 66),Z3876,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z948,Z5427,Z948,Z948⟩,⟨Z1900,Z7005,Z1900,Z1900⟩,⟨Z2719,Z7825,Z2719,Z2719⟩⟩,⟨⟨Z453,Z4536,Z453,Z453⟩,⟨Z1060,(R (R (R Z5794 u60 60) u107 107) u124 124),Z1060,Z1060⟩,⟨(R Z2078 u100 100),Z7227,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2937 57)⟩,⟨⟨(R Z595 u92 92),(R Z4869 u107 107),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1224,Z6749,Z1224,Z1224⟩,⟨Z2332,Z7459,Z2332,Z2332⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),(R (R Z5310 u60 60) u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u36 Z1723 36),Z6881,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2619,Z7704,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z3992,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z976,Z5546,Z976,Z976⟩,⟨(R (R Z1949 u46 46) u54 54),Z7059,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2771 u125 125),Z7850,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z487 u66 66),(R Z4612 u107 107),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5838,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2157 u46 46),Z7265,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z635,Z4946,Z635,Z635⟩,⟨(R u28 Z1302 28),Z6773,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2420 63),Z7485,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3498⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3783,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z859 u89 89),Z5368,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6899,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2652,Z7769,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),Z4108,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z999,Z5712,Z999,Z999⟩,⟨(R u7 Z1990 7),Z7111,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2858⟩,⟨⟨Z531,Z4684,Z531,Z531⟩,⟨(R u7 Z1143 7),Z6081,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z7298,Z2207,Z2207⟩,Z3318⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5034 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1389 u89 89) u92 92),Z6804,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7561,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3828,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z903,Z5391,Z903,Z903⟩,⟨(R u36 Z1833 36),Z6952,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u36 Z2672 36),Z7799,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z370 71),Z4290,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1025,(R (R Z5766 u60 60) u124 124),Z1025,Z1025⟩,⟨Z2024,Z7166,Z2024,Z2024⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u28 Z562 28),(R (R Z4723 u60 60) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1182,Z6681,Z1182,Z1182⟩,⟨(R u36 Z2260 36),Z7419,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3376⟩,⟨⟨(R u7 Z714 7),Z5151,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6831,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z7616,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z770 32),Z5271,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6865,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2585 u54 54),Z7671,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u7 Z305 7),Z3880,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z958,(R (R Z5471 u60 60) u124 124),Z958,Z958⟩,⟨(R Z1920 u97 97),Z7019,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7830,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z462,Z4562,Z462,Z462⟩,⟨Z1072,(R Z5803 u107 107),Z1072,Z1072⟩,⟨Z2083,Z7240,Z2083,Z2083⟩,(R u57 Z2945 57)⟩,⟨⟨Z599,(R (R Z4881 u60 60) u124 124),Z599,Z599⟩,⟨Z1231,Z6757,Z1231,Z1231⟩,⟨(R (R Z2342 u110 110) u125 125),Z7465,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z810 u96 96),Z5323,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1729,Z6886,Z1729,Z1729⟩,⟨Z2634,Z7713,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z326 71),Z4018,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z980,(R (R (R Z5557 u60 60) u107 107) u124 124),Z980,Z980⟩,⟨Z1957,Z7069,Z1957,Z1957⟩,(R u63 Z2830 63)⟩,⟨⟨(R Z492 u66 66),Z4628,(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1114,(R (R Z5848 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z2162 u46 46),Z7273,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 Z3034 57)⟩,⟨⟨Z644,Z4972,Z644,Z644⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),Z6784,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7503,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3505⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3789,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z879,Z5376,Z879,Z879⟩,⟨(R u36 Z1821 36),Z6911,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2658,Z7778,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z342 7),(R Z4156 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1006,(R (R (R Z5723 u60 60) u107 107) u124 124),Z1006,Z1006⟩,⟨(R u7 Z1996 7),Z7121,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2873 u127 127)⟩,⟨⟨(R Z544 u107 107),(R (R Z4688 u60 60) u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u7 Z1149 7),Z6461,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z7344,Z2213,Z2213⟩,Z3323⟩,⟨⟨Z680,Z5042,Z680,Z680⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6810,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u128 Z2486 128),Z7571,(R u128 Z2486 128),(R u128 Z2486 128)⟩,Z3566⟩⟩,⟨⟨⟨Z265,Z3835,Z265,Z265⟩,⟨(R Z913 u66 66),Z5397,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u36 Z1837 36),Z6971,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2679,Z7806,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4307 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1032,(R (R Z5772 u60 60) u124 124),Z1032,Z1032⟩,⟨(R u36 Z2042 36),Z7172,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2911⟩,⟨⟨Z573,(R (R Z4749 u60 60) u124 124),Z573,Z573⟩,⟨Z1194,Z6714,Z1194,Z1194⟩,⟨(R (R (R Z2292 u100 100) u107 107) u124 124),Z7435,(R (R (R Z2292 u100 100) u107 107) u124 124),(R (R (R Z2292 u100 100) u107 107) u124 124)⟩,Z3385⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5163 u60 60) u107 107) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6835,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2525 57),Z7634,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R (R Z5275 u60 60) u124 124),Z780,Z780⟩,⟨(R u32 Z1614 32),Z6869,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2596,Z7684,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z312 7),Z3884,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z968,(R (R Z5497 u60 60) u124 124),Z968,Z968⟩,⟨Z1924,Z7030,Z1924,Z1924⟩,⟨Z2757,Z7837,Z2757,Z2757⟩⟩,⟨⟨Z470,Z4574,Z470,Z470⟩,⟨Z1076,(R (R (R Z5812 u60 60) u107 107) u124 124),Z1076,Z1076⟩,⟨(R u121 Z2115 121),Z7246,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2955 121)⟩,⟨⟨Z620,(R (R Z4896 u60 60) u124 124),Z620,Z620⟩,⟨(R u57 Z1239 57),Z6761,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2347 u125 125),Z7471,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3760,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u1 Z823 1),Z5334,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6890,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨Z2642,Z7722,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z330 71),Z4030,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z984 28),Z5568,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7074,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z2838⟩,⟨⟨Z514,Z4652,Z514,Z514⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5860 u60 60) u124 124),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2177,Z7278,Z2177,Z2177⟩,(R u63 Z3231 63)⟩,⟨⟨Z650,(R (R Z5010 u60 60) u124 124),Z650,Z650⟩,⟨(R u28 Z1347 28),Z6789,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7515,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3522⟩⟩,⟨⟨⟨Z194,Z3806,Z194,Z194⟩,⟨Z885,(R (R Z5380 u60 60) u124 124),Z885,Z885⟩,⟨(R u36 Z1825 36),Z6925,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2662,Z7783,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4182 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1015,(R (R Z5741 u60 60) u124 124),Z1015,Z1015⟩,⟨(R u71 Z2012 71),Z7127,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u28 Z549 28),(R (R Z4702 u60 60) u124 124),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u71 Z1165 71),Z6513,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2244 36),Z7367,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3341⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5054 u60 60) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6817,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u128 Z2490 128),Z7587,(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3589⟩⟩,⟨⟨⟨Z270,Z3841,Z270,Z270⟩,⟨Z917,Z5403,Z917,Z917⟩,⟨(R u36 Z1844 36),Z6981,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2696,Z7811,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4361 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1046,Z5779,Z1046,Z1046⟩,⟨Z2054,Z7193,Z2054,Z2054⟩,(R u128 Z2921 128)⟩,⟨⟨Z579,(R (R Z4782 u60 60) u124 124),Z579,Z579⟩,⟨(R u32 Z1200 32),Z6725,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2306,Z7440,Z2306,Z2306⟩,Z3412⟩,⟨⟨(R u71 Z736 71),(R (R Z5181 u60 60) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u32 Z1554 32),Z6849,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 Z2544 121),Z7639,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z795,(R (R Z5296 u60 60) u124 124),Z795,Z795⟩,⟨(R u1 Z1666 1),Z6876,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2610 u122 122),Z7700,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3974,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z972 28),(R (R Z5540 u60 60) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1937,Z7036,Z1937,Z1937⟩,⟨(R (R Z2766 u118 118) u125 125),Z7844,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z478,(R (R Z4584 u60 60) u124 124),Z478,Z478⟩,⟨Z1088,(R (R Z5826 u60 60) u124 124),Z1088,Z1088⟩,⟨Z2136,Z7260,Z2136,Z2136⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z628,Z4914,Z628,Z628⟩,⟨(R u57 Z1248 57),Z6767,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2407 63),Z7481,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z847 65),(R (R Z5338 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1771 36),Z6895,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2646,Z7727,Z2646,Z2646⟩⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,⟨(R u28 Z988 28),(R (R Z5582 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1981 7),Z7079,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2852⟩,⟨⟨Z519,(R (R Z4667 u60 60) u124 124),Z519,Z519⟩,⟨(R u7 Z1135 7),Z6029,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7288,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z654,(R Z5023 u107 107),Z654,Z654⟩,⟨Z1385,Z6794,Z1385,Z1385⟩,⟨Z2461,Z7538,Z2461,Z2461⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3824,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z895,(R Z5386 u107 107),Z895,Z895⟩,⟨(R u36 Z1829 36),Z6939,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2666,Z7792,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4246 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1020 u92 92),(R Z5757 u107 107),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u71 Z2019 71),Z7155,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2888⟩,⟨⟨Z555,(R (R Z4713 u60 60) u124 124),Z555,Z555⟩,⟨(R u71 Z1172 71),Z6585,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2251 36),Z7402,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3357⟩,⟨⟨Z705,(R (R Z5100 u60 60) u124 124),Z705,Z705⟩,⟨Z1461,Z6823,Z1461,Z1461⟩,⟨(R u128 Z2500 128),Z7604,(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3596⟩⟩,⟨⟨⟨Z289,Z3868,Z289,Z289⟩,⟨Z942,Z5409,Z942,Z942⟩,⟨Z1894,Z6987,Z1894,Z1894⟩,⟨(R Z2714 u124 124),Z7817,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4388 u107 107),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1053,(R (R Z5784 u60 60) u124 124),Z1053,Z1053⟩,⟨Z2071,Z7199,Z2071,Z2071⟩,(R Z2927 u118 118)⟩,⟨⟨Z587,(R (R Z4824 u60 60) u124 124),Z587,Z587⟩,⟨Z1212,Z6731,Z1212,Z1212⟩,⟨(R (R Z2318 u46 46) u61 61),Z7454,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R u71 Z745 71),Z5201,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 (R u32 Z1563 32) 63),Z6854,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2560,Z7656,Z2560,Z2560⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z754,Z5231,Z754,Z754⟩,⟨(R (R Z1601 u96 96) u127 127),Z6861,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2581 u54 54),Z7666,(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨Z297,Z3877,Z297,Z297⟩,⟨Z950,(R (R Z5429 u60 60) u124 124),Z950,Z950⟩,⟨Z1905,Z7007,Z1905,Z1905⟩,⟨Z2731,Z7827,Z2731,Z2731⟩⟩,⟨⟨Z456,(R (R Z4546 u60 60) u124 124),Z456,Z456⟩,⟨Z1064,(R Z5796 u107 107),Z1064,Z1064⟩,⟨(R Z2079 u100 100),Z7231,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z596 u92 92),(R (R (R Z4874 u60 60) u107 107) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1227,Z6752,Z1227,Z1227⟩,⟨Z2334,Z7460,Z2334,Z2334⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z807 u96 96),Z5317,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u36 Z1724 36),Z6882,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2620,Z7705,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z3996,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z977,Z5547,Z977,Z977⟩,⟨(R (R Z1950 u46 46) u54 54),Z7061,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2825,Z7851,Z2825,Z2825⟩⟩,⟨⟨(R Z488 u66 66),(R (R (R Z4614 u60 60) u107 107) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1103,Z5839,Z1103,Z1103⟩,⟨(R Z2159 u46 46),Z7266,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z637,Z4948,Z637,Z637⟩,⟨(R Z1313 u30 30),Z6775,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2423,Z7487,Z2423,Z2423⟩,Z3500⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3784,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z864,(R (R Z5371 u60 60) u124 124),Z864,Z864⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),Z6900,(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,⟨Z2655,Z7771,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4114 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1000,Z5713,Z1000,Z1000⟩,⟨(R u7 Z1992 7),Z7117,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2863⟩,⟨⟨Z540,(R (R Z4685 u60 60) u124 124),Z540,Z540⟩,⟨(R u7 Z1145 7),Z6089,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z7300,Z2209,Z2209⟩,Z3319⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5036,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1390 u89 89) u92 92),Z6806,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7563,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z905,Z5392,Z905,Z905⟩,⟨(R u36 Z1834 36),Z6955,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2673,Z7800,Z2673,Z2673⟩⟩,⟨⟨Z386,Z4298,Z386,Z386⟩,⟨Z1027,Z5768,Z1027,Z1027⟩,⟨Z2030,Z7167,Z2030,Z2030⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u28 Z563 28),(R (R Z4724 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1186,Z6701,Z1186,Z1186⟩,⟨Z2281,Z7420,Z2281,Z2281⟩,Z3378⟩,⟨⟨(R u7 Z716 7),Z5153,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1487,Z6832,Z1487,Z1487⟩,⟨(R u57 Z2516 57),Z7622,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z771,Z5272,Z771,Z771⟩,⟨(R Z1605 u127 127),Z6866,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2586 u54 54),Z7672,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3881,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z961,(R (R (R Z5479 u60 60) u107 107) u124 124),Z961,Z961⟩,⟨Z1921,Z7020,Z1921,Z1921⟩,⟨(R (R Z2743 u54 54) u61 61),Z7831,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z466,Z4566,Z466,Z466⟩,⟨Z1073,(R (R (R Z5805 u60 60) u107 107) u124 124),Z1073,Z1073⟩,⟨(R u57 Z2086 57),Z7241,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2946 57)⟩,⟨⟨Z603,Z4883,Z603,Z603⟩,⟨(R Z1232 u96 96),Z6758,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7467,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z811,(R (R Z5325 u60 60) u124 124),Z811,Z811⟩,⟨Z1755,Z6887,Z1755,Z1755⟩,⟨Z2635,Z7714,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z327 71),Z4020,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z981 28),Z5562,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1963,Z7070,Z1963,Z1963⟩,(R u63 Z2833 63)⟩,⟨⟨Z493,Z4632,Z493,Z493⟩,⟨(R Z1123 u94 94),(R (R Z5850 u60 60) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,Z7274,Z2164,Z2164⟩,(R u121 Z3059 121)⟩,⟨⟨Z646,Z4973,Z646,Z646⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6785,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2449 u107 107),Z7505,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3801,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z882,Z5377,Z882,Z882⟩,⟨(R u36 Z1822 36),Z6912,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2659,Z7779,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z343 7),Z4170,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1008,Z5728,Z1008,Z1008⟩,⟨(R u7 Z1997 7),Z7123,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2874⟩,⟨⟨(R Z545 u107 107),Z4696,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u71 Z1158 71),Z6465,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,Z7351,Z2214,Z2214⟩,Z3325⟩,⟨⟨Z683,(R (R Z5045 u60 60) u124 124),Z683,Z683⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6812,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2487,Z7577,Z2487,Z2487⟩,Z3569⟩⟩,⟨⟨⟨Z267,Z3837,Z267,Z267⟩,⟨(R Z914 u66 66),Z5398,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u36 Z1838 36),Z6973,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2682 36),Z7808,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4308 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1038,Z5774,Z1038,Z1038⟩,⟨Z2044,Z7179,Z2044,Z2044⟩,(R u128 Z2912 128)⟩,⟨⟨Z574,Z4754,Z574,Z574⟩,⟨Z1195,Z6715,Z1195,Z1195⟩,⟨(R (R (R Z2293 u100 100) u107 107) u124 124),Z7436,(R (R (R Z2293 u100 100) u107 107) u124 124),(R (R (R Z2293 u100 100) u107 107) u124 124)⟩,Z3386⟩,⟨⟨(R u7 Z723 7),Z5167,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z6836,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z7635,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z785,(R Z5277 u107 107),Z785,Z785⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6871,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2602,Z7687,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z969,(R (R Z5501 u60 60) u124 124),Z969,Z969⟩,⟨Z1925,Z7031,Z1925,Z1925⟩,⟨Z2758,Z7838,Z2758,Z2758⟩⟩,⟨⟨Z472,Z4578,Z472,Z472⟩,⟨Z1077,(R (R (R Z5814 u60 60) u107 107) u124 124),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z7247,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z621,(R (R Z4899 u60 60) u124 124),Z621,Z621⟩,⟨(R u57 Z1242 57),Z6762,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2401,Z7473,Z2401,Z2401⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3762,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u1 Z830 1),Z5335,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1763 u66 66) u97 97),Z6892,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2643,Z7723,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4042 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 Z985 28),(R (R Z5570 u60 60) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7075,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 Z2839 63)⟩,⟨⟨Z515,Z4656,Z515,Z515⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5864 u60 60) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7285,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z651,Z5015,Z651,Z651⟩,⟨(R u28 Z1349 28),Z6790,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7518,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3808,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z891,(R Z5382 u107 107),Z891,Z891⟩,⟨(R u36 Z1826 36),Z6934,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2663,Z7787,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4183 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1017 u92 92),(R (R Z5745 u60 60) u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2013 71),Z7144,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2878⟩,⟨⟨Z551,(R (R Z4703 u60 60) u124 124),Z551,Z551⟩,⟨(R u71 Z1167 71),Z6521,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2246,Z7368,Z2246,Z2246⟩,Z3351⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5069,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6818,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u128 Z2497 128),Z7598,(R u128 Z2497 128),(R u128 Z2497 128)⟩,Z3591⟩⟩,⟨⟨⟨Z271,Z3854,Z271,Z271⟩,⟨Z938,Z5404,Z938,Z938⟩,⟨Z1871,Z6983,Z1871,Z1871⟩,⟨Z2699,Z7812,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4362 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1049,Z5780,Z1049,Z1049⟩,⟨Z2058,Z7195,Z2058,Z2058⟩,(R u128 Z2922 128)⟩,⟨⟨Z581,(R (R Z4797 u60 60) u124 124),Z581,Z581⟩,⟨Z1201,Z6727,Z1201,Z1201⟩,⟨Z2310,Z7441,Z2310,Z2310⟩,Z3415⟩,⟨⟨(R u71 Z739 71),(R (R Z5185 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6850,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u121 Z2548 121),Z7641,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z797,(R (R Z5301 u60 60) u124 124),Z797,Z797⟩,⟨(R u1 Z1672 1),Z6878,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7701,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3976,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z973,(R Z5542 u107 107),Z973,Z973⟩,⟨(R (R Z1945 u46 46) u54 54),Z7038,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7845,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z479,(R Z4594 u107 107),Z479,Z479⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5830 u60 60) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2138,Z7261,Z2138,Z2138⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z629,(R (R Z4919 u60 60) u124 124),Z629,Z629⟩,⟨Z1288,Z6770,Z1288,Z1288⟩,⟨(R u63 Z2413 63),Z7482,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z849 65),Z5363,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1773 36),Z6896,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2647,Z7728,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z335 7),Z4094,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z989,(R (R Z5584 u60 60) u124 124),Z989,Z989⟩,⟨(R u7 Z1984 7),Z7080,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2854⟩,⟨⟨Z520,(R (R Z4668 u60 60) u124 124),Z520,Z520⟩,⟨(R u7 Z1137 7),Z6041,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2194,Z7289,Z2194,Z2194⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z657,(R (R (R Z5027 u60 60) u107 107) u124 124),Z657,Z657⟩,⟨Z1386,Z6795,Z1386,Z1386⟩,⟨Z2463,Z7549,Z2463,Z2463⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3825,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z897,(R Z5387 u107 107),Z897,Z897⟩,⟨(R u36 Z1830 36),Z6941,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2667,Z7793,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4248 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1021 u92 92),(R Z5758 u107 107),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u71 Z2021 71),Z7157,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2897⟩,⟨⟨(R u28 Z556 28),(R (R Z4714 u60 60) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u71 Z1174 71),Z6589,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2253 36),Z7407,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3372⟩,⟨⟨(R u7 Z707 7),(R (R Z5113 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6826,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2502 u110 110),Z7612,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3613⟩⟩,⟨⟨⟨Z293,Z3873,Z293,Z293⟩,⟨Z943,(R (R Z5410 u60 60) u124 124),Z943,Z943⟩,⟨Z1895,Z6988,Z1895,Z1895⟩,⟨(R (R Z2716 u100 100) u124 124),Z7822,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z440,Z4392,Z440,Z440⟩,⟨Z1054,(R (R Z5786 u60 60) u124 124),Z1054,Z1054⟩,⟨Z2072,Z7200,Z2072,Z2072⟩,(R u57 Z2933 57)⟩,⟨⟨Z590,(R (R Z4857 u60 60) u124 124),Z590,Z590⟩,⟨Z1215,Z6733,Z1215,Z1215⟩,⟨(R (R Z2319 u46 46) u61 61),Z7456,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3425⟩,⟨⟨(R u71 Z746 71),Z5203,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1566 63),Z6856,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2563,Z7658,Z2563,Z2563⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3677,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R Z5233 u60 60) u124 124),Z758,Z758⟩,⟨(R (R Z1602 u96 96) u127 127),Z6863,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2582 u54 54),Z7668,(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R Z298 u66 66),Z3878,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z952,(R (R Z5462 u60 60) u124 124),Z952,Z952⟩,⟨Z1911,Z7017,Z1911,Z1911⟩,⟨Z2735,Z7828,Z2735,Z2735⟩⟩,⟨⟨Z457,(R (R Z4548 u60 60) u124 124),Z457,Z457⟩,⟨Z1067,(R (R (R Z5800 u60 60) u107 107) u124 124),Z1067,Z1067⟩,⟨(R Z2081 u100 100),Z7237,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z597 u92 92),Z4876,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1229 u96 96),Z6755,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2336,Z7463,Z2336,Z2336⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z808 u96 96),Z5320,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1726 36),Z6884,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2623,Z7707,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z4010,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z978 28),Z5548,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1951,Z7063,Z1951,Z1951⟩,Z2826⟩,⟨⟨(R Z490 u66 66),(R (R (R Z4616 u60 60) u107 107) u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1105,(R (R Z5841 u60 60) u124 124),Z1105,Z1105⟩,⟨Z2160,Z7267,Z2160,Z2160⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z638,(R (R Z4950 u60 60) u124 124),Z638,Z638⟩,⟨(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z6778,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122)⟩,⟨Z2429,Z7490,Z2429,Z2429⟩,Z3501⟩⟩,⟨⟨⟨Z162,Z3786,Z162,Z162⟩,⟨Z875,Z5374,Z875,Z875⟩,⟨(R u36 Z1819 36),Z6906,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2656,Z7772,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4116 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1002,Z5714,Z1002,Z1002⟩,⟨(R u7 Z1993 7),Z7119,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2864⟩,⟨⟨(R Z541 u107 107),(R (R Z4686 u60 60) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u7 Z1146 7),Z6093,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z7332,Z2210,Z2210⟩,Z3321⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5038,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1391 u89 89) u92 92),Z6807,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7564,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨Z261,Z3830,Z261,Z261⟩,⟨Z908,Z5393,Z908,Z908⟩,⟨(R u36 Z1835 36),Z6956,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u36 Z2676 36),Z7801,(R u36 Z2676 36),(R u36 Z2676 36)⟩⟩,⟨⟨Z387,(R (R Z4305 u60 60) u124 124),Z387,Z387⟩,⟨Z1028,Z5769,Z1028,Z1028⟩,⟨(R u36 Z2036 36),Z7168,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u128 Z2909 128)⟩,⟨⟨(R u28 Z565 28),Z4733,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 Z1191 32),Z6709,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u124 124),Z7423,(R (R (R Z2289 u100 100) u107 107) u124 124),(R (R (R Z2289 u100 100) u107 107) u124 124)⟩,Z3382⟩,⟨⟨(R u7 Z719 7),(R (R Z5155 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z6833,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R u57 Z2518 57),Z7627,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z774 32),Z5273,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6867,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2589,Z7682,Z2589,Z2589⟩⟩,⟨⟨(R u7 Z308 7),Z3882,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z964,(R (R Z5486 u60 60) u124 124),Z964,Z964⟩,⟨(R Z1922 u97 97),Z7021,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7832,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z467,Z4568,Z467,Z467⟩,⟨Z1074,(R Z5808 u107 107),Z1074,Z1074⟩,⟨(R u57 Z2089 57),Z7243,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2947 57)⟩,⟨⟨Z609,(R (R Z4887 u60 60) u124 124),Z609,Z609⟩,⟨(R Z1233 u96 96),Z6759,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7469,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z814 1),Z5330,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6888,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨Z2638,Z7716,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z328 71),Z4022,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z982,(R (R Z5564 u60 60) u124 124),Z982,Z982⟩,⟨(R (R Z1971 u110 110) u118 118),Z7071,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u63 Z2834 63)⟩,⟨⟨Z496,(R (R Z4642 u60 60) u124 124),Z496,Z496⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5855 u60 60) u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2166,Z7275,Z2166,Z2166⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨Z647,Z4975,Z647,Z647⟩,⟨Z1341,Z6786,Z1341,Z1341⟩,⟨(R (R Z2450 u107 107) u127 127),Z7508,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3519⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3803,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z883,Z5378,Z883,Z883⟩,⟨(R u36 Z1823 36),Z6920,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2660,Z7780,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z344 7),Z4172,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1009,(R (R Z5730 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u71 Z2007 71),Z7124,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2875 u127 127)⟩,⟨⟨Z546,Z4700,Z546,Z546⟩,⟨(R u71 Z1161 71),Z6481,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z7352,Z2242,Z2242⟩,Z3326⟩,⟨⟨Z689,(R (R Z5049 u60 60) u124 124),Z689,Z689⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6815,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u128 Z2488 128),Z7579,(R u128 Z2488 128),(R u128 Z2488 128)⟩,Z3570⟩⟩,⟨⟨⟨Z268,Z3839,Z268,Z268⟩,⟨(R Z915 u66 66),Z5399,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u36 Z1839 36),Z6975,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u36 Z2685 36),Z7809,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1041,Z5775,Z1041,Z1041⟩,⟨(R u36 Z2047 36),Z7185,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u128 Z2913 128)⟩,⟨⟨Z576,Z4761,Z576,Z576⟩,⟨(R u32 Z1197 32),Z6722,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7437,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3388⟩,⟨⟨(R u7 Z725 7),(R (R Z5170 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1499 u89 89) u125 125),Z6837,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u121 Z2538 121),Z7636,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z788,(R (R (R Z5283 u60 60) u107 107) u124 124),Z788,Z788⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6874,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7698,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z970,(R (R Z5504 u60 60) u124 124),Z970,Z970⟩,⟨Z1928,Z7032,Z1928,Z1928⟩,⟨Z2761,Z7839,Z2761,Z2761⟩⟩,⟨⟨Z473,(R (R Z4581 u60 60) u124 124),Z473,Z473⟩,⟨Z1079,Z5817,Z1079,Z1079⟩,⟨(R u121 Z2128 121),Z7257,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨Z625,(R (R Z4901 u60 60) u124 124),Z625,Z625⟩,⟨(R u57 Z1244 57),Z6765,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2402,Z7479,Z2402,Z2402⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z840 65),Z5336,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6893,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2644,Z7725,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4044 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z986,(R (R Z5575 u60 60) u124 124),Z986,Z986⟩,⟨(R (R Z1976 u110 110) u118 118),Z7077,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u63 Z2840 63)⟩,⟨⟨Z517,(R (R Z4665 u60 60) u124 124),Z517,Z517⟩,⟨Z1129,(R (R Z5866 u60 60) u124 124),Z1129,Z1129⟩,⟨(R (R Z2185 u110 110) u122 122),Z7286,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z652,Z5017,Z652,Z652⟩,⟨Z1358,Z6791,Z1358,Z1358⟩,⟨Z2454,Z7520,Z2454,Z2454⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3809,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z892,(R Z5383 u107 107),Z892,Z892⟩,⟨(R u36 Z1827 36),Z6937,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2664,Z7788,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4184 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1018 u92 92),(R (R Z5748 u60 60) u124 124),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u71 Z2016 71),Z7145,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2884⟩,⟨⟨(R u28 Z552 28),(R (R Z4704 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u71 Z1169 71),Z6525,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2247 36),Z7392,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3353⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5071 u60 60) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u28 Z1418 28) u60 60),Z6820,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,⟨Z2498,Z7601,Z2498,Z2498⟩,Z3594⟩⟩,⟨⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z940,Z5405,Z940,Z940⟩,⟨Z1879,Z6984,Z1879,Z1879⟩,⟨Z2705,Z7813,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4363 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1050,(R (R Z5781 u60 60) u124 124),Z1050,Z1050⟩,⟨Z2059,Z7197,Z2059,Z2059⟩,Z2923⟩,⟨⟨Z583,Z4799,Z583,Z583⟩,⟨Z1205,Z6728,Z1205,Z1205⟩,⟨Z2313,Z7443,Z2313,Z2313⟩,Z3418⟩,⟨⟨(R u71 Z740 71),(R (R Z5188 u60 60) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6851,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u121 Z2551 121),Z7642,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,(R (R Z5305 u60 60) u124 124),Z799,Z799⟩,⟨Z1712,Z6879,Z1712,Z1712⟩,⟨(R (R Z2612 u118 118) u122 122),Z7702,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3978,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z974,Z5544,Z974,Z974⟩,⟨(R Z1947 u54 54),Z7042,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7846,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z482,(R Z4600 u107 107),Z482,Z482⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5833 u60 60) u124 124),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2145,Z7262,Z2145,Z2145⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z631,(R (R Z4935 u60 60) u124 124),Z631,Z631⟩,⟨(R u28 Z1290 28),Z6771,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2415 63),Z7483,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),Z5366,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,Z6897,Z1791,Z1791⟩,⟨Z2649,Z7729,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z336 7),Z4098,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z990 28),Z5710,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1986 7),Z7092,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2855⟩,⟨⟨Z522,Z4676,Z522,Z522⟩,⟨(R u7 Z1139 7),Z6057,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,Z7292,Z2196,Z2196⟩,(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨Z663,Z5030,Z663,Z663⟩,⟨Z1387,Z6797,Z1387,Z1387⟩,⟨Z2472,Z7551,Z2472,Z2472⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3826,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z899,(R (R (R Z5388 u60 60) u107 107) u124 124),Z899,Z899⟩,⟨(R u36 Z1831 36),Z6944,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2669 36),Z7796,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u71 Z368 71),Z4274,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1022 u92 92),(R (R (R Z5759 u60 60) u107 107) u124 124),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u71 Z2022 71),Z7163,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u28 Z558 28),(R (R Z4716 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u71 Z1175 71),Z6641,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,Z7408,Z2255,Z2255⟩,Z3373⟩,⟨⟨(R u7 Z710 7),Z5138,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6828,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,Z7614,Z2507,Z2507⟩,Z3615⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3874,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z945,(R (R Z5413 u60 60) u124 124),Z945,Z945⟩,⟨Z1897,Z6990,Z1897,Z1897⟩,⟨(R (R Z2717 u100 100) u124 124),Z7823,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z450,Z4396,Z450,Z450⟩,⟨Z1056,(R Z5790 u107 107),Z1056,Z1056⟩,⟨Z2076,Z7201,Z2076,Z2076⟩,(R u57 Z2935 57)⟩,⟨⟨(R Z593 u92 92),(R (R Z4866 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1220,Z6744,Z1220,Z1220⟩,⟨(R (R Z2320 u46 46) u61 61),Z7457,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3427⟩,⟨⟨(R u71 Z748 71),(R (R Z5206 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1590,Z6858,Z1590,Z1590⟩,⟨Z2564,Z7659,Z2564,Z2564⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43857 ok43857)
