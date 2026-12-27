import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s20198 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963870381587251254) (lf 57349) (lf 57349)) (node (lf 12416491657) (lf 909828290939273254) (lf 12416491657) (lf 12416491657)) (lf 12618104422856315822162) (lf 3309873)) (node (node (lf 1663115) (lf 105561572671552) (lf 1663115) (lf 1663115)) (lf 101167217918100) (lf 120410617757850) (lf 3342697)) (node (node (lf 47832447000599) (lf 14362116182) (lf 47832447000599) (lf 47832447000599)) (lf 175926223028272) (lf 197918938923080) (lf 900825483422728199)) (node (node (lf 2214846487) (lf 5903624713299868942348) (lf 2214846487) (lf 2214846487)) (lf 981897982089117834) (lf 3187075) (lf 117657945423896))) (node (node (node (lf 1204363) (lf 109963377180726) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1071961177267748926) (lf 26941055131661) (lf 26941055131661)) (lf 66526426882133) (lf 3522875)) (node (node (lf 1433739) (lf 1008916274136907848) (lf 1433739) (lf 1433739)) (lf 105015642841239) (lf 105785658228184424395685918) (lf 3375481)) (node (node (lf 18143619768341) (lf 15033204832) (lf 18143619768341) (lf 18143619768341)) (lf 1859779) (lf 16040902862) (lf 1138772)) (node (node (lf 87046201075363972919787536) (lf 7010501415318493364236) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 6375989323) (lf 3195149) (lf 12214255660))) (node (node (node (lf 4630814725) (lf 12214681654) (lf 4630814725) (lf 4630814725)) (node (lf 12819226795) (lf 8781650096957661364312) (lf 12819226795) (lf 12819226795)) (lf 66526963769369) (lf 3195211)) (node (node (lf 10805715085) (lf 13422592072) (lf 10805715085) (lf 10805715085)) (lf 136901614297241) (lf 123710025179297) (lf 83566776221707)) (node (node (lf 101715094462601) (lf 16644030584) (lf 101715094462601) (lf 101715094462601)) (lf 15503909071) (lf 135255098540210) (lf 15435874315)) (node (node (lf 11208532131) (lf 7969849205141493235732) (lf 11208532131) (lf 11208532131)) (lf 1513262256791076880) (lf 3227927) (lf 15033172012))) (node (node (node (lf 9740205143286557491204) (lf 8456405050) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12282405043) (lf 1008925627905540248) (lf 3424599)) (node (node (lf 12013723795) (lf 15033172052) (lf 12013723795) (lf 12013723795)) (lf 35738356244535) (lf 6778560549) (lf 12080021515)) (node (node (lf 1269787) (lf 855785093397463048) (lf 1269787) (lf 1269787)) (lf 5973286921) (lf 16577781943) (lf 83571339903000)) (node (node (lf 12148056197) (lf 936849887898239002) (lf 12148056197) (lf 12148056197)) (lf 14430134419) (lf 3211559) (lf 1035926877187506228)))) (node (node (node (node (lf 155655) (lf 12214288438) (lf 155655) (lf 155655)) (node (lf 12349390984) (lf 1071957877524906022) (lf 12349390984) (lf 12349390984)) (lf 14967054551) (lf 3424565)) (node (node (lf 9887652990688889487364) (lf 119859653066816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 34638307581975) (lf 191321466421332) (lf 3539307)) (node (node (lf 84023517546404981246148614) (lf 1035945570495938646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 106115624272032) (lf 1630363545429098538) (lf 105562445430848)) (node (node (lf 4228112411) (lf 666609713886167052) (lf 4228112411) (lf 4228112411)) (lf 1663173) (lf 3318163) (lf 123155503644696))) (node (node (node (lf 1597587) (lf 100064014532662) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 936859785516154954) (lf 1433647) (lf 1433647)) (lf 53332287348761) (lf 3350935)) (node (node (lf 1187857) (lf 1117002666804412488) (lf 1187857) (lf 1187857)) (lf 9076653869361651925158) (lf 123160269373654) (lf 3539321)) (node (node (lf 48930482233367) (lf 136354475212896) (lf 48930482233367) (lf 48930482233367)) (lf 55531042054213) (lf 131407076245678) (lf 1035945568885194759)) (node (node (lf 12953329809) (lf 936849886958714892) (lf 12953329809) (lf 12953329809)) (lf 1712335) (lf 3326221) (lf 5637619756))) (node (node (node (lf 13221568645) (lf 900825483422728250) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 103972048137830297449857048) (lf 3178833)) (node (node (lf 936836693155217544) (lf 13422641224) (lf 936836693155217544) (lf 936836693155217544)) (lf 12416622745) (lf 1013431976446263456) (lf 981868290979348504)) (node (node (lf 101715094446217) (lf 630578717843881992) (lf 101715094446217) (lf 101715094446217)) (lf 126458200178888) (lf 8121147479) (lf 16644137080)) (node (node (lf 11476983971) (lf 828753600967917590) (lf 11476983971) (lf 11476983971)) (lf 15101206735) (lf 3162395) (lf 819754092120686644))) (node (node (node (lf 13490004101) (lf 1117015860944044090) (lf 13490004101) (lf 13490004101)) (lf 12282388627) (lf 1794139) (lf 3293533)) (node (node (lf 7748434236364146507923) (lf 15435874388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 69823350956063) (lf 61029808365607) (lf 1008906381418037302)) (node (node (lf 14698111123) (lf 999900281473581064) (lf 14698111123) (lf 14698111123)) (lf 14564335817) (lf 8121147481) (lf 7896107267041817853976)) (node (node (lf 10846928735012479320070) (lf 936849888300892192) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 5704933445) (lf 3326247) (lf 117659824472116)))) (node (node (node (node (lf 286731) (lf 7896071254737473241142) (lf 286731) (lf 286731)) (node (lf 90067113590792198824411146) (lf 7674701312056231444522) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14430134423) (lf 3359031)) (node (node (lf 647185) (lf 126456722931776) (lf 647185) (lf 647185)) (lf 101717107957927) (lf 69825498701911) (lf 3309935)) (node (node (lf 118209782161559) (lf 1117010363788755030) (lf 118209782161559) (lf 118209782161559)) (lf 1597507) (lf 69826438324303) (lf 117653516222475)) (node (node (lf 6375858207) (lf 7453151215494289850380) (lf 6375858207) (lf 6375858207)) (lf 14027366541) (lf 3383707) (lf 10201415704))) (node (node (node (lf 872488965) (lf 963870384271835190) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 1071978769453793374) (lf 7449485359) (lf 7449485359)) (lf 53332287332425) (lf 3522881)) (node (node (lf 5435957261) (lf 117661166649416) (lf 5435957261) (lf 5435957261)) (lf 9076653868811560468630) (lf 1843297) (lf 3359103)) (node (node (lf 48929945329673) (lf 868452) (lf 48929945329673) (lf 48929945329673)) (lf 109964384813188) (lf 679987) (lf 14630871130)) (node (node (lf 123708011454617) (lf 738671705970737172) (lf 123708011454617) (lf 123708011454617)) (lf 14966972619) (lf 3260687) (lf 105561572507692))) (node (node (node (lf 13221798021) (lf 1035933474257109050) (lf 13221798021) (lf 13221798021)) (lf 11215908654132681342992) (lf 136903762043081) (lf 3293521)) (node (node (lf 5570207763) (lf 1008923970718318676) (lf 5570207763) (lf 5570207763)) (lf 16711688377) (lf 1859683) (lf 1116976278524854283)) (node (node (lf 119309428072601) (lf 828747002958528520) (lf 119309428072601) (lf 119309428072601)) (lf 5436416069) (lf 8523800631) (lf 1116976278525018136)) (node (node (lf 15235113123) (lf 855785094336987158) (lf 15235113123) (lf 15235113123)) (lf 123709085524113) (lf 3293467) (lf 864790088797077556))) (node (node (node (lf 900803498022609028) (lf 126452293746746) (lf 900803498022609028) (lf 900803498022609028)) (lf 169328347856916) (lf 52232909905947) (lf 3318163)) (node (node (lf 46732801155093) (lf 1032276) (lf 46732801155093) (lf 46732801155093)) (lf 106115691372719) (lf 16040911015) (lf 100064887291958)) (node (node (lf 10403094669) (lf 7674728314962298044424) (lf 10403094669) (lf 10403094669)) (lf 119310502109321) (lf 16712122552) (lf 9150485864056349065240)) (node (node (lf 15503515811) (lf 7010528450110397169700) (lf 15503515811) (lf 15503515811)) (lf 48933972254741) (lf 3309867) (lf 12080414772)))) (node (node (node (node (lf 1138821) (lf 9150449851752004452406) (lf 1138821) (lf 1138821)) (node (lf 95668988559498) (lf 972881979022753840) (lf 95668988559498) (lf 95668988559498)) (lf 9076798002144061571222) (lf 3359035)) (node (node (lf 81605370723245044590002182) (lf 12885934144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 101717107859607) (lf 69825364451407) (lf 3391859)) (node (node (lf 963870386017198226) (lf 126458467762266) (lf 963870386017198226) (lf 963870386017198226)) (lf 14161584323) (lf 13503584176538450182190) (lf 6711574539)) (node (node (lf 53330676293657) (lf 8781316788803793485836) (lf 53330676293657) (lf 53330676293657)) (lf 1695823) (lf 3260681) (lf 1116991671687872556))) (node (node (node (lf 1409392645) (lf 12214632502) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 8781650082664010203198) (lf 4228243495) (lf 4228243495)) (lf 48933972287513) (lf 3227973)) (node (node (lf 3288604689) (lf 1008916274808094792) (lf 3288604689) (lf 3288604689)) (lf 12953526455) (lf 53332689952801) (lf 3473791)) (node (node (lf 119307280507029) (lf 136354877866086) (lf 119307280507029) (lf 119307280507029)) (lf 15503843529) (lf 2023603) (lf 1117015862219309152)) (node (node (lf 2617548835) (lf 936849887495585812) (lf 2617548835) (lf 2617548835)) (lf 16040845519) (lf 3227925) (lf 136347495596076))) (node (node (node (lf 1122313) (lf 109959619084346) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 123709622395033) (lf 3490133)) (node (node (lf 10403094675) (lf 1117010363385823316) (lf 10403094675) (lf 10403094675)) (lf 1414164371814629402) (lf 15504007363) (lf 5637505035)) (node (node (lf 7969822190145161576596) (lf 738665108900970504) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4899512329) (lf 16712130791) (lf 100065759117336)) (node (node (lf 55528894275589) (lf 8781505945485701529622) (lf 55528894275589) (lf 55528894275589)) (lf 6107603027) (lf 3277089) (lf 864790092957876276))) (node (node (node (lf 614411) (lf 900825485301841984) (lf 614411) (lf 614411)) (lf 101716973740181) (lf 122610245001371) (lf 3424613)) (node (node (lf 12147925125) (lf 9150566962934502342742) (lf 12147925125) (lf 12147925125)) (lf 105565935550638) (lf 6913040457) (lf 123154631229498)) (node (node (lf 10738679948) (lf 7969930263337716285448) (lf 10738679948) (lf 10738679948)) (lf 12175256455500754599946) (lf 69826438225983) (lf 10201235480)) (node (node (lf 1035927981531652258) (lf 828755801064947750) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 52232775721043) (lf 3522861) (lf 136351522422836))))) (node (node (node (node (node (lf 90117) (lf 1008906378532044854) (lf 90117) (lf 90117)) (node (lf 101166211170440) (lf 936849888703545382) (lf 101166211170440) (lf 101166211170440)) (lf 103367511432038939215151126) (lf 3326257)) (node (node (lf 1155085) (lf 8486466149786613104704) (lf 1155085) (lf 1155085)) (lf 99517749035156) (lf 794715) (lf 3359083)) (node (node (lf 47832447049751) (lf 117656200708182) (lf 47832447049751) (lf 47832447049751)) (lf 175926223028256) (lf 197920146899016) (lf 105558753935371)) (node (node (lf 4228128799) (lf 6051198665889813790732) (lf 4228128799) (lf 4228128799)) (lf 14027415749) (lf 3219847) (lf 9150548914451132366872))) (node (node (node (lf 1335435) (lf 9150485880549023481910) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 909834889216999492) (lf 24741897609229) (lf 24741897609229)) (lf 48934106603545) (lf 3244351)) (node (node (lf 1695883) (lf 109957874352200) (lf 1695883) (lf 1695883)) (lf 105015642742935) (lf 123710025195735) (lf 3408249)) (node (node (lf 13745439023113) (lf 126458870415456) (lf 13745439023113) (lf 13745439023113)) (lf 14161633475) (lf 16040902830) (lf 136347495596043)) (node (node (lf 10805780625) (lf 828753600296828940) (lf 10805780625) (lf 10805780625)) (lf 7449731147) (lf 3244301) (lf 1116992771199516716))) (node (node (node (lf 9463472261) (lf 136351656640566) (lf 9463472261) (lf 9463472261)) (lf 16040452267) (lf 66526426767385) (lf 3244363)) (node (node (lf 10805715081) (lf 1117002666804543560) (lf 10805715081) (lf 10805715081)) (lf 12953526453) (lf 123710025113761) (lf 83572212318232)) (node (node (lf 119307280507017) (lf 5460866824533992112136) (lf 119307280507017) (lf 119307280507017)) (lf 117661570236610) (lf 2023543) (lf 868363)) (node (node (lf 11476967587) (lf 6272631657866327261206) (lf 11476967587) (lf 11476967587)) (lf 12396644407632502259728) (lf 3277079) (lf 819244))) (node (node (node (lf 9740205143287027277830) (lf 14362001466) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 12148170915) (lf 1117015867454570648) (lf 3490135)) (node (node (lf 14161207443) (lf 1117015860944044116) (lf 14161207443) (lf 14161207443)) (lf 69823350956091) (lf 1603336999258325028) (lf 1116991671687872523)) (node (node (lf 10404224882845061103626) (lf 909828288926007304) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 14027399365) (lf 16577650871) (lf 105563317338136)) (node (node (lf 98967120789636) (lf 999900282681540634) (lf 98967120789636) (lf 98967120789636)) (lf 14698569923) (lf 3227943) (lf 12080283700)))) (node (node (node (node (lf 286727) (lf 1116992771199549494) (lf 286727) (lf 286727)) (node (lf 12349374600) (lf 7969849215037097885734) (lf 12349374600) (lf 12349374600)) (lf 122610110881943) (lf 3473717)) (node (node (lf 1206988890464952330) (lf 123158187999296) (lf 1206988890464952330) (lf 1206988890464952330)) (lf 11437512784544503578662) (lf 1826911) (lf 3162479)) (node (node (lf 84023517546408279848181766) (lf 14362165334) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 12953567392) (lf 1630361895557480490) (lf 109956800512007)) (node (node (lf 6375596059) (lf 828743704692031500) (lf 6375596059) (lf 6375596059)) (lf 13624713357) (lf 3350935) (lf 9150593950447406153752))) (node (node (node (lf 1597603) (lf 8486466144289054965814) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 972891881070067792) (lf 3288719403) (lf 3288719403)) (lf 66526426882121) (lf 3375425)) (node (node (lf 1140957193) (lf 109959619182664) (lf 1140957193) (lf 1140957193)) (lf 9076653869361651925142) (lf 123160269373646) (lf 3187075)) (node (node (lf 48929945346057) (lf 15033417824) (lf 48929945346057) (lf 48929945346057)) (lf 11953868501719538221060) (lf 974931) (lf 14362001415)) (node (node (lf 15100813457) (lf 7231979437793722482700) (lf 15100813457) (lf 15100813457)) (lf 14966989007) (lf 3162383) (lf 8456192044))) (node (node (node (lf 13221601413) (lf 105558753935418) (lf 13221601413) (lf 13221601413)) (lf 1071961176664260774) (lf 123709622509769) (lf 3211601)) (node (node (lf 1204243) (lf 109959619362888) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 123709958062240) (lf 83569594793995)) (node (node (lf 119307280490633) (lf 828743704423596040) (lf 119307280490633) (lf 119307280490633)) (lf 126458200178882) (lf 8121147447) (lf 864774695634173976)) (node (node (lf 12013854883) (lf 765694403246637078) (lf 12013854883) (lf 12013854883)) (lf 15101206729) (lf 3195163) (lf 7084369478396991160372))) (node (node (node (lf 110511187435657) (lf 819258) (lf 110511187435657) (lf 110511187435657)) (lf 819754100241744018) (lf 6376087635) (lf 3162463)) (node (node (lf 1220629) (lf 868436) (lf 1220629) (lf 1220629)) (lf 69823216705591) (lf 16040911075) (lf 12214255627)) (node (node (lf 119857170497674) (lf 7231979435594699227144) (lf 119857170497674) (lf 119857170497674)) (lf 14027399305) (lf 206716307161176) (lf 8265042148516679974936)) (node (node (lf 10847144907794593103878) (lf 972878685319921696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5704933397) (lf 3162411) (lf 963869284760207412)))) (node (node (node (node (lf 286739) (lf 864791190724673590) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 7969849217236121141290) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 16577716439) (lf 3408183)) (node (node (lf 647179) (lf 1035933475868033088) (lf 647179) (lf 647179)) (lf 101717107957911) (lf 69825498701903) (lf 3342703)) (node (node (lf 118209782145171) (lf 123159932829786) (lf 118209782145171) (lf 118209782145171)) (lf 5033730115) (lf 69826438324271) (lf 117657073008724)) (node (node (lf 1318945) (lf 7674512144379207122956) (lf 1318945) (lf 1318945)) (lf 1712269) (lf 3178761) (lf 136349643374616))) (node (node (node (lf 1409359877) (lf 981884781036519478) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 7969876249829001691198) (lf 3154468903) (lf 3154468903)) (lf 66526963769429) (lf 3547567)) (node (node (lf 2214731785) (lf 9150548940839411433544) (lf 2214731785) (lf 2214731785)) (lf 106115288719541) (lf 6510338081) (lf 3383707)) (node (node (lf 48930482233353) (lf 16643981412) (lf 48930482233353) (lf 48930482233353)) (lf 13893181635) (lf 1666396739890462770) (lf 119856096591962)) (node (node (lf 123708011454609) (lf 828753600833699860) (lf 123708011454609) (lf 123708011454609)) (lf 16040714443) (lf 3293455) (lf 109959619084332))) (node (node (node (lf 73735) (lf 12885426234) (lf 73735) (lf 73735)) (lf 1369121227842879504) (lf 119311441666201) (lf 3342673)) (node (node (lf 1812127763) (lf 1035945568885194836) (lf 1812127763) (lf 1812127763)) (lf 16711622809) (lf 6913040483) (lf 83572212875288)) (node (node (lf 119309428007049) (lf 7231817306008113594376) (lf 119309428007049) (lf 119309428007049)) (lf 44535120437257) (lf 7986798679) (lf 98966247473176)) (node (node (lf 1351717) (lf 936849887629803542) (lf 1351717) (lf 1351717)) (lf 1008921229322158224) (lf 3178785) (lf 12080070708))) (node (node (node (lf 106507) (lf 16643981370) (lf 106507) (lf 106507)) (lf 1387137825643986964) (lf 52232909840411) (lf 3342687)) (node (node (lf 10182981044251920580612) (lf 136347898544212) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 105565935550638) (lf 16577781927) (lf 105562444922938)) (node (node (lf 10805747853) (lf 7969876220142187741192) (lf 10805747853) (lf 10805747853)) (lf 972891882211803272) (lf 136905708208312) (lf 963853888913047576)) (node (node (lf 15503581351) (lf 855774093315014692) (lf 15503581351) (lf 15503581351)) (lf 5704818709) (lf 3375405) (lf 98964503035956)))) (node (node (node (node (lf 1204357) (lf 900819986669961270) (lf 1204357) (lf 1204357)) (node (lf 11678343306) (lf 936853188446388286) (lf 11678343306) (lf 11678343306)) (lf 1777753) (lf 3391803)) (node (node (lf 1187979) (lf 1116998269160849472) (lf 1187979) (lf 1187979)) (lf 135802102669479) (lf 69825364418639) (lf 3424627)) (node (node (lf 117659959230615) (lf 136354072559706) (lf 117659959230615) (lf 117659959230615)) (lf 15235326147) (lf 13503516619794991923246) (lf 7114227723)) (node (node (lf 10625612834976808763408) (lf 6051207673089068548108) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 5436465227) (lf 3293449) (lf 100059450884140))) (node (node (node (lf 2483134469) (lf 100064014663734) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 7674755369545411149892) (lf 7449468967) (lf 7449468967)) (lf 66526426865689) (lf 3260741)) (node (node (lf 5436088337) (lf 123158724870216) (lf 5436088337) (lf 5436088337)) (lf 136902151184567) (lf 6510288977) (lf 3506559)) (node (node (lf 88520954929289) (lf 15436071014) (lf 88520954929289) (lf 88520954929289)) (lf 15503909065) (lf 1859795) (lf 123154631475296)) (node (node (lf 2885984291) (lf 972878684514615316) (lf 2885984291) (lf 2885984291)) (lf 1712209) (lf 3277077) (lf 981902372551442476))) (node (node (node (lf 9739988966106397196292) (lf 6711574586) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3959857203) (lf 136904298930329) (lf 3539285)) (node (node (lf 12013707411) (lf 14630469716) (lf 12013707411) (lf 12013707411)) (lf 1414164371814563866) (lf 15504007331) (lf 119852807585799)) (node (node (lf 7969822186296669536392) (lf 828753600028393480) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 5973352521) (lf 16712130775) (lf 819738703521300504)) (node (node (lf 10773132750418740527108) (lf 8781650060673777647638) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5839151171) (lf 3195173) (lf 109963242962996))) (node (node (node (lf 1155211) (lf 109964048269376) (lf 1155211) (lf 1155211)) (lf 99517816152213) (lf 122060489244874) (lf 3457381)) (node (node (lf 810731505810817156) (lf 8486511197877514797142) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819284142) (lf 8121016393) (lf 6711361547)) (node (node (lf 10335977612) (lf 8191291192222633558024) (lf 10335977612) (lf 10335977612)) (lf 12175328513094792527882) (lf 1720444884563640414) (lf 1116976278525345816)) (node (node (lf 12416508069) (lf 101166210220070) (lf 12416508069) (lf 12416508069)) (lf 48934106587159) (lf 3178801) (lf 12080627764))))) (node (node (node (node (node (lf 155653) (lf 100062269489206) (lf 155653) (lf 155653)) (node (lf 12349391012) (lf 972878685722574886) (lf 12349391012) (lf 12349391012)) (lf 12618104419557713788950) (lf 3375413)) (node (node (lf 9887652990688889487364) (lf 117660629778496) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 101167217803412) (lf 745557) (lf 3391851)) (node (node (lf 84022336846697872777953286) (lf 126458199326806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115691389089) (lf 61030076604459) (lf 1008911876090232839)) (node (node (lf 6375612447) (lf 6124985642184786214924) (lf 6375612447) (lf 6375612447)) (lf 1712331) (lf 3227907) (lf 981868288362102808))) (node (node (node (lf 1597579) (lf 900819989488533558) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 936856486981271620) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348809) (lf 3277119)) (node (node (lf 1695919) (lf 109958277005384) (lf 1695919) (lf 1695919)) (lf 135802505322647) (lf 123710025162959) (lf 3424633)) (node (node (lf 48929945346069) (lf 15033253984) (lf 48929945346069) (lf 48929945346069)) (lf 15235375299) (lf 16040706222) (lf 136348770959444)) (node (node (lf 12953329817) (lf 7010528436916257636364) (lf 12953329817) (lf 12953329817)) (lf 7449862223) (lf 3260685) (lf 100064014286892))) (node (node (node (lf 10000343173) (lf 12214845494) (lf 10000343173) (lf 10000343173)) (lf 12819226791) (lf 103972048106303450790821912) (lf 3260747)) (node (node (lf 14026940553) (lf 109959619313736) (lf 14026940553) (lf 14026940553)) (lf 106115288703129) (lf 123709622460577) (lf 864774695634010119)) (node (node (lf 119309428007063) (lf 6051162634893771505672) (lf 119309428007063) (lf 119309428007063)) (lf 126457663258818) (lf 8523817079) (lf 136347495776267)) (node (node (lf 12013838499) (lf 738672805482364950) (lf 12013838499) (lf 12013838499)) (lf 1513262256791027728) (lf 3293463) (lf 15435874348))) (node (node (node (lf 10268778629) (lf 117656200593466) (lf 10268778629) (lf 10268778629)) (lf 12148170899) (lf 1117012018962432152) (lf 3277145)) (node (node (lf 12013756563) (lf 819284) (lf 12013756563) (lf 12013756563)) (lf 35738356211743) (lf 1892455) (lf 100061195714571)) (node (node (lf 10404368998033136959498) (lf 936849886690279432) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 14564270277) (lf 1117028512710705334) (lf 864774699795087384)) (node (node (lf 1368103) (lf 7674728324857902694426) (lf 1368103) (lf 1368103)) (lf 14698569875) (lf 3260711) (lf 98964502904884)))) (node (node (node (node (lf 548871) (lf 7379562420672666271798) (lf 548871) (lf 548871)) (node (lf 58827831877675) (lf 855777391849898026) (lf 58827831877675) (lf 58827831877675)) (lf 14564384919) (lf 3506485)) (node (node (lf 139271) (lf 12885721152) (lf 139271) (lf 139271)) (lf 11437512784544503578646) (lf 53332690034775) (lf 3260783)) (node (node (lf 84023517546408279781031942) (lf 136353804124246) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106115624272032) (lf 1957999) (lf 963880277192015879)) (node (node (lf 4228112407) (lf 7010429357724455305228) (lf 4228112407) (lf 4228112407)) (lf 1663117) (lf 3449251) (lf 10201366552))) (node (node (node (lf 873787397950750852) (lf 117659958689846) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719399) (lf 999913478834339920) (lf 3288719399) (lf 3288719399)) (lf 48934106505241) (lf 3408193)) (node (node (lf 2214731789) (lf 8265105225299742343240) (lf 2214731789) (lf 2214731789)) (lf 9076626847213796245654) (lf 123160269340878) (lf 3219847)) (node (node (lf 18143619751945) (lf 1117015861346893920) (lf 18143619751945) (lf 18143619751945)) (lf 11953940559313576148996) (lf 811091) (lf 117657073336406)) (node (node (lf 15101075617) (lf 828744804740546580) (lf 15101075617) (lf 15101075617)) (lf 16040730831) (lf 3211535) (lf 12885426220))) (node (node (node (lf 11074183301) (lf 963875879145439290) (lf 11074183301) (lf 11074183301)) (lf 35737416622125) (lf 136904298930391) (lf 3244369)) (node (node (lf 1543675923) (lf 136352864600136) (lf 1543675923) (lf 1543675923)) (lf 136901614280857) (lf 123709957996704) (lf 83569997447179)) (node (node (lf 101715631349897) (lf 7010429355525432049672) (lf 101715631349897) (lf 101715631349897)) (lf 1646665) (lf 8523800679) (lf 981868287690637336)) (node (node (lf 15235080355) (lf 7010528442413815775254) (lf 15235080355) (lf 15235080355)) (lf 14027399313) (lf 3244315) (lf 100067638165556))) (node (node (node (lf 13490069641) (lf 8456536122) (lf 13490069641) (lf 13490069641)) (lf 1482805) (lf 6376087579) (lf 3211615)) (node (node (lf 29138736029715) (lf 136347495776340) (lf 29138736029715) (lf 29138736029715)) (lf 96111964126363120197550110) (lf 15504007335) (lf 12214951990)) (node (node (lf 10805797013) (lf 7969849198544423469064) (lf 10805797013) (lf 10805797013)) (lf 14564270217) (lf 136905775325369) (lf 900803495069286424)) (node (node (lf 10847144912193109417990) (lf 7231979448788838760480) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5973385285) (lf 3195179) (lf 119858847760436)))) (node (node (node (node (lf 548883) (lf 8486367065097252634678) (lf 548883) (lf 548883)) (node (lf 90068884532267569981440010) (lf 114361557975088) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14967038103) (lf 3424567)) (node (node (lf 647199) (lf 1116998268758081600) (lf 647199) (lf 647199)) (lf 105015777091751) (lf 52232909938767) (lf 3482023)) (node (node (lf 100065759912082) (lf 9150593986731289870426) (lf 100065759912082) (lf 100065759912082)) (lf 1614019) (lf 69826438291535) (lf 119856096297044)) (node (node (lf 35736342749209) (lf 7969660049559096819724) (lf 35736342749209) (lf 35736342749209)) (lf 1613965) (lf 3211529) (lf 10201579544))) (node (node (node (lf 2483101701) (lf 119858981978166) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 7969930293024530235454) (lf 4228243499) (lf 4228243499)) (lf 53332287332377) (lf 3178821)) (node (node (lf 3288473609) (lf 119860189937736) (lf 3288473609) (lf 3288473609)) (lf 12416639157) (lf 53332690018385) (lf 3408255)) (node (node (lf 88520954929301) (lf 1032292) (lf 88520954929301) (lf 88520954929301)) (lf 14430052547) (lf 2023651) (lf 15033171975)) (node (node (lf 1008911880453030032) (lf 765693303735009300) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 1827023) (lf 3326223) (lf 119852807913516))) (node (node (node (lf 188423) (lf 1116998268757737530) (lf 188423) (lf 188423)) (lf 11215908654132681342992) (lf 136903762043033) (lf 3391829)) (node (node (lf 5570224147) (lf 117654858416212) (lf 5570224147) (lf 5570224147)) (lf 34638576050203) (lf 7181475939) (lf 98959536521227)) (node (node (lf 6789122479188201341064) (lf 7674539163777948139528) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 5973286981) (lf 7986798647) (lf 819738698957897752)) (node (node (lf 55528894275619) (lf 972878684648833046) (lf 55528894275619) (lf 55528894275619)) (lf 1728595) (lf 3211553) (lf 98964502691892))) (node (node (node (lf 221195) (lf 1032250) (lf 221195) (lf 221195)) (lf 169328347742228) (lf 122610245066955) (lf 3514795)) (node (node (lf 12147925139) (lf 981902373222563926) (lf 12147925139) (lf 12147925139)) (lf 12886466742) (lf 1108016365720846502) (lf 5637619723)) (node (node (lf 87971266199692) (lf 8191237149027105013768) (lf 87971266199692) (lf 87971266199692)) (lf 1663051) (lf 136905708208312) (lf 1008889885857841176)) (node (node (lf 15503646887) (lf 7231979450987862016036) (lf 15503646887) (lf 15503646887)) (lf 12544182333624451366932) (lf 3440941) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 7896107283534492270646) (lf 1335429) (lf 1335429)) (node (lf 11476942986) (lf 972881985465417790) (lf 11476942986) (lf 11476942986)) (lf 53332287348821) (lf 3440955)) (node (node (lf 1433745) (lf 963880277192114248) (lf 1433745) (lf 1433745)) (lf 135802102669463) (lf 69825364418591) (lf 3539315)) (node (node (lf 117659959222418) (lf 14630764634) (lf 117659959222418) (lf 117659959222418)) (lf 1663171) (lf 13503584176538449985582) (lf 688135)) (node (node (lf 10625756950164884619280) (lf 6272568601973985820684) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 6376005711) (lf 3326217) (lf 864791188308672556))) (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 7969930296323065118788) (lf 7449600047) (lf 7449600047)) (lf 66526963769417) (lf 3342661)) (node (node (lf 5436219409) (lf 9150593976835685220424) (lf 5436219409) (lf 5436219409)) (lf 12416639129) (lf 53332287299617) (lf 3539327)) (node (node (lf 101715631349911) (lf 1117019159881777254) (lf 101715631349911) (lf 101715631349911)) (lf 15503843523) (lf 1859763) (lf 819211)) (node (node (lf 2886000675) (lf 7231979442191768993812) (lf 2886000675) (lf 2886000675)) (lf 12396644407632502259728) (lf 3162391) (lf 14362001452))) (node (node (node (lf 79791760533807327459983364) (lf 688186) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3959873587) (lf 136903761928345) (lf 3359063)) (node (node (lf 14161191059) (lf 1117012562409111636) (lf 14161191059) (lf 14161191059)) (lf 1414162721943142426) (lf 126459072495778) (lf 136347495268363)) (node (node (lf 7969822190145161576584) (lf 765686706665242632) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 48933703852041) (lf 16712130743) (lf 864774695634288664)) (node (node (lf 10773348923200854310916) (lf 828753601236353050) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14698602707) (lf 3227941) (lf 900818889976905780))) (node (node (node (lf 1269899) (lf 900825487046672448) (lf 1269899) (lf 1269899)) (lf 101716973625493) (lf 122060489244826) (lf 3539301)) (node (node (lf 1237015) (lf 123159664394326) (lf 1237015) (lf 1237015)) (lf 1581121) (lf 8121000009) (lf 136347495383051)) (node (node (lf 10738630796) (lf 5534689831825006821388) (lf 10738630796) (lf 10738630796)) (lf 12175328519692063694858) (lf 1720444884563640382) (lf 8265105198911463276568)) (node (node (lf 11208532105) (lf 855785095410728998) (lf 11208532105) (lf 11208532105)) (lf 52232775720983) (lf 3211569) (lf 900819985864540214))))) (node (node (node (node (node (lf 286725) (lf 1035927976698921014) (lf 286725) (lf 286725)) (node (lf 11141415048) (lf 999900283486847014) (lf 11141415048) (lf 11141415048)) (lf 14564384979) (lf 3391797)) (node (node (lf 1206973497100812292) (lf 963875881829974080) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 1499191) (lf 794709) (lf 3457387)) (node (node (lf 84023517438318590189256710) (lf 9150621006130030886998) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12953567416) (lf 1630363545429098570) (lf 12886040640)) (node (node (lf 2080595991) (lf 6272559594774731063308) (lf 2080595991) (lf 2080595991)) (lf 14027415693) (lf 3285391) (lf 981868288764755992))) (node (node (node (lf 1335443) (lf 12214501430) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 999906881764573252) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 66526963769431) (lf 3309887)) (node (node (lf 113261375783050) (lf 13422461000) (lf 113261375783050) (lf 113261375783050)) (lf 7010591510958326464662) (lf 1008928926708973774) (lf 3449251)) (node (node (lf 18143619768329) (lf 1117015860944126048) (lf 18143619768329) (lf 18143619768329)) (lf 1613893) (lf 131407076245678) (lf 1008923973604081750)) (node (node (lf 15100813465) (lf 855760899175481356) (lf 15100813465) (lf 15100813465)) (lf 14027448523) (lf 3293453) (lf 105557411708972))) (node (node (node (lf 11074084997) (lf 1116992771602710582) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 103972048137830297584074776) (lf 3342667)) (node (node (lf 14027071633) (lf 126457259802696) (lf 14027071633) (lf 14027071633)) (lf 136902151184565) (lf 123709958062288) (lf 83568521052171)) (node (node (lf 88520954912905) (lf 6272523563778688778248) (lf 88520954912905) (lf 88520954912905)) (lf 126458200129730) (lf 8121147495) (lf 16643981323)) (node (node (lf 15235063971) (lf 7010501420816051503126) (lf 15235063971) (lf 15235063971)) (lf 14027448521) (lf 3326231) (lf 16643981356))) (node (node (node (lf 110511187370117) (lf 15033172026) (lf 110511187370117) (lf 110511187370117)) (lf 12282388643) (lf 1117015867454455960) (lf 3342681)) (node (node (lf 14161240211) (lf 8456536148) (lf 14161240211) (lf 14161240211)) (lf 69823350956087) (lf 7449927719) (lf 100064886947894)) (node (node (lf 85232590957989897410068490) (lf 972878683709308936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 13490495625) (lf 2039929) (lf 900803493995544600)) (node (node (lf 56628540203047) (lf 828753601639006240) (lf 56628540203047) (lf 56628540203047)) (lf 5973385299) (lf 3309863) (lf 8486466143189543338036)))) (node (node (node (node (lf 155659) (lf 864791189650931766) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 7231979454286396899370) (lf 58827831894059) (lf 58827831894059)) (lf 14967038163) (lf 3522869)) (node (node (lf 253969) (lf 105561572802624) (lf 253969) (lf 253969)) (lf 11437512780695877238806) (lf 69825498701915) (lf 3285391)) (node (node (lf 118207768879251) (lf 14362329174) (lf 118207768879251) (lf 118207768879251)) (lf 12953518240) (lf 69826438324327) (lf 1008916274136809479)) (node (node (lf 6375596055) (lf 7231790286609372577804) (lf 6375596055) (lf 6375596055)) (lf 1712325) (lf 3547567) (lf 126454038577176))) (node (node (node (lf 1089541) (lf 9150548930943806783542) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 1071975470918910040) (lf 4228259887) (lf 4228259887)) (lf 66526426882073) (lf 3440961)) (node (node (lf 3288473613) (lf 963880278534307912) (lf 3288473613) (lf 3288473613)) (lf 9076653869361651826838) (lf 122610177982670) (lf 3416479)) (node (node (lf 48930482233365) (lf 15435874404) (lf 48930482233365) (lf 48930482233365)) (lf 13490495683) (lf 811059) (lf 1008926172627337306)) (node (node (lf 123705863905425) (lf 6272631656766815633428) (lf 123705863905425) (lf 123705863905425)) (lf 1695947) (lf 3244303) (lf 1116998268757737516))) (node (node (node (lf 13221666949) (lf 105559827677242) (lf 13221666949) (lf 13221666949)) (lf 35737416605713) (lf 123709622509721) (lf 3260753)) (node (node (lf 1812111379) (lf 13422805064) (lf 1812111379) (lf 1812111379)) (lf 12953526425) (lf 123709555343520) (lf 10201686040)) (node (node (lf 119307817394313) (lf 828744803935240200) (lf 119307817394313) (lf 119307817394313)) (lf 48933703852101) (lf 8523800663) (lf 10200907800)) (node (node (lf 12013887651) (lf 8191120063133374562326) (lf 12013887651) (lf 12013887651)) (lf 15101206673) (lf 3277083) (lf 819754096684089396))) (node (node (node (lf 13490135177) (lf 15435874362) (lf 13490135177) (lf 13490135177)) (lf 169328347856932) (lf 6107586635) (lf 3277151)) (node (node (lf 29138736029701) (lf 16643981396) (lf 29138736029701) (lf 29138736029701)) (lf 96114251522628260181950494) (lf 16577847527) (lf 1116992771199516683)) (node (node (lf 10805797005) (lf 7453367386077380771848) (lf 10805797005) (lf 10805797005)) (lf 114912455598217) (lf 16712122584) (lf 109961363914776)) (node (node (lf 88859811120685952352403462) (lf 828753601907441700) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5973385237) (lf 3244331) (lf 123157382692916)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105565330604086) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 118759604551728) (lf 95668988559498) (lf 95668988559498)) (lf 16577650839) (lf 3522871)) (node (node (lf 647215) (lf 136352327729216) (lf 647215) (lf 647215)) (lf 105015777091735) (lf 69825364451415) (lf 3359091)) (node (node (lf 117657945956498) (lf 14630551642) (lf 117657945956498) (lf 117657945956498)) (lf 13624713411) (lf 69826438291503) (lf 123154631229524)) (node (node (lf 35736342700049) (lf 8191020978444014092300) (lf 35736342700049) (lf 35736342700049)) (lf 114362766885004) (lf 3227913) (lf 12080021548))) (node (node (node (lf 4630585349) (lf 123157516910646) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 8191327250706466537534) (lf 7449468971) (lf 7449468971)) (lf 66526426865737) (lf 3195205)) (node (node (lf 5435957257) (lf 9150566955237920948296) (lf 5435957257) (lf 5435957257)) (lf 101717107974297) (lf 53332690018337) (lf 3441023)) (node (node (lf 84122774184073) (lf 15435907174) (lf 84122774184073) (lf 84122774184073)) (lf 15503794371) (lf 2023635) (lf 15033524320)) (node (node (lf 1335331) (lf 855785094202769428) (lf 1335331) (lf 1335331)) (lf 1958095) (lf 3195157) (lf 688172))) (node (node (node (lf 319495) (lf 13422362682) (lf 319495) (lf 319495)) (lf 1369129474381430800) (lf 136904298930377) (lf 3473749)) (node (node (lf 10134659219) (lf 14362001492) (lf 10134659219) (lf 10134659219)) (lf 1414164371814629418) (lf 7181492323) (lf 3892674571)) (node (node (lf 7969714099905612644488) (lf 6272631650169745866760) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 48933166948361) (lf 7986667575) (lf 7084369463003828371480)) (node (node (lf 55528894341157) (lf 7969849206241004863510) (lf 55528894341157) (lf 55528894341157)) (lf 5839167571) (lf 3244321) (lf 105565196386356))) (node (node (node (lf 352267) (lf 136347898544186) (lf 352267) (lf 352267)) (lf 101716973740197) (lf 122610245066907) (lf 3391845)) (node (node (lf 12147957909) (lf 119861129461846) (lf 12147957909) (lf 12147957909)) (lf 12886466734) (lf 8121016421) (lf 9328820282)) (node (node (lf 10738679956) (lf 7674755336560062316552) (lf 10738679956) (lf 10738679956)) (lf 58829979639883) (lf 16711876792) (lf 83569595285528)) (node (node (lf 127005875364007) (lf 7969849213937586257956) (lf 127005875364007) (lf 127005875364007)) (lf 1761367) (lf 3457325) (lf 12080463924)))) (node (node (node (node (lf 1597573) (lf 8043681236124437119030) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 999903583229689918) (lf 26941055131685) (lf 26941055131685)) (lf 48934106603593) (lf 3473723)) (node (node (lf 1695889) (lf 981894675970031688) (lf 1695889) (lf 1695889)) (lf 105015642841255) (lf 105784551419033653416149022) (lf 3252619)) (node (node (lf 1253401) (lf 1117012562812010586) (lf 1253401) (lf 1253401)) (lf 1728707) (lf 13503584176538181550126) (lf 688139)) (node (node (lf 10625756967207516225552) (lf 675616913140924428) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 7449747535) (lf 3178765) (lf 981884780365135916))) (node (node (node (lf 4630683653) (lf 1035927978309894198) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 8191291225207982391364) (lf 11745452199) (lf 11745452199)) (lf 53332287234073) (lf 3162443)) (node (node (lf 9731940489) (lf 1035937872303915080) (lf 9731940489) (lf 9731940489)) (lf 16711622839) (lf 123710025179345) (lf 83565836697611)) (node (node (lf 119307817394327) (lf 16643981418) (lf 119307817394327) (lf 119307817394327)) (lf 15503909059) (lf 1728691) (lf 15435874311)) (node (node (lf 6644097059) (lf 7674701299961603538964) (lf 6644097059) (lf 6644097059)) (lf 1513254010252492816) (lf 3211543) (lf 1117010363385823276))) (node (node (node (lf 9740205138888510980100) (lf 136347495596090) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3959840787) (lf 1117015867454570696) (lf 3408215)) (node (node (lf 10403111059) (lf 123152416637012) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 6778806309) (lf 98961684070411)) (node (node (lf 7969822190145161560200) (lf 7010528434717234380808) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 5436416009) (lf 16577781975) (lf 10201022488)) (node (node (lf 12148056227) (lf 882806692369694746) (lf 12148056227) (lf 12148056227)) (lf 14430134467) (lf 3162407) (lf 963869282075836468))) (node (node (node (lf 1400971) (lf 12885590080) (lf 1400971) (lf 1400971)) (lf 101167217918116) (lf 122060489179290) (lf 3309929)) (node (node (lf 30238650343447) (lf 9150593984532266614870) (lf 30238650343447) (lf 30238650343447)) (lf 35738356162593) (lf 197920146899044) (lf 9329164346)) (node (node (lf 2214846491) (lf 5682263784414951669772) (lf 2214846491) (lf 2214846491)) (lf 14698504387) (lf 1720444884563509310) (lf 8486466127796380549144)) (node (node (lf 12416508041) (lf 882806693175001126) (lf 12416508041) (lf 12416508041)) (lf 52232641470487) (lf 3244337) (lf 100061195747382))))))
set_option maxRecDepth 524288 in
private def p20198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc10a468b827a2d22343c6a70d35198635386608c2b1a9c30a46798d4e19e200bc69f002d177634f85dc8b731a7c2dc46758d562c7231fc6ab0d1518ce355863e8c6318cc31846218c661882307c6330c1d17e631985f88cb319d432c46838d2a1a1a33dc6950cf5161635985848d031acc34146298c521a4a33fc6290d0119ce31486728ccf18a433346538c52194a31ec6290c7919c633886908cdf19c433f46698d1e19ba332c68f0cc9176634785d88c6f1ab431b45db8d5a176a299c69d0a65161634b8532891319a424440178b0a005a584c0b300a62c225a0c05716812a0e03f8a82842f01fc10b4a57818a295a532c0c714c9086603f8218843701fc10d421d80fe0872537c31d14dd29a60248a688bd717ac1094b51826606725a7c13d02292c26584805a958704d45614063897a0d7403145f78d2a17da5a6c13b02292b96228855b0add1abe11786ae959f050408a46af81720bfc12845ed959e17b224cc4e50691125624a8ae7021a12642e2862705dd125624b84950d5e0bba555c4c507a5189e33886268c8f18a432345c98d56172253ccaab041a29e2564c073015e089401d80848b5702e403c8ae5097a2b242d54b4b819a04840824b498532045252dc315066116c60248a5a83d7015c0f540998b620262572c39b15c92d1e22c84ce8b771a3c2dd419b85fe066a590c099164216aa5a2c24915dd2d0e1db80a695972b2c04c4b4184662aaa320c6ad0c812cfe09f8b3d881a045a59dc053013216ac355859300be001c5574b398756029a566c099159a041a1c0c08107012cde32483bc966b0d4c1de406380c62cce57581a0965b062403a8b2c966312c41e14b2f8512179a596c0d305122b9a595c28705f502260188088961b014c58645b58b6a0262594c57905dd2c9e04c85ab0d56164c02f4b2580a6049c0834b2389722982590c6ab0c920efa58fc5970c992bf60938afc963b16ac04c4b0d800e017a554c0991552095a557caaf03d51abe58680988d331abc34c85329627014c5894b1b8b2e17fa58cc31506852c5e0598b1580a6018a589c03500b52c4609380b3045a179a587c053006e0d6402e4ad185fe095a560c4b90785179e0298ad10ce2179c0f48013000e2b02568c0530b3617145684acb959607b2586c5b10c4b1a3c3124ac581322b140d045f18ce217c2585c40b022d18e634f86388b5b16b404c458385aa02642c1816294c302641e18a610b552c26575819a960f014c055808500ba2c162cb85a284230b541084b0380ee0842580c2e306012bfe0c7818d15420b6435a861b8d5e186a57ec053016606040cd81050b82175a57dc6530c5216a257cc5f10ce2169a35dc6a50c5d162e2c586528bdf17042f746a58d4e1a922d9c5b30131198e33186750d751956357865495ef04841384a7784b609c22f5c5eb14ee094254dca9b04dd2bd62a784910afd2bce12d826e95e3097417582d88d631acc3588aa095df0eb40534aed852e0452571c25b15c5178e34f85e295d7175c2cbc69f0b2d2ba6093819a95cf015404c8acd02192b9605e809895c709bc0e682d88c331acc30c4ae186ce01c256fc5ed159e094a0a3c045028d168635685a095bb0bf412b4adb8d5a17b2565cacb0bc52b660d6830e95ab015c56a458b8132162c2da45af8b5e026256bc58904a52b560de81ea95a708344374581813216ac2c085fb04a52b4602d800502092b3e35685fc874f02041d380a68c03180404c45c18d3e1702566c5c115971a7c2d746018b6229cc08245898b1218022dec6ab0b792af602d8aa781322a9c2c945cf8d1e173a53cca7904a1177e55e85de8c8b1aac2ef45cb8d5a172a2c3c0990b07172c35685ac801b05942e585cf0b06161c2d68645013200341bc4ac98b022b1e2e9819c958b2a9c2e94ac381ae04522e1c5c30d1e1792560c10500b62afe2de8abd8d56164a2dbc5d50d5a16da55dc3a9014d2ae603d8ab780fa05e255ac5890bcd2ace0d684cc95631ad4342c6af0d092abe2f380990b1216ca556c30505e905ae03e816a955706f40f4416b81be05aa554c5fb154f1aac2d54a8f813a0bea30bc07d02d5163e2c78616839b2a3c30c41cb839607342a04aa5952616462c886b0954704441564aa18a8a15fa54fc25b153b15ac1388a9b8d46181e35786068b231644350856a953309841404a978a8a15aa54ac1c700592a4e2a8857e8c570c0c14686118c56182635986108b1b1824181858d0c5d2a463588a8f8d661812546c25904e12a2e080828c8d371a6c2994a8981ce03942a04a878b1a1854146465d8d661972542c6a70c11085e1208216950708fc10c4a818aa20b9c1454a7f882a103c0744a7d81020ebc18e838094f7094c53cc5df14ef1aac2fd4a75868a157c1a141478186051c0384a738d1e170a538c0a30059071e0e281c70a8129be1d7834294db0ee40534a6b8ab215d2534c0c3029e0dc4038466b8d5619aa533c4570aed29962618a6387560f4a530c6ab0c91297e1d48363062a0d1252bc3a914ad12ae26183ab095529761d4836b0689296e062836f00e129661d4836b0685295e1b583d28cef1abc33b4a5589e2290a529c0dd01ce05da528c57d149f1a84526c6b30d61292e2a4842f0ad5292652488e1084223f2524c4270866235a523c54b0ad5291612e82e105ad290e0e4823f03f1) (ReplayFast.packedGroup 6 0x60c1764c4f845a1ab2315c187031218aa624c40d0286045a600c1b9047607aa5aac3bd15f32d543264a71808602fc038464387360de419586390c851746538834484230edc1a2416385aa08841088163000a004c57c42118ba2173c2f885a50422001c0424bd988e6059a594c191047a2ca257cc22b15f1287e0c380d30219278e02a818f0b65273e1ef8739864a150209ac135022d19ee11981ee8cb7038c208811c8caf0634086452f8a0a06f40f585e90c52146a296c5630a81138e194852f07ea14b429884e3188a09c2297c6570cb619ec307852e8e5f0adc54c472787ba2f6c23d4725859201bc0ad46f985ce0c0a37bc9f914021414504467d97b219f2373c6e70dee310437c45df8bbe017a37bc4870ded1c5e32e84028dcf31043734715810201ec012801906620e5a389c739090e1c92373c6e718721c4c62487168e271b9c61c848709061c52373c6e70e4e121c38946e78dce122c3978733810201f423f46e78dce0fdc6008c2d0146028417d84ad06120694399473b8ab215c2399c07f00fa278c50f82eb05aa1b4c08089ce8e5f1cec39784910e651cee24684970e751b9e62086e6989b11346154c4b80de0572624c4850e5d311e21d80f11539311633d860a988701ec03e817a988301ec03e8c408dd3028c040807d187212b423f46e78dd2121c37349f38746147c33885b2934f088c10f89a69343268411089f2988306b40bc4a8b8aae2a2a600c07b0042006403e82cf0586300261ec54b187930fe30d8612950f2a1c35b4c3b98760a3261ec28d0ad630ee2c786a89873020403e8c3787ba120261ac54b04ba09c4560828c986701ec03e81a702f130c61e584ce985f152c12e82e10c5530b603d807d15722b0c0bd4c2b8ab615ca614c6870d6d074655f8104839f073c0e88540984f01dc11585b2984b13042564c2381a62b32610cbdd0701307e03c83a10ce9307611c81910b5d306e25a84a0983315342be4c17876e0d2260ac04700e1304e27e88c6982313ec27b88c0981f121448d46b18d621a8245bc485116d303626a84e2978b2f145234bff8ab62ffa605c995025625f2604c0c70182264a603c50504252be6110808515f22c0a602c4f103f1300e2d28086980303ec0bd4bff889a15ba5b0c03f16c12ff6282851c97f701fc12080a697f30334069897e97ef0a1c5564bf581ca185a179c30505e52fce04e82f2959b01545664bf180a200b25f7c0c3029e01c25f6c4d90ac215022f6c22b04a217b45814beb81be04725f4c40917cf0ed41a44bdb875e2f6a5f2c24105e52a961758aa4859b0b341404be388b6132a5f0c2d10aed2f7e07b828097bb0f7423e4bdb863a0d12297c2730a5e138a5ecc60f04dd2f5e0c984ca85b70b8c16d4529848e14a25eac06f02bd2f4e12c82e705192f460d384c8979f18745428a76979b122c23e4bcb835a0c225e4c24105ed2f1e351856a978b1aec1814bc38356029a2fcc5f9044d2f0612d82dc977f070c10c4bbd80f201dc5dd46a58d4a15aa5ddc4d50a152ee612082fa976f01e41d18674976b01ec06080a697670c541b2834288ef0ed420784770356129a5d8c0c716710bb611782ff05d92ebe01b80b506b2017a5a6c0df1699149604f809d0a492eb617f818316112eae08b82bd02392ea60c6828902092e9e1ee84a308f52dde18a841516ed084e10f81bb04250eae1d584ac974b00d402f4ba389d613bc2a04ba188d212ba5cfc0d7082a045a190c321063e15025cec35f00bd160e03b82350b05177e2ef81ea97370da41a44b99850e04522f7c5ef04292e5e130827e972b0db40384b93873a19d25c8c03106a62abc02e4b8f8a66163c1464b59846606f403b80570b5e178c5ac4b8d89ca0d125c5c11700520d0a5c4c19d170f021c2d085d4970b0c6c1984b83845a139c28d4a6d849229b25c0c3b5082a0d225bfc5b90b452df62e181ec96f72c7c1de4b7981ae2cf2575c35d097a2c54575819c96ef0ed41a14b118b2e16e42e08b1100b92dd6557805a96e7096c16b4b7195e6073416b4b6f87520d0a5b6c26f0c0e18b41804b6b897a06725b4cb5303d52d9e24084ae96cb027417b4a7b845a139c53d81ea958f19d45634b6381ea077c0164b6187e203ca5afc2cf05f1102e205811a96bb0bf417a4b5b862a0d2a5acc1e916af0a1c17941c7838e078a5aac59700bd2d4e1fb84e506952d2e124852695bf09245a1421384562b7c1094b35804e038414081e2965b09240534b2585fa0bca58ec361162917ae03b821f037617aa588c0f3083e041a583c63106050c6e18d83190a812bfe0c5867495a3092417c4acb85162b063048604955f1654157c5a1010d0a9e1538539055d29e61a68342892b064424a46b380ae29e2006c0790019018e02980628bd708ac2f546ad80ae2aba355c05715951a9e0c38afe842301dc108469f816e2cd234ec39d15811a6e1178ad08d2f08e4596469580e62c1a349c18116951a460c08b248d1f0604588408980e6022202fc05300bd016e029805a80c3014c030405d80a601720b1c07502c507a602b81e8842701dc109416580ea05920b3c07502cd0216039808486f701e41bd41ef80ae07ba0f6c05703d9043602a810c820f0154083410980aa0422085c0550215041602a810486f301e41bc437d80f20df2043c073010d022e039808a842b)) (q (ReplayFast.packedGroup 6 0x327a696c1c3043934ae06f8114862f0c5c0164d29820e003c33a4d27819a041a692c117055916362c6826e9a47186c34c847105b1241e2a98906915b22b42404bd3876a0d1243bc55117a5211e43b82e1108d348617183029a3f0f840744ac18e722b045e94c3b8a8a30ec54b4c4b841a312a471c56104ce1502405c80b11c5347617187fc9a370c5445049f7943227dc10f8a129a330ab468bc0e30a81338613382a898df03d401648a184c60994016426784ce09a4016476b8ed61d9c22088a08ed710ec219876a94a31514528452f847614ba2c8c5450b212bae02b8c6e91f304cc57548e390aa0bac40c48bd892223e2218c8bd086233844714a178c2e05ea4f5c5631545200617182e71001212e50e8a1705fe27aa3b0c2e10ec1203e42582eb101d202e17382e31015345630a86b681bb036c06e8540905f15144174d13813e06d20d1c1a3014d312e57982e303991f462a389088f971f2c17587d09167069c08882bd18951dc62178778883f1dc420f8439084622ca688c8ef0f26108c48648d5890a22d23b9c43708861dca457c8d5086e108445748d5914a10ac46a4d0f8abe13d23b8c8d90ef610b4454441f8ee2107c3c147a382021e8a686c5450a92243a685c5450a962112684cbeb02ed341e27b87f4920f15344834d05872a05ea681c315068d34061048c15040933fe27c893899fb04044ea42758a9209d267dccf304fd33e6173830099ef006407d8c4299eb1f1c0eb87f8905f153c2a8882e986315645a3c4570add2bd622b8c30879f0f2c5a343c9879e0f2405344db8abe150426cc4d909b5198e0eb82748807198c20146b18a8a1ac2352caf50d4a1ada33ec67d181933ce0ef81e1005933c61ef8bec8c6718cc2cf4bc782e20e5a33bc1e105050fb62a58bc684eb19dc1f683ef04e91df621d84210ef933be1268ced813219a424f4ceb99d6244a271c0f109c533ae24288e0995b32b44954ce9998a1eda673c25901e209c22bac2d10e750b06160857088a311442ba4ce5859615d247bc2d30ae9123e247849111ed1ae664d8a910e71142635c84d50a1117d60eb85f5044d333e48b848511c9120e2438482879b121c66743c7878e0f32671c32106952946528856a99c310fc4544cdf85922f7a66ec2c517bd336e2b885770ab6118266cc04b02f5335e169857099ab0afc2ba4cd387ba32ba668c2cf02bd32a602482068af7122c2bd48bd917a10c244fc433086e10ec3b544838906227a45ec435087222f2652c2590a960a2a218c78b0ee210c43bd48ad876212b2212c8ad194a32a42124ccf8906236a456ccd1115a333a668c8d111c610ac45048ad884210dc4564ccf917a107c47f442591b210944544ab9813606d455c4ccd81e616dc0ce4caf89ea0edc1a145f5995e17d2665c93109fa2322646c497091e23fa13ac27518192ac62b08c8c89bb143c26e8ab118312db61738b6c8af7143c2a6857a978f096434c8bc689c710e42714c4587ae16122aac2590aaa161213acc4504e9249e24389269993075c54dca9b148d19de2b586a30cee181c60683f304e9331e2ae82bf0ae133160eb873984b209ba283c3230e71137626b850f0a0d0c9619284dc960f2c1c35e4a9b84b22a6a65ac09d013e32d2632cc650ad51f6e27e87da9987040461e4cc18c3a1a962a286a4978b0b845e24cbf85ce2f1265ec029003e03ea1e6c3cd014d32ee0c9830299731544173857c996f0c941c041cd839a2dca65ac21900560e0245cc433086e22e2659c433086e22ea658c0c707a532be5428274918f143c4634cad8a1e248a655c50f11d132a6213843d1139319663286a2964302f45904bc19782073457946b18d6215aa35cc6830d7215f2653c06f02ad32962188433083a22ca651c4270ee5320e05b8b5482c708bc0b14aa58aa22a925b1c1e116c5160e0c4858295d702dc5754063816e018a59ac0d71669269e0568c828c870c4c32149a1934e2682650c0bd04ad307602b8c1c96a302cc5a84c1b873a306a49ec5491279324603d8c9097b3062c5ec4be3834e2f8a609c4f71825327e0588086972302c45c8469d81761a7234dc0b90d351a56018869498fb00e463e4c9d81be3122602c2471809326e1738a928d270154349408981560222397c0f70e5d326603a80771781325e1dc8c958486029a649c3b508122eca344c1d7044d17e65de81d70bf21a22357c21f0d5d19ee0de867a927b10841eb84048aa7154c2a4854f127922fe4618c11117d324605f8a6c991f170c0854c8d8a820c6c26dc4db0059322e18a8b6e95070724541432d80820d44270832c9913037c5764c87803e273c13080fa8a4707040fc45218a4202942914429884610a421788e2990b11f41c045918b2215ea641c039171132060c080b9159931fe1fb869088db11b40b24c7d815a021a63dc5b90b992dfe01c80ad16fd31e6144868e98ef164c02d4c758caa0fd22c5c58b078131ce1068a4498e315242b54c6f816a08b433a8acd0b26001402d4c6d837a1ab2635c4e718012b561198ad48bfb176c2fe4c69825206040d04c6784722cba632c60704e9318e0dc8c4e98c30b8c5504c23830e308a5bfc08716fe03ca62fc55d057615c25b6c25916d9317658d825298b718dc1954c5983de170c0864c57859603ea62ac2e715260c04629c6310d793146303827085db) (ReplayFast.packedGroup 6 0x139c5fd8987037a2b5453d8645043e164c4c18383131e2ebc4a1875b8402262a0d1c4e7012a264c1d78a7d0f3a26340d18bfb130e1d6c56a479d832206243b5c99708f225fa0d1c993075e139c04a822d03ca068c4bf817f030e062c4c0897d132e10543b5811b050e07b43adc75b0bd11dae061813d0411068e23c8997031e06144be8981013a05d40d18c891315196e4c984e5045a177c0ba805916760e7c1ce8999132e0dcc4c080c914da263463c897d082a196c53745df800600442ef437389ca0ed42788985045a05d43b58bb1014e264c061894306be1e944c883730f391e9603c839b1675196e19b833b02ea13ac272865b050e21443228593162a017c08f802f022e038c47143738676030c1da8c2507120dca3cec3b502ea1dac05380c3128613c44c2822d070229bc20a897d0eca302c2f3898d17ee262a3b5c4f1130a08b42728249048626344c38077037a2b5435685e90bc6194c2ff876b14ca264c1cd82531322262c10f838114de260c20a82010eca250a3b5c3b5069a0cec25684b109860f144c9465b823a196c0708ba28ecb25f46058b2e8ec307ec4c5475b8ca6350a3aac75513022d3c06f897f03121d5e556898c8eab05fc0c2897f132e1a3620a8bea887b08f41cf8343068a0fdc20a840d09ca265c4ca85790322147c60d86690d19076e0a0898a837706ec10f81db16062f3c650443188621dac44f8443087a1dd239bc81510e20b8441f47339076223c170886c8e631cc440982eb109d1cc617382e31009117640a82e708b9104e209879d0f4e0bac3d84413986e1e9417087aa881f103c20981ca8e5b1bc43b087648de31bc43ad472190161f42389c0b315d11c263848223043e267a384c99b04422712383c0b715f23542320c12702150dee6a885050c9619041bd46ff84762cea11bc23717f91bc63aa87568ddb031445c46e985ce3472369c82910c20b8444045d190ca20c4170888685831574160445d85c6201a00ec01d00560cc2155c1f5041106d607b8c4282eb05d4390848718661cda0bac1b500f601f422e8174836b06d439884850e4106d60108cf7036a1ba40d68733091630e40c982ab0ba21c2437f86f10da61cb40808c2e8ba31c1c376857598a6326a155c0a10dd206b417b807d0102120429f8537004230e408b82b50555117603d80250042006401189a501f506d64a48713003200940118021036a17440518ae5069506d62ac857108ba252404d80190aea156405180250686251c0da807b00fa05d40108c56928f11542b7445d8aea25244a389b100f6117404d81b5004a006401189a49363156467249478ab2251c22e88f6928f252404d807b0042006403e81b5128d256611182211361252605180250e922ffc1a18c310695251e07d8174928b251c4ac8945043e25224acc221044625626c4c21f131125764c184e1131d255e05082f68cdb19b43208378928f251c4ab822512b909ae015802904d52f562298bd49b0f030c60a4d8589ee1e3a6c1cabf0211360668387f09aff03340c781069afb06b42654d7b8b4231f22aac4d30aa9349e0c68d269af302dc54a4d7788761dba6bac43308761e22668c1a519a135ce47284f711d11efe05e87be85bb096c10682dc870310245374323864611d41c0454f81ba00b20cfc4b9033d09461288b128807153c201857e999b03340c08ccc9ae30bac12e82d69adf0e7c6a148af856a2e5a449c07f048622ba428c23903d92056449885105d620526b6c0ab00bd35ae12182189ad30ea41a446618c2a198414685310809314e62986f89acf034c0834d6581a6059258dc1cf0431094658d82509ac70d8c6454d618062017216cc25d05b12aa62c4869a8f7f08c455445ed8376087c2f645eb9312260c2f589868f471d443d187be9abf04844c5463d8c7a16a266ac55d19a92dae05d8b6a9abb037c08b4d5b808a03ea6acc0c30369355e1d7831d069514062738c010bd219fc280428f80aa015c1474d558b82005c1ed8d269aa7035c08c4c5181e2314262ec0b518ba017a54dc3d707da137c54d4d5187360efa6a7c05103c511462ad84509a9b07cc05346a5884e1a92614cc290afd352e24f81650b9619b26a4c45917a1351e1598a989a8b0acc5cb431780a20c5a560c55115812a1e2a88a871525350e05e83be964f014c5934d418066033c059816517ba017259cc0c5167134fe03f823f014d34f61b18b769a77033c0bf81649a730fc41954d319a6218b269bca050512287269ac0b500bd34ce2cc805c9a63186c650c25b05b110061eb8400991b04841814c2384b61612588c23119412bbe0908aee826b035c09a49f3824a2c4224ac05509291ace03c89f28c030154300462b82fe18aa107c20f0d652bbe0c08d26952b0d4c01b805c937717942cc805b000e07aa4b3c0751845237e0238a949173011403848af818e2bba452c8af094622e4452843d11bd058e4dd896702462752057c0af02c52f762e58594920f151448349158916132a3aac2e30ea922f602780fa913709a430b4847991a22f448a47d1908e226a2a9c5530fa126960be817901ea269216dc20d05b528362518bdc93e3087c18049a580fa00b24d0c9a1141a269411289f0862f020418b4c3785ce0b8c3cd43ab986e0eac23f47cf85c21f3a669c53719a534be6878a6e8a5b0f742964c9f807a))) (q (q (ReplayFast.packedGroup 6 0xe7c4cb8993078e29fc5b744f3902a038c070802703f213b627684f30a81252601080c51575230e11480270432261c115898887670ecc610487983221d5414b898c8fa31674329869e8cd3049c0c08005161118d61cf823d0b5d0cb61a684bd0ed60f12188c22d0082260405c83b70302015c1b685ab09ca0d145ed8be906220c544c88997131e307c31a832c8b5708b405c8181037207ac2f085e5156a18dc33485ab132e0e744f184b900f226445378a7d07ee11a424f45ab876e10246498343131e0c4419641db816604cc02e41bb8b560c7418a83970b56007c06280710376076c4be41bb8b560c544c78949132a0d541da8025018a029c114801f00e201044c080fd02b2080416782d312ba262443c88c311460bfc4c684210fa206ec4cc4949897e295a0ddc041130206040ff8201130a260c0dd8c6a8b570ed4020898117a60d0c1fb8409082a26544be85ab130a13c44cc817517e225244c980c51a9925261cf894897e308c44c44949830201543b584bd06b6227c1e145ab97ee25244c98041130204ec5e984e5076a0d0c1fb841512fa06045f8898d0ed6201c4b389870b5625fa5fbc949132601044c083b5068610544be818107ee2f4c2728097073e26645f8898d04922cac59c4bf18512323c4284949808226041da8343082a25f40c083f717a61394062894913321f444c681750512029c08582430b8a261c55a867a929301044c0897d030225225d8c01f00e12e0e09489948ed702dc05d876a96fb2afc58a4ae184761bfa314c35f0c511e9e05c80b50ed7260402089428cff08c412b4629873a2c9a2fec3a5073e0e8c4cb899313220da41c045db829a250a2d6c077130d11e60ba80a717f608a41228987130a262403b81bd08f207ac05a8c4f0bd21dac314835f1706264c28287a7132113fe1db834a808301040a6c1ff13150106020899306d60532020c67f09fe16b44c38985131202f43ad81bd0466263c4c1895d0082087c41485fd03b905364c284ff0b5a261c0de867f0186053460a80711306257400f802f0422139456a85e10bb636240ee44ff89fe19fe0a6804901862b8227fc9851332263c27f899506aa1d6c28044ff9332263c4c284e7029e2df44c1895d0a0230041a683510bd2264c33f84c509fe159c2334b7d829e030c1b68c148a03260c4ae850096732df40854adf881230922d6c3b7018601fc64a447982ea139c56f8998887f08fc4c380771312091c4cc80550452029405e839f0b6a16b431485cb0a36147c28285791322265c257846908f225fc5fc82d502cd10f64cc839f017a139411480a507ee0cec21e897d00aa06340f78985047e261c61386710a36147c28285791322265c53e8409087d07be0c6805505122cc42d78ae70bc6004c0f74b31801e004462c443d867e10f2531c077037a313a21fcb2f07ee1054251897d08f225fc4c4899500ee08a404e843f14c6264a21fc18700aa02f4590858b087e259a597c999013a0e7c1d283a31326265c4c8833b14fa128c531452f874614ba592c18103060a8e4be82a313192c8e0708d1696070fdc6714af9966212b2574c39b073a26444cb840f1aad2b9608f8127022a25f20abc3f71302114c4ca8157097a10544cb839d030a1282128c22b043e2c941284add86c202d42c98649162a04cc4c08c09073a12d44184a65882a265a4e2c39d164526c61a680a91326302406283691302250c4ca81331629267e1cf89928b5716ac4c4499b931607ec4c145ab876a2fec2d5899108f232d22d5c3b5048216ac4ca8409068600ac10c45ab80aa04a42d5494987ee08ec06283a90376139c4a441bb8bc2179456d85db14e6042c0838289000a034c4c5898d04022fec4c18987037626224a4cc01128f1d6c4c148a5802607aa44fc64d0c921704694488f80ce05144478881827a262a152c091012a0e6c1ce839f1322265c4cc8d5706e626220a2c1451315019e0a18066827708b44c44067822204ec0338993113e263415082a506422962033c14102220e6c1cf89911332020418e8d5714de22042b084f100ce3382447c15f053226144a18111023e0a1c0488399132a057c14e8293052e263444f899306ba2c54671859309ca223a44fc111023e0a1c048839903b6250c0af8299053a0a4c4c28ce3064213945b78363131e2c3c2c9888f8c8a2142443c31d14b122061cc8081073a0e7c4cb8999063a0d0c0358a6c86370c6c5f848719626016c4c1802f038200dc016831b131d21b64c5829912f921964ca81431615213e01a883a907f004c0f4483b816e017a0a6c14d131520c605e83c29053087c12948158532262a409c1430b61202e14a898a900f01dc636480583da1aac322800318ed1f4606287b182ea29b23d5c47914f91dae04784e715aa17a431487ab0a0a26443b58a7c8f570b7c2738175045a2e0c28c8399073e0e941d18993132e26443d88007037a261c1208bb1167226044a187ab00be07b42cd82870b122b7417c47b1863a265c273850d045a07940f585e90cfe140c3d8894306d6296452e83811a1e26544528cb68f6317a433f850315421af431885e30bfe095c18187ab8bd2191433f85930a062c5409986b08437139c0db8077130e090410d41b7845a1ab40db81bd042e261a37fc4e70bbe1bfa3b5c1a307761e9c604898102fe06143b547a7875e) (ReplayFast.packedGroup 6 0x250c4c4837718160d9424acbaf131d0dde3d38b1486470da41b18c0b161e263a074c0e3004e0e7c1ce8999132e301413487ab064603a2177c1670b8e194c020836b06da26044c9832d13290bb669a800703d1059e1a680e312fa00a4177898d05da023c04a818f0302061c4cb898112fe010407280e71286059c4c2810906960ddc5d18c09076711e44cc410981c625f406583f70812302c0844377918600a41a584e503da17a43298af882cf023c122816685db0bbc4c6834d01c625f446180cb0052043408283f703c60d2c4a184e51816049c5d983691302262c4c78993006e1dac15282ed130a2c9c14a86ea85df0d34071897d1186032c014818d0cae04141fb834b09ca078c4a18c0b024e2ecc1b48981131e264c15280370ed60bb44c28b2703ea1baa176c5df0d55078e020836d170626020b3c021014e038c4be80cb0052063c0c08187132e26044bf804108ee03944a184ed06960d141fb8409069a302c6c18b1481332624071897d031a01dc02a88c3019600a404c897f03c62644177898505120ddc0b386230b5e0bb41cd83a11302264c4cb816909550dde1cc83b5076e309c4cb837713310bbe04c897f01ce0394071897d031a015401384ed05de02941cc83b5076e07e4613899713320a1c1bbc62716510bbe04c897f01ca039c27681e3132201dc014802706960d1428083f7069a0e8c1778999050e30120f1c09912fe039c07280770052009c1d781e3130a13b41a583450a020fdc1a682ef050e30144cc83a50f56265a177c0e312fa063446180cb0cae16fc2e28a7315b6189c2cc82ef05da2604020894306ee2c3410a43778a2214a44cc41e3875e02644bf80e312fa063403b80551186032c014828902ce188c2d782ef0f562d044cb85e5093629cc32b41678b82178c0868b530cf50266071897d031a032c0f1816708d20ecc06580e312fa06340f18167118601dc23484f3013226141448495132e06f401484ff06960fdc5738a1f06ee17ba27fc4e50a5e19ec4cc85e506e61894176898089e70ed41d7899708e6264204cc0771186038c4be818d00aa0584279809914e6309c3388029004e13fc4cc850109ca29f44c885050a351406071897d031a015446185af0b2e00a41a2834d131607fc0fd8943174a260a27fc24709e20df2279c0e30052009c1cc84f3180a13c41348d1f069513ce4cc83a3076729f44c841e381c625f40c6807700aa230c01485cd0b9e165c2e0809903c626141d9824713320e7c4c984f314be29744c78baf128513ce1238999073e264c2fe839901c600a45978a590686250c1a68c0b16290ece1cc80e312fa032c0148021004e029c1be84f113320e7c4c98c09136225244c0834318fe250a1bec1f906960a1c1fb8a1e83c717342f181bd021f0a240f440e39186032c01480df12fe01d4071837d021e26641248243048e26244c68987130a1e9c16a805703c62c244cb83b313222f641d0858683c7043c53f8998821f2624087898503c6250c02980df12fe038c122898d047e261c3d380cb03e6278c2c141e381be25fc071810f130a09144c6823f130e0b544c6804113020bfc3d385ed03fa260a087c7a706fa037c4bf807503c6265c1d2810f1286139c3d38c63128d043e1be805701be25fc03a88c30b5e165c07180a5021e2b841a68b8b081a0eb61b08994821f00a408f810f14f22c520f1c8c30052006c01383ad073e0e8c4f189931322139420a8b6f1a7a221c1a6898f12862ebc28085930c8a07b4143811b13160b240f143ad80ae1e9c1be80df12fe01d446185b30b120eb44c684f31286010434d898089e70df406f897f00ea230c07180a5005210541a5834309ca0d3459d43ad8f4e086a1bec0e3014a027406f897f004202540c5817f0312265c4c0898d14da01044cc81a388f2250a071c0df12fe00a401084f3130a0df4053895d1332038c4c884ff1302031c4c483ad0316265c20a8343069a068a1d6c02106fa029c27f8981181225744cc8989073e02a41d6898d09e6261406f897f00ea191c0db44ff92ba26642a084fe8c8f25744cc84f309ce261227fc0df12fe05fc279898512ba266427384f3130a037c4bf8075118600841be80a701520eb427f898c81c70eb44c680e302260bea071c95d13320e8c1ba802106fa029c05483ad131a13cc4c280df12fe038c4618029069613943238b67132d29fe07080e3174525761be83ad131a038c0708ba31695191e03a818b09ff2cac355437d89e626144ae84ff130e0e6402b80df12fe01d446183b5075e0edc4cb89911332062c23985050b6a191c1be495d8ed629fa27fc02704310df61cc837c875b25741db895d01c603845d1802912ba2c2406f897f0052038c1d685cf0196009c4cb8c8513222f6416a8219130d0ece1d984fe9613105427f43ad92ba0eb406f897f031213cc4c2805700ea038c07088c3005200842cc80990732029c5e9899716120e6c4c884151746355a584c02901c2038c4ae859901be25fc0c48075118613cc4c28057075a026401083991612029a5e9c39d16132e8c4d88210875b0084054876b014e0eb44c9495d8042257455ac0a90ed6029c53fc3a9132525764cc84f3130a139c4ae49e381c2037c1d283a3132e264453f8d5692bb037c4bf818909e6261446180270432261c403854181c2037c0148021074a)) (q (ReplayFast.packedGroup 6 0x2eaa072c17504920f1a065c185183d02660488991130a04ec4a18363131e05d41a683a907760e8c04c80a7015230241048ae11302060c0c2818102fe26344cb897d12fe0a5c3464099930a139c1d18943013a11e44c6898904121e9c5d78ae10b260634322897d03da0a1c3aa4091930a04ec1b1898f06ea02444cc80cb1312261427389430f4e2ebc10385930b36074c322863f0b122b540f581ed0cfe094c4c381bf0482089c4c685f305ce1a04285851881230c740ba83c712860d8c4c78989175e164c32285970f4e0924121898d130e01dc56a8b4109ca0a244be8b09132e30744a1809106c6263c01b834d00be16642ec85930c8a025404b817506d2265401383a51332262404c8761130a08240658249048626344c3876516820a1c5a781151302047c071c4b705fe0682065c175078d02661038247078d023e4c089431312023c4c28981128601841cc84f10a4d023e030868f18f20a1c17d898c80c3091c124898518f22632013c0e312fa0154461810900c21394013808f130a13c44cc809912fe01d40c380cb0b66162433880e5131a262433f80e785ce147a072c061011e26140f98b2b0211032e030808f130a07cc0108ab48133039407384ec811f02644a1806109ca042414380e312fa00a414480cb131a262c047818f030203fc4cb8981076a0c145f2898715aa19142c98b15069a0d0c20483ac81972624071897d0212262c144898d0132250c013806109ca230c06580290f4e05341db80e9060a260409389bb14e6041c1fb8343069a177c59d40e980c2230c01384e501c625f40848289131a03a45ab414d8f4e009c071897d02120a244c6821b133103a61208989130e1e9c40340998212038c4be814d021a018401380e312fa01044c08181013225244c9876b09ca262c10089891306318c10d8075133225fc27784eb1511026627281f3048226244c289870f4e298a013c02712860424071897d013203a40a6c98d051204360a6898481d3009c4a1839900c200a401080e9014e0924597899914b2267a074c06d018a06ec4c9839d132d026601389430082260403084e501c625f400d811f03c604a46af8071132a07fc10080c50bfa26244c28983132616ac4cc402782120a1c071897d004e026460581270bfa262c4c08999180a261414483e11319026604c8091012a0e6403084e501c625f446180cb00522c541a6834307ee041c53989bb130a13c44cc85fd0759026602c80950732038c4be80cb0b2616f4322810707ee02644c9839b054a264407489850192043204cc0290732032c04a80e312fa164c2de810707ee0d0c1b4899507fa265c4c4809907a212b204cc59b0b12164c3228091073201840848021014e04344c284f1048a34fc4cc898d130e19fc1708098821b0184272810901c625f41448ad5131a2fec4c3406181c625f40658029021a0d2c1a283f705de264c1b4836b1286302c03080950122041c55f832280c300a4086834505de264c1b5894306c6263c01b836901c6302c1a6834b07ee25f40658167132e063c0838a730b3201820b3c989005204341a282ef13260dac4a180e312fa00843d38167030206344c0898d18120ece53683b285df00a408683450696038c1778997081212ac4a18c0b09fe02544a189950ed60d3458a859d0ca612ec1e144ff805204341a582ef132e102407184ab1286302c3b58345069a0fdc4be80cb16fa041a255c029021a0d2c1778997081226541a283f701c625f4065804103c626040c081070b8e194c19642ef8ed600a40868345069a0d2c1fb80e312fa0154461818f073a059c4a1804103c6260444f869c82cf00a40868345069a0d2c1fb80e312fa230c0658167020e2b3453980031a65059e014810d068a0d34084828701c625f4605812706ca262c4c0898f006e0bbc4c2828902ce26344cc83e1860a2b42177c8c31486261c03b8b26821b042414380e312fa230c065801b004e029404f8399076a0ebc1d483b703f2265c4c88993133226140c780790ed60a244c6898b021a2b3408f816700e22ab44a181271301059e4be834d03c62b844a1410d8752264c3b580e312fa01541cc83b5132e063c46183af132201e433a8593021200a41fb810107fa0d1c4ca836506da263c54a89428213038c4be80551186032c014810907320ed41d783a9132e26444c9818f00f21dac2da8ae70ca60fdc0868347069a3542086c109076a265c071897d0732063c1d489930ed6032c46183af132201e45738601023e01542da86530b6619c41db8999013e006c272833900e2250c1af83c30922147a084c0e312fa230c014801b02ce0d0c1a283f709ca0bbc4c98109128601044a480c5130201c40c081f3023e2ce44c2410993120bbc4c9802902ce0d0c1f083f7068a038c4be80cb021210244cb818f021a29cc25581271302302455544ab8f4e1394071897d118626ec4c284ed09e203944cc897f074a259a084c9890f4e00a40b3834307c229d407189950832302c0848a730b322c72177c02902ce0d0c071897d05de265c204899509e6250c255898889e701040dd8129130112ae014816706860bbc4cb8409132a038c0848a7318160d742cc837685df1dac0148167068a13941a183e107ee038c4be88c30196063c1ce8ae700ea2cc44bf898501ca13b20b3c0e3069a059c539859905de) (q (ReplayFast.packedGroup 6 0x2ebc52f898e81c702841d48175014e0924071410d83022602084c061131202644c2822d0082250c3d38053004e1ab43558007050e0a2455e815312f90286050899100f226641d48061131202644c2822d0082250c3d3805309ce11e44c680e30d662edc35582e70bf619fa071c98d075206340c8818312fa265c4c08415098612b2050c99900c2262404c8985045a01044a187a7014226340718d5717b60d341b480e90dfe10540c8899681c702644c489990142263403089850082250c3d384e501c60d34570879d14f9038e04c8989133202844c68061130a08b402089430f4e29bc1fb81ef12fa103420a8995132e06441b086fe81430ea40308041034501864c48099130a08b402089430f4e0e64050806101d2302c4c68bfb130e038c4c98109021a266452f898f006e016c2c9864509ce2b52071c0e3132e262404c8985045a1e9c020894301420184074898d073e0e6c4cc8991010229b2086c10913320e8c4c883a70732262404c8985045a1e9c020894301420184074898d17f6261c2728b2f15aa29bc3228593064504260718997131202644c2822d0f4e01044a180a100c203a43d8898c81c7262404c8985045a1e9c020894301420184074898d073a0e941d089931332264412483a680c302844be8399131201044a185fd1332038c4cb839d0742264c4c88369074e0184555898081c717f44cc80a112fa02544c487a70082324c204898f01c6264c1b4808f06e6305a071c041128602544c48099130a0e6c1a989910212355a050c0411286262404c8985004e028408a8117050e10442068415132a265c1ce83a50742264c4cc899102ea0c741d383610486261c5a086450b2634d45d7802f131e099c5588a5e814302540208943131202644c287a7004e047c447811d081a10544ca8997073a0e944c9899902ea0d845a2813b131a175c4c5813d01c6260204cc0a1029a26241098993047e261c3d3804112860d7c10d81f313062f6c04c40a1829a091c4cc89890426264c1cf823f130e01dc122898d045202843d380411286009c1a6821b13060704086899701ca139419d81f7023a25f40c6843e821b01044a18053004e06443148675005e1924086421b806a017c2cd85890435084e0a6823f130e091c4cc89890f4e01044a187611306084c10d85050bfe26442cb8383092902660e089890082250c0a68229014a0284013899101322ebc4c78051041f0c54016414d829a264c0f1c3a902ea029a0b3c20f131505360ba80a702ce01044a18989004e13c41da83af068226644cb899103ea04740f1814c843708ac414420f90f2078e0c7897c83a300dc0dfc3530e0d06ee572898083730d7425a8b5482a7047c08a414194ca25f2086c02d062a0c744c7899101270d446a84067846216ba020c9890eb6024c4cc817500ce264c06283a9014e260c08682290f4e01044c084e7037207ac53d85e3043e17fc4c3869b04822632049c17500ce264c06283a9014e1e9c0208981004e091c1218249130a261c4c682ff0eb6260c10285eb0bda083c1438289159e25f2033c10d00822604013809312fa06ec0a086030ca631244ca835b10621a744cb8415023a019c08b414180822604013869b131a262c0a08aec8127054c0208981030208b402b87a7012606fc4ca836d03a216cc2c4869b131a262c10d820113320c444c141d187360e744c88381132d06fe04980411302060411680570f4e05d41ad89c5132e13cc03681bf073e2664536832d131a2aa432841bf845a015c5304093808226040c0822d00ae1e9c03c80930022264418e83af037e26541ad81291062193444f85e316d106fe03c899100ee261c04980411302060411687a706da29bc5ed83f709ca2cc40f78287177226320a9c75b0082260425e89950972265c25881e5040a054c204836d08c106ee0208981004e12e425e8865132d059e4c487a7076e0ebc4cc899102ce07040e48983180e261a0b3c3af13220ed44cb83b7133207e40b385db029b0d7c0a64167831e0644151414d80a601e41188399164103960a6899506ba0ed4029898902ce0d2c20a840f12fa302c1bb85930b2e16f40dd837d12fe01f407280a683771dac122823f048e26344c38999031a01dc31a4167862a263c01b831d132205344ca835d0e0d0536649835f0812263c6ab80370e0e2642085c10b164a064c14389890f4e009c405898d05fe05344c5829905360a444be88710cd207420a6c98d130e01f44bf82d50d861bcc15e830c8217049c43640e5829a106c01389891316039408f8b49181503960fd89830b3616240138167131a042c4be82990d1603940c189808217164c0b3898d03f6260c2cd85890b7a027c0c680e5050e0a6c1488b0302150396054809d01ca07e45218ae9130e3024357898082cf02740fd898301520a545218251130d05364cd80350152017a09dc22d0f4e009c2cb85e3162a0bb408f8b99181504261dd822d0f4e13943d2865b132103a64be818d0ec903960298a430a46261c4c18077046a00d455e40999a7e261c2cd85890b2618fc0298175014e091c1228989133226343d383a3176e19fc174823681230d8c4c783691286009c4c2813b0122264404c8999131208245d785930c8a03944c680e91302224c4c38b41050e0a245a7897c81d31e9c02980270306032c3b28997082a) (ReplayFast.packedGroup 6 0xa541794013813225f4009810d0026003c0038985004e0a7c0308c09013225f40c78997030e25fc020894301ca11dc276402780c2003c0038985131202a404e80411286009c4c382511335009e0d48be48027003c00389850026018405480411286014c55e802f006e00d4013898e802701dc4c381c9042d001e0078041128602644be80071316049c4c0830500bd001e007809912fa01044a180a105fa001c2cc80c70bb226040c08712800f018405480411286016c0098003000d031e182898a8143003c02fcb6500c1004e030809912fa06044c08c09031e265c054804112862a5458a898f06ba324c4ca4007931202644be80610152027c020894300a619d42d78abd15d6164c2f1800707ee2c540f5834d0931003e4c48061015201044a18053013225f44c6818d001e16bc2f185c10cea164c050809f0022263c02f898505121aac08784e50026195c1fb8b5a80bf028404c897d131a0634020894300a60184054800f0cea164c008898f00be00bc01a802793060704030809b004e083a02fc0a1013225f44c6818d0082250c02980610152003c33a8593004e2af4572898102763022008c041128600dc02f400f8142263404c897d004e01dc03c80030022261c4c8800f1306070c18b898f00be164c322810f0ec2261202fc061015201044a1802701c6016c60481ba801f01040e9820700c2263405080c713023024020894300ee261c001809912fa02a452184e5001e04ac1af805f0b26166c31f85890cde13c412b85031332147c65f86ea801f13940208943001e02644be818d00c202a458981050b26166c31f858909e226640738b10818f01044a18003013225f40938bac814302644be898d031a018405480411286009c14380a1130a031c03b8079001e261c4c881c90212263c18b8983027a30244c08127020904f60138077130e072403c899100c20c5c4c1800f00060a1c04c897d031a02a404f804112860414605813b0b2616f432b83f7176504ee020894300c202a45ce4105820a2afc58941099312031c0078287013225f4030804112860424604898105fe2bf2084c061015201044a18353021204562ce8653077d042602080e31285031e04c897d031a018405480411286014c33a85930ba6042406380e3131d042604c897d031a01840208943181226044c482ff0e25031e04c897d031a01044a180610152026c013898b05220a6c0638983006a0d7c59340c783820c6a050c09912fa26340c68061015201044a18c67050e02644be898d031a0184054809f0082250c60581271302302405080c71766263a063c03701c60d4c5938593002219140f440a18082250c030809912fa302c0f2898d031a02a404e809b004e0fdc2b1869703de0ac44bf84e50a7e185c204847b0e4e0c741a68267005e2c9c58d85ac8133026420689950082250c1b08099082a265c20689950082250c4c480a1130a0184054813b0bae19340638993073a12d41de40c7813210544cb840d132a2624020894300c202a406389810266061425b81a113160bf417f898d052e2fca050c0270142205408a40a19312026403080a9013a026c0208943004e04442068411082e10544ca81cb132e07e460284e5067e266401683a5046200bc56e863f0a3e06e42bc8c09131a2d7c0af4099804e045c0a28027023a045c447811f050e0184054809f0082250c04c8c091302057c4c48299052e0a741498985131a338c116818309ca201204cc0410776009c08b806111020322030c10900c20ed40b3899680c301044a18109013225f40c6898d00c2053204cc13d0142264c4c48099130a08b40208943004e047408b8287023e05042c9864503d207b400384e51aae2d6c4c881bf131d050609e80a1132601044a189890f4e038c58a898f069a2c6209ec13d131a04240308041128605044be814d830e063c4bf899700fa0eca0a0c0a11326018404c898513121e9c0208943081a10544ca899706ba12d409d864d077904f6084818d03220502084c0a1132601844c48099130a08b402089430f4e009c0a6898700fe04244c7803706a6038c59385df0b26166c03c801109ca1914335858913222f6c6ab81e9075e0a1c5fd80a7131a090c1448999131625f45888115169e0b9c0ab4109829a261c03f80a1132601844c48099130a08b402089430f4e014c18a81090b5e01e44c883af17f6029c4c68243133204f4272843d0bbe0d34537413d813226142738740821305344c3807f0142264c4c4813d02120d145fd80a706862634121843c821304f40308989013226143d383af132201e40a9834709ca04240db898c82a701044a1805313121e9c04c8985045a0ebc4c883b5132e307c2fd825705fa05344c383f702a62f244c64153931202644c2822d0f4e01044a1805300c20ebc4c880790b6a19cc1da8997183e17ec0508993076e266412b82fd0af21a6c60d84a1131626044ca84b102a2344a0a6c0a1132601844c48099130a08b402089430f4e014c03b81bd100e309c2d784e50be219c42cb80e3131e0c5409e8bdb04220d144c88999014a14143df82150a3a0bf41718b59131904f60208943131202644c280a11326165c071898f069a0d9409d40e3806e0d4c41d40a180c2262404c8985045a01044a187a700a60ea40508175014e090c4c3807701c616bc403859709ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac083424985d609742a2856b153a30ec35186a101e2186c3048a9b0546329210ec8cd043a215c4678821114e0bac124826b01ee0b2416c82f505ae32ca16cc3ef136d092646788210492003a071c2eb04ba15141bb8a47178a1a8c35086a9154a061430d86090c620e946b8828b160202e407142d788362b646be82c50946084210ec21d001e215c467882105860b841dd82498aa20bac12e84e50ad630f455286a30d42186c30482d905ae0a2c0698ad50bc2172c12442e188362b6421881a501ee0b8210ec21d09060eec20d88a704d610cc07b831b07c9120e16483bb04d735dc453421d919e215c10e83bb07ee054c54b86b114a21a8c1d2861b090609ac12e8c3b114e2bc4353848501a6352a18dc1a705c305dc0b5815884d7206c242881e843b0c6c0a9821105c2215c12e826a82a708740a9880c86370b2418d842508be0bd4170815314390c6e66f80f7034e2fd40bb4153843a054c42442e1904a208c40687fd103e207424b82d4843b0c6c17086e91049073e0e7821c84d723344588cc30edd056e08e815a82cf09ac0b344ef890e22ea26cc4d5119112ee4128cc90f6512ae07c8c6e8943035c08b449f9646045a24cc5390ae1125616281b1061111e60788a9e88ef19142c98d3488db00c4641443f870a11ea21ec2e113e2291221acd3713a910a61eb81010e2d107e0278cd8883b11542ad88f6883300a41908b63115d103e665893e87cb24a465988e087c30d9c1e3c04914b50f0e45a8485114d0eee45b88a8810b0e6c1de8afb01090436175885281cf043407343b787ca0f8c01643b3873e0f0a0d7c1af01910ec6435888d18c224d21d7cd3b17ba016a1d6ccad12490e9e2108770812702f4049407f80fe325a1d1c07515fd0df61fe824086ef291c5278cb886e701142a7434187ba1062196c959000d0c8e17a8a1a80b700cc059812d00b5084e109894086430ad454c41ef83de0c0a18dc6e910b10c5e6988302820f152c170825d186a09c430286070c1218643168ca505b20c0c180822d0c56034c09480b9020e2b5c2e2431180ea11cc1d08cec860b064c48a42f385ce0b8c3e442ef8f9e1f52176c2e105b10ba63ed87f8854b33041524215842a2a5a11ac239046a27e216ac2e30d610ade3988732856305845e642a585c63282151c2d905ae09042e18ad4853f038408e429d8a7a14e429f81cf150635ac27a429b908e247a0e9c19903a5068e0bf81a2853306043204249831611b20c4c53b049102be0c480ae852b0d7c42740138296004a149c3b515bd0a460558d6084e700c46b642458ace0912134c563190d095e06689f284a309a468c424987c6334a031c13300c5091e00d8b34848b15142a942118422107a120c1871acd05260a486ec847f17042f1883f1751085e0e1821683a7348435d81d2846f0b8412e8a8a8467116c1698576843710bc67e42158d763482109c9390a1e24fa108c21108561dca108c211085e10ec44e42118ece10843b4419183221c244ce420f84b609ca101c9e71392049c4ad41f7848a07e20f7c611051507b607b8bd483d7097434c41e9807a0cac31e808683a7110454b4041808213d20e5c8a308761db20dcc5250371072642f848710d1070647781bf890e24a20dec92b090e23c20ddc181033906e655b8a6c836f04bc5b041a3825a35020d0c04f197a0cc20c8c0830e12270c11289ca82cf0c841a1416381f203d426c4157809e2e120a9c2e105d621f2088c3a1096e127a032c12f16d616dc5b04047857a157c0fa8aa3022214fc29e833f11c601940238202829b20044084145908e24b2007c00f028a13f427d892e828b33fc49941418056087209ec739152232e2026cd45009a351a023c04d008e056a09dc261056e27aa086c429021a10ec22088d0821f02041d880a6821b10a447f8429086a2362085c9d31372048c4b24109891a243a082c913091e2472073c0e70f161dec20e878281d3058c07489ad0262253a074c12b024a252a073c0e50efa1dd2072c4331945038e1198806818f058416a848106ea1372050c8ad08f90266175825d020210bc61d4091841a35c2047c197032a0e9467740679a120552030c4d507d9017e12c8c510d46292a020c53d0a6a0aa201ac0b900cd00be378872d05ce0bac3ae402785121a4c2e18850802701145ca401181762e4a007c8bf18262332003c989000e08bc4c6822b130e08c44cc822d130a202c52a40078132018405480411286001c013800f18120a941ce8013132e261420480e90eae262a007c00700820184064800f1322260404c897d128600bc4c280110b2616f4322809114de2f6c1fb84e5114a1a42007c09912fa01041d1800e802326040178985013225f40208943024e018406480270152016c0088323000a263c52f8c8b09ca0fdc4dd8a730d2100be4cd809912fa01044a181271312009c03080a9013a2c4c2cd8589005e261c3578251131900be2cd85891312009c03080a914aa266433f869b05fa2fcc4c64027800e0a1c0138985005e0e744cb83bb012a02644be8061015201044a180c9054a179c2048c0a805f02644be80610082250c60489810d1e2622013c0610082250c0098c0913022a0c08540138082250c1ce839f132e266427880e4801f023c4cc4007800e2614007809912fa018404e80411286004c093898b1302) (ReplayFast.packedGroup 6 0x182411b87d2811f011c006803507960e9c00b8d0b1566122c072856b0fd210a43504035874e005c3e68839006a20b202fc05f0fad00361d380171a1600343ac87910f1a1e0426a83d7148e1a8c0f5875e801b0e9c00b8d0b011e210441c882d09aa0f5c1fd881714961a8c35086a9090a186c3428699149a18c44228017108213543d0880905c6318458082db04be083452883a5093a0934127800d0a15023e1d38a470d4229341fd80171a161aa431884850d461a1421384b1085e1ef448788850e561be41738cf91542023c2be442f948e1a8432e83d70857040420244278e862ef439e43fb85862b6202fc05f11090fe6080887687db223427b889087bf36143c643cf85ce0f3c1fe83f9171d0f3e61483fb150d06c60d883ce874f0e9c46b843b0f010f6e49084f712450eee00b883909ee20f21d8c8e5084224021d7c9d1025625821c3c017104d0d0623983ae864300bc50e42e988ba1cda0adc0f704ca056a170c2e903c2077c17041ed859207b2174c27f050a03e445042e18956228414042d5866e12aa023c0470ace003a15ec01705c10a5e2438836839718143048a8080c30f5c03040e58a96096462340e387d60fb2023c047064224d2023c04703960a5a023c0170ace041c27e8935002e159c08384fd057a005c2b38047020e13f416484e501c60bd4472848715b22482071c0170ace041c27e80e5111a20e4071886a81cb005c2b3810709fa12541f2404785aa011c07282e90ad210dc46288cb0cc61eca174c0e5126a005c27e84ba83970c8417481ca8643005c2b384fd020d0ba622184370eed0b5600b8567052e0b5408342e18ace041a16ac4fd057b10dc4724297802e159c0838a970d46186c27e80170ace103c41c87c3012221aa13ac48711f509ae3c484870ef109a66ba88e108821de2122c48711a508561568261052e045c06b8280824f274c093896482bb2f5c18140fd80a232a2072c7dd09fa1fca023c8ab09fa239a020c5ff04a5005e2b380fd002e0104007804709ee23a427b8175048a1e3c49d843b0a8a08546838261056a0c8413f841916c609a42428ba71231011e07e804109ee09aa020c01701fa13f402080470676233c3b788a70a8a159c21d821506820ba2020c0fd09fa010445d80e501f9010619d80178ace005c07e82bd1a0e0ad413084f7120a09d43c78a4b0d461954217800f008205d4190827f083233ec07580f911d2077c24283d712320fd41db815c857b03f400b84f7120a09d43c7842f006a23a213ac0fd002e13dc474801701fa13dc43780fd09ee005c4828d0d01da1cbc68340ed87ae108463880ed0d45005e00b84270081005e07e84fd002e22c41dd878104ea10ec46b42a5960e15f213ac78106821fa468688d7042b03c42b580ef98ca2a7435184e10a6231d200bc2bd00820d0400b87d70fa603f41a087fb0ace0ba43a983cb085e085416a81930916133200bc0fd074e005a076c60704b62bcc26f8698802f005c3b1887f006b0f5c078854918e21a8c32a82a4802f0b8400b885d042a23c200bc2e10e3e1c743bc88f110ba065463886a90c621a8452686a30c0e152454f8af318c20b8c580827501de03b40ea849b0afa00d41ed801685c331c435186550c0e1a842a483d704ea0a94078875e854b0a9463242bd81fa13f42b383bb114e0d0421082e9077631c435186070d4203f427e8549114e0f5c42b827595e6137c611404181fa13dc020826b924613dc24388e8808303f427e80411176039627e82e080830eec15e80e502ea0ae42b081f5066e0e1c2a2827500821fbc470878904d6219a13ac8d70fd21e04135886281cb0af41dd834101ca074e15887e281cb062407e80e5152e1a8c32a81d311fa23843c483d701e209d4152c4e107e9074e152877903a6217215ec3bb068234343fd879510ea09ac47840e581ca23f4217878881cb110407242a5854a0ac624387ee854b121c47e88670f1215241354275890e23f413a8924831321fc243888a81fb03f41f285670312003c4978175126a09143c688e50876151c2b182a50fe2098419082b501ea0f7c67d4245889622ca0c4c0fd07ca0d043f888e5008e1e3449a85450549011e2278175008d03f60c48567001e091448083e502ea333c49a80fd0f1a10bc52586a30caa0ac43f882610642106415a8cfb01d60f8c47283d707ea057619383cb06fe2f1c24040fd834e0af422c806f02ba239407e8421152e1a8432e893c83130f94213890103121e341a087f10a920ac647282a584d621aa0c4c901077623042158c710d4229341528189122d0a965268935092e0ec20c4c3410fe207d40c4888d126a21ac1d882b10549109e15c8ad887770af41dd43e587ca24821efc3df0a8e15ac24286a1122e29344e789310af611ea1a0c5610e5e09840ba832108320ad445781f506822d8a1f2c48711c90d0619f8d248083158435283410a1a0b7c02043bb80de0aaa1c3c2611a8e0c6c06b82ac84a3094469243418922109c2c8431b99e63512170c487114d06ce0d9830e85b3048466642d789460d02151c43b01322a941bb8215030a0e942898197090a33b2135c43b08f109261068508843b06b41854107919a229c42b821d119e230441082eb11aa0ba46088249083609ac2108cb3034e22c450684a3174e05846be8bd115c621ec1c3817d03ae)) (q (ReplayFast.packedGroup 6 0x2884140c26b090e0eb2135c8f1195623aa0e0c03504be07020dac9bf129a0d4c4de4109808e02040da82e1008e00d418f82f50a420cdc19f825f0e420422131c2e1036b06d455c410984c60422040c081063a0b82131c2a308f505362e8814d05d62004426410988be10942548109146d095e369880f05c60b9c3ff4247848e04620d9c521036508561d78a1c828b05143c9420b9086040448641fd94660d644b641f78e4206ce1098a20828b13f43c640e797d21332072c15300cf0ba427c82b6808f019c3978067009a01bc1d98067009a114c023804c80cf0fec1618067050214e42b880a1806a0702033c06718be028423180e7002e0b0c10a8c5f04ad0286026806701ea05d419a831a80cf06cc03386e703be12ac0a2827b03c20b0c07283b7014205b4186837b051a1594283847a81cb0b0c0d980e5028a0c1c1358b4b095204141e688370f120eb447e810113b506ce03386e716c60cd40264145809a019c373833716c504ee60788ee8213211c0a2829b091a2442033c2c3050a09fc29c853d04c63514373806706e6013429f813b040a042419b81f903ee029418684ad02da11f2084c2c304fe14e42b8813b00ce0424161828504fe14e429e82631a8a1b9c1b983370099042607384630a4212a4084413b809a0b0c13f8067050a14e429e82631a8a1b9c19a8372821300d41098941108e2902033c2c30415018660a8071008a0a12026c2c300c204240338d451a8e01340fe814706f604ec038809b011e003a033c06102121b9c1708067059a0c22033c6e705c2007c03082b300e2027417d830c80c30424161806100ce2f2c17881b280cf0184084856304c201345c2806700c204246a2808f18be003a030c2c315b201820d9cc410366029c25283c9156501861618061050203e466e81090146119c083829f05b60ea4658429f94b60b12030c2c300c206960d2830e80c31b9c16181090146041c030829f05c90c2619f800e8147156c2b8406780f6020404d80a300cd01860308d1a85cb119c162c2c506c20d541ad89708567361c1844109858604241598147061d0ace1618109050a0acc18742c782b229c2159c1a51b0d042615982e502120b1c56c846085cb0acc084846485670b9415982c300c2296a1d9c0f719a10ace1fd810904220ecc1628107001e0acc10a43b385860a7e1d4829e858b0b141a8835912f104260d280f7021108560fa8214876329bc1cb42ad855a23221c3ca050256272216dc2db06190dee163830e8613051c14242c5947a0d7c4b94109858a04241844377815a2b12166c2c50aee15c40a5853905990b96163857685b709ac54783d2842b09842b082a904c2158410a4109850206c40aa410582120412158cad30f890ab646388ce85470ee4256429f99620c3a082c8fd1256125c0824109891e0424082429789320a02146c4ad04d7029417d42578426095a134c925090e23aa12fc559059615c2081c2e502060a3212bc521145d07b605e83b281db02ec07641b185420a7a0cfc0d51aa9056e1cd837a82af155c33041138316352a088c03304ad03be0c281108023061400840ed830a067a072cd530232099414040e3978605da04cc1570cee2e12047c2610ac20ad40fa82ad022633c4679406787a60e5a030c1e1009e0a12023c06f01ee011a02fcb1507362dea023c2cf034a019a01ac017008e00d441b8487104d011e023803500be023c0068047006a017c2a5856b0d461a8419d860700c2121c3f18ce911c9023e19d8a4880c3249449088e10fde23f426a82591889003601a800d008e05d416482e1066e017e1ed84871ae500d60238017006a0eec413805f067620b202fc017006a017c41c87cd1a1603b4404405f806a011c0068459002e0eec03782c917be0cec0ad4035808e003422c805f00c2069c04c83cb067635246c08d7307da105412c8ca701d609c43028485149a00d2030c05f001a011c0d381ec80bf003402f80171a16011c04c83cb1a92122c03088eb10fe235c3f188e511e2135412c83cf011d018603083b10842242c3f48885121e135412c82e707ce30a2030c56b0d421974200890b12021fa426a80608133011c0d8800c80bf011c0068459002e03dc0d3817717d61c9201ac48b0946326c48e400d808e0034134805f070e239427b88e9006a1f8c047ccc90f6d00d619d82690ace1de452386a10c12118c46b808f058600d2047c01702ea0b8410d80290231017e0068017011e003400b8297001a09ac006805f04d2291c3518685084e026424389250e6a222c49582a310cd0266023817505860cd4170405f801a005c02f808f852e09ac07282b080bf003400b826b052e00342b3846304d2005c0ba805f148e1a84304848711fa222c11b886680bf0b0c17080290232121c10d88fc801b011c00688e509ee23a419d800d11ae1de41c388f10132217201ac87f046e2172006c047001a00d402f406184b2038c54e4035806a005c685843b00c21f3441c884501e203bc54b4061806a011c00680e50676360201ac047001a00d402fc33b07bd00d6023800d006a0cec1dd4035808e00341fd833b0876291c3518685084e12c41f6803509ee24dc39f893b054621ba01ac931125e24d42878376801b005c1d3800d006a1d643c8878d0f0201843a94035801a0e9c01a808f00be291c07286a10fd2) (q (ReplayFast.packedGroup 6 0x162a07ac22f151e27f2062c0c5041103a609c84a080df31f44d9402587062802011c1bd001a074c0378025004606241348c4b03ae0f92011c035004600340e9402387ca03a403781d7004a096c134820d00460b7c5b8402380de083412d802303ae0c1c0b1867d1782182c19381610bee1a0c1138bbb01060dd41d5839681d301bc0e480f502ce0b7c18382b910860bac0744167841a075c5b9861d150a19e41078c0d07e623ba0b1c06f03ae0aec5798cc50ffe121c40141238ab2157c23240a181662b1a003c123000e02820aecc910371056e1da84ac8227033c2398112828b051415e88cc82ab08340a4c1cd14ed051645384ef028a23044678857198e20842a8825d029222c40a6887b02aa056c3b78be3114e122c1eb84d91851056e0808a8b150e1854245862f02b905564608857198e20840a488b104ba233c2a8814508b61dbc4538a8b07ae184c26c8698829b06b4168830e829311341e18ba709460e142634145919e331c41082eb10ad05062a8828b1a2a2a4a08cc40d023104ee4b1896908e62542084c1670685041e1cd869e81f30d241a3809f176103de2ae857281cb14dc07240f5924e23b2003c007065a08944da40e9925a121c47940e58a7614fc12840bd960a09ca05ac0bd016a2592071c0d91179023e16781a4808f0a24023408580aa067a035c00d038d01a60c5831080cf0c4c0ad4047847208fa010c3d100d606ba007c0b10109003600680210abe011c00782b504c207d41548957001a0ad40478b968043003c397800d001e1584130806703ea34940108418801b0034663800e801b003447781bf001a003c45781df04c2038c034813a81c7003402382131282225c43987c7126624fc48382e30491031e32f8404814b15742b840a1865a26ba048c24511f501a62968325174d019e15a800e804b219c243885c80470f34675401982520c0a007c04700320b2c007803504261c8449f89391266225c421894110e6135c26e854d1832142435a861b03d60bb41ea846f018e246a007c047006a003c00c82cb00d20bd401187210132028402382cb05920d34272827d040207ec6968025105e118c033850d0afa1ad435e861b0c62024413b8337174633cc65d8a52812300d444a88190f5e024442a406783f609f401a82cb04960cdc19c8cf301c605a409d4025804a019a050c33b001d01a602380190596020401a800f05920bd4011872100d202940f881ff03e60cec3c980e908c60a0c132811906720d945e180e509c202844e340e980460b52052c069001e0db41034099806a2502034c04700320b2c01a872100460bd400782c900d207c454182d50506099419d8119004a0262034c04700320b2416580350e42008c17a800f00d20a0c07a833b023200940524069866e22840348206814b02844eb409993ee1e8c4eb4081806a24ca037c7c1090e1eda033ca0b138228644b68a13006611dc56a4025874e3442007c01905960094007404b814a07e2012c02500320b241658047009629c410081ff006a019c0be817b05060bd4083872103562d3429f85390a7a099414e861700e2007c0248caf05ae020420788730f8e0834074806e80cf29c4022814900e2026c29281631a5e296c1cb4061899a324c267404b81ee019c00c82c90596041c1c7804b050603e404c404b804a019c07b804700320b2c01a872105ea0e3c0838c430592099403084651a36012c50b8389174d0186084821100c104261328539067e0cc420f804b1a560b5c50b40f98abe0784232829e81ef019c07c8a5a80cf009400c82c90596011c01a814100ce0bd40838721028a04240a681fc80cf0504023803500320b2416582f5020e1c84162814501ee06d4206855f080e103c0338872829b13141c9817c8283011c01a801905920b2c13c80f901ea0bd408380230e42051408480f703fa101c26d41238322048c4a24067839e1f1c1068066821310e447740f788ca08440fe40e5937a25ac09689ec8143082c3c94081897e10fa033c9cd0246257a030ca3506be25b2012c01905960282011c0350e9100660128067008e0bd401a85210032299c0fb401980ce02041708023003201ec4d28c2d1866026c02382f5004a018407287150d9e131410a4081808e00d4033808114ce1c8417a80250365020607b829700ce03dc62680251ad2020418a8be7072e05cc26640f7804a1484023803505ea07da037ca0f13ea088c4d54025821200940e0827f17be091c02382f504be0c7c19b821108ca13b421a8262804b011c17a806704be070429f8265004a03dc61981a705c205dc5f5815502b201bc083814101020c5401a87210c2e11ec25f840f10e61f1c1068a0f01d30d445084025821209940e0811904be011c0128337020e0844232814501d20acc0a64025804a09940e0811900ce097c023827b066e0cf41088465040a07cc5e1814d85ea212c19082f5143a1c840a6821b102d098e01a884283830cfc084c17505c1041605282f880cf011c1318109008e0704033832f01ca0a12033c1090382011c033826b05020bd419a810506fe0f8c23d83330959041608284a9147109ae1f28141008e0bd414682ad04d60ca450784f9056224da146c04705ea2882033c1c10502011c08480350e420704033815308a2020418f8333051a12b423d428d820a12a4518428585ea) (ReplayFast.packedGroup 6 0x4404e83f707fa281c054816d013502a61da803d13ba061c06980870b3e17245d08164813b00f460180230962004453985d9048206ec06089dc8137279c5c381ba812f0a440558aae812b08a4053405f8716017c500400f81ae011409b800e8127052c45c408b84b2072c54640638296018a027c04f14b502261fb83fd06860ed4503406d896a281c1da84a68087316c2ca401b86260caa008c209023e000c680801106d6280a008c01b0022279c08f820914e2010c1b3836d13fe28140b989b3024a0fc44e4816f0aee01b408d80e5002e236404483b5095e0e342404089940e11f446e849711e501b620b841100d60812028c367028d006e00d89ff0412000c08f83671a01006e1a889a3016227ec02889dd00da006c1df406d87360e7450087ab140d01460ba80b10006006c0498d6f077e28045048399073a2cb450389fd021e090c05789f88037192c2d08c9e8023000c008895b003627240948121140a004c4d9401b8022256c08f800300a226cc0978a05167a006c5ca406386e23402028c01112b6047c06b800d1ab500460c9811f00b204b4099820300a226ca007c00d01f5000e0078003140e018c4f380c5140612e41ce80f5015201cc1de864b0c92193c2d085d901da021c000801113f60934045403b81c22cfa010c40d1409001605f81788007000c4ff80c5140600144ad806d1722003a002c00313fe018c4f380f5018a280c05480bf13f6268c64f80210b4e16a42c486531ade28240ae89fd05fe08bc12a40038006324c50240038112256c00183150075000e0628a03012a018c4f38003000a025c5b585d50b4202244ad80bf017a268a04bc183030227f40d889c8807702fc4d180030a7214fc04d803b007227bc4d980db11bd025603189e7000a000c29e8539023e04a424f89c88113018c4f380c51406016403680951392060464980891409025602c8063000a000c0708117012a324c0af40958006001407081b113fa045c03189e7027228140c180c511f2280a036c063000a000c29e8539023e127c1014063813a027c5da89a30186256c4fd800300da089411089ef13f2071410c4021800614e429f809d019100160628a0307ee00844ff8063012a256c6bc85930b3216f42ec8409082a28144e48005048227f44ee8d27031a26cc04b80c182da279a04bc4bd16a10256031802113fe031450180a9017e030c4d189e70812105450289c9097a02542d285d9037502560628c9f1405018e03180c313ce102420a8a0502522722031c95b081210541c340218042025c04a8c93082a281403182a701ba256c1c380c081bb27f407a80c306ce0c340a940c1800614e429f80f5013e02744ad80c113ce2ed44d189fb00623174064c221163627e2060c95b018a280c044c4bd0182256c07a8b1680c7031450184151392324c50283f701ea02a4064895b070e018c00289e70b8e170425e86670bae111c634801716b9008606e80210006106c064895b011204cc1c3813113ce0a8456189b28193000c04d8049062a099c54740898042000c4ad808913920a84547408980c6279c07a800514e6166458b400580c6279c0c083f701ea031450180a905321a44143800505ea0bf40444063813a06a417b402193fa018c4d1802113ce030c4fd822f022a0634064411592b600c403980f501522c9a010c9fd03260c3401080dd88122812010c9fb05fe08bc0c18063134603d40628a03097a008409480c9882a2722010c07306ee1c1438080210d8903062cc85d916a1018e0628a03017e03044ad89fb13ce0bfc0c1840900c62812044c4bd02662ccc0ed4003801e02744fd808912b603d400181690d2901be1cd8a008007000c044895b00de281408f838702622e7c4d940bd8152021a044c0bf13460314501808913fe01bc50280c313ce12f407a80a9193e16a432983c4811303d41b3814480df01bc007c00f134501be0018c9313fe03145018083013e102407a814506da256c064806f0982129c0e8839f140228246ab84751745000e0628a03013e0274503839d000612e44f380c3176a256c4d1806f81ea031450180a9022a09ca036c0f5017a0222007c0bf0411000e5038003018a280c1ce806d0c9a192c2cb85a1001e27ea028cb791409003e07a80c5140608bc118822b13fa28244fc800f13462b244f781c3193e27fc028827312b6030c06e806f13cd037604f809b062a0d9c016834514ea13ac06e400f93f2031450180bf12b60a5410b89ee800703145018a07073a003c4d180bf018201b44ad805313ce0314501839d01ea02a432480030746047c099820313ba28142068d5c80db03d40628a0301520ef2001c0530c9a19242cb801100060172007c0c51406281c1ce80f5015201cc00789c900aa063c530400f818a280c503839d01ea003c4f380c308da256a007c073018a280c503839d01ea02740b183f702ce004400089fb00da28040078169844a08844f78bbf13f101b6029895b00da29ba0b3c0f5018a280c0548b3682c7281c0c28073018a280c1ce80f5015229840c980f5018a014c4ad806d0e1a1c3c20684c881eb031450180f506b6281207ac34d018a280c04f809b06be0d444ad89ff017e030c02483151766324c4fd89a313ce0d142068407140e12e40c289c900aa058c1188a0909d6238c07a4163818a280c1ce80730152)))) (q (q (ReplayFast.packedGroup 6 0x241cd8a03004a005c4ad803303b6164c2de801b13fe0d8c5bb831513920224577401b8326281c0098087140200241cd8a03004a281400789b3002e256c01981db0b2a18dc1f8801a802f064c5038013010e2804004839b14060094502800f13660dac01089ff07e200e420a8b8116de29ac01488a9002e047201cc00f136628141f88193002227240ac80cd14e22dfc4d14025940a003c1a6836112b600841aa89fe8043026c2d8400980262814503819300120d844ad80211406005404e89a28043004c502800906c2256c1a68a070326003c010809713fd00860098a0506aa002601c8a09004a27f40c18013140a281c0438a0100f2003c4d980030012256c01980b3008602da004c039141200944fe8a070006013c0048021008701fc11a4009802628145038193001e26cc0048043002a268c02889ff07e202aa021c0551392281400789b31a7a0dac4ff83f10e15008601289fd0306021c50080790cea174c008802113f500e601289fd0306004c5028a070326021c5008079001e26cc11e804313fe02bc4d18039015a005405880a7016f014c05b40b1801e26cc05789a3015a010c4ff802513fa08f40c18013140a281c0438a0100f20d34058895b00a616bc0888b77139102c61a680af13460054007804313fe004c5038193012f000c024809700e102be02189ff002628145038193016202f44ad809d015d02f61ae80ae816300944fe823d0306004c5028087140201e400789b30162256c0298033016602de55381da8163010c4ff8013140e064c0078050815f0e44501405186ce2ddc16340438026281400789b307e2010c00480510157021c5008313001e26cc01f8011065618ec2dd80f280a3004c0284043802628141aa8013140a00944fe8043009f02e44fd4043810e280403c8183047a0c4c00789b307e200fc2d78639065500de029835701662a9c01b4025802628140438a01001e26cc02789ff007e0fc4189802512b60d5c0218036804b013c0128013015328144ff835506d60512027ca07004a004c0c9800f009e029e4ad85b1012f34f40ac40678722268a027c013140a0d840128391009e268a012c013140a021c500800f136600445018015017612f44d1806712b600cc031835d03b627fc2ce86530049019e0098a051406281c00a89a30326027405d84bd000601ec5368a09010e28041da8097014e2fec11489f913f607b432880670ce227fc28d831506ce2e3204eca05001e0d341a78a7113fe026e5bb81588027004c5034097810e000c6488bfb0ded01a61c880691345004e00180970812004c204815a812f0ed425f836907a5021e043838d1345021e1c28014810702ac5ba404f802a026c4ad836f0289005602780150022003c4d980391406281404183e112b5020e1ae8096802b280c00789b3007200444ff8b91193e256c2d185b9002a0d3c502809d07e603ca00aca0313fe00445c8895b001e26cc0418015140a0db404383b0813b003c4d980cd019e272464e89dc802b327c2d185b901620fc45b0801503d1026e00789b30072004404b404f9406013c043c0b1001e26cc01c8409140e01bc15785be809f013c50180b1001e26cc01c808306da29bc500839b010e16a432983c1013629a464989e70972281a04dc36d076101be00789b300220fdc2068d7f139101a600789b3002227240c089a70962295a030c00f13662bbc6bd85be80bf31f44d140218172066a009c013062a082402483670661004e02f89ff0962280c01084c1140e0e74009895b06da053c232873b01f100864ff800f13660fcc50189e70176017c00789b313fe00fc258801100c2281c1ce81850042256c1b689a7134629c40a182d91391018602f89ff0962280c00883b500c22724032895b00c628041c0845708b21dec00b840a80cb0db40a18b8a80c735e458f810680c3280c4f380bb001e26cc4ff803f05b1017e00789b313fe280c502805f1392033403089e703020192030c1a713fe281400789b307e200442bb80350ef5017e4ff84cf140a003c4d983f10022069c08d80f7002e1dea028c355140900de01b81da807b00441a6836712b602dc02f40218962004e00887d11af1003e01e800f134605cc01184cf002200844ff803d1406003c4d1817313ce05c44ee817f004612c405d819d0bae165c6bc895b0006004a01ec00f00630e4c4d14021801e268c1c8800f134605cc01180030042256c03184ce8043003c4d1817313ce05c44ee817f004612c40088a03017606742eb859700422c5a012c38b00de0ef2010c35f1405003e011800f13fe0084030800f071e27fa010c03d12b600c400789ff004600440b689dd004a272409a83f7141a014404b8a0312b60d740104051834e02ac02984b10022130c1c18a07140201a423982290d920ea45e140258022061c02784c3098a281c502837d0b7e172c6b284730049013e4ad8a03006200441af8096807b003c4ff803d00a2279a01ec03d0046003c4ff800300c6064c267403d801e27fc1b7804e801f008c00780b1015602b4501895b13ce0f2c0a3400f8046000c04e8a05001e2724009803d096200444ad8b911406131404d400f813a281401e80230962004406b81391616281c007895b1722280c26289e7030a2e2204ec09d139202a4007895a815300f40088357012d027601e80230962) (ReplayFast.packedGroup 6 0x1c601480a50052030c08f807b189a299c08d88b900e2274c4dc801f024a28ac057834680f7005408f8d5880b3016408f8133025a049c51589b901ae046203accc7005101a615f8028807f01ec01f8069015201d44aa4069947611cc4f2403f815601a401f407b80f602ac034897480f725ec0548a3e802b005401140298046005404c802901120214043826d00f6312c048808080cf019c056813a811f09642a881ee80ff274c515812b025225940a389e880eb25dc239897a803702cc5144015801a053400a821d010e0b7c03d801b02aa021201cc039150d00d604b8074802b06b418582df01d605340478035001a00540d6817702c2020400d81d701e22b8c03f40b793a604844f440b3945a11cc4f040b182ae1ada057c465024615c2056c353028902ae1af814481530d640a240a788720512050c355028902761b08144813710b40a2400f88fe003a04bc3dd001d02561d48b9a806b00d43c94015806a0052048c03519e9022601a8896810f00d449f4085806a21ca03fc03510bd01ee01a87c680ef11f40074017817208c400b407588f6003a035c0f10f51019e5138a2308e6277a010c0fd040e0084035403f92a611cc4b740379862018a00bc3a5006d003e00b800f1111005e011814d00e9003e00687ed001e00fc03a400f801e008c46d806700ee20cc03a807b01e2019c48e8ce7011601cc02b844d002e23d2033c067123a01ec03a81d70046236c271814508ae01fc66a883480ff01cc662407d84b20b9c2c640678046247403b879f0db612c403d807517fe1ed403387ba80f724743a687870f0a075c625875e80f302e402f4077998e01d601a891a80e70b9c3028607149a18b464d8305060501be05c806d830a012a034c3510289019e078801785ce096413886070c5a0c0c17386130c5a1ad45408a8b002e0c0464d8cb9047602e424d803680a70ffc0294065887a2172031c06900de1dfc0368883001a1f9c04884b1198e20ac03286050c0e2934316806300cd01be011823300d101b64698275029a01a601a893880cf1ca44848c9b05ce1be465c83a5060202e40c2823100bd019667388d280c712144694061887a1ce201bc037158d017e01b8cec80bb00dc0424053806e3202028c0371599013e01b8674809b00dc2d7404b806e1602024c10d1131010e2268022807f08cc011403d98a2031a01cc531080500de01a8747004600e400686e1046600dc5ff803c806f1b8402180f1006e00fc36b404380e601dc35f86c11932187c2fb86890d9500f638186c70e221bd464c861d0c2a08dc66386e48073008c01e8be108ae116c02680390db21b5435f80f1006e1b5a01ccbe108ae013402186df0e3600e438c404397c2115c02686e117c2116c01f86cd00721b2a01fc07300ee03c42fa80f1006e1bea01ec6dd0e8a008c00686e3007a181456c808f05721b443778ce70e4500f603a861905ba1bf201cc07300ee17e201bcbcf193100160a3800500e100c65378b6f072d00b653b8a8d0f3500ae1a383490056012a014c00d0035009612c8acb1519008618c8330803700d43fc40178aae040a00ac7510f3203c43dc4011801a1f32007c4b10045002611b8c3f18e5000e10483e1000628140048a03010e280400789b3002227fc01f8313069e0fc419586430c7611a433280350892111425883f700d9000e004800313ce021c1b6814f14d2004e53883968013000c4f38009098a295a004c36b078e02a2001c013002a268c00b8009140612e424581930006015402989c912b629c40a18a0509920d6c38740038012004c50184b90176021c50083a1030a01e40088ac7002600544d1807b000608a45a18a09046227ea00bc0090026280c25c80bb010e28041d0800f136600441a6801713fe00fc1898063077a256c326836d0c7234e45024017802600544d18009140612e401e40138036005c0048185010e280400789b30022004c1c989a3015a31f44d385a30b3e12342e080cb15de014c4e4895b075201bc0324013810e280400989ff001e26cc00483a100620c4c63e863306f1006e00b80871402004c4ff80090742061403c800f1366281401b895b003627740108469004a05ac01c4025810e280403c801313fe00241d08185002e00dc1b5895a8043021c5008079002627fc00483a1030a005c502803712b60dac502800f1366021c5008009002627fc00d89dd00f20e840c28017006e256c1898039004219b407740218916021c1fb8beb07522dbc1a4831f17da11ec44d401b819e11cc0db8c7b1a75005e114800303c5004e00989c9002e018403340138026256c00d89dd00fa00840298087140200241d0818500f2004400184b7075202540504021940a10346b1401b92b6003c4d9808714020d040044013810e280400483a1001e26cc2d88143140a12dc00b801302262772009c04900260d3403e80df062a007401640138026281401089dd00fa006c012881312b500960438a010012003c4d980110006014c01980b300ba164c06582291575006e00789b300222724034895b006602cc02e85930b7a006a010c013140a00240438a01001e26cc23981a31a76256c2e685b10b82050c4e4801b95de005e1fb8d62802700240c28011096e004c0ce80ad00cd004e2ea85a10722003c02f89b28013064c0438a01001e26cc5038013140a)) (q (ReplayFast.packedGroup 6 0x4c08080b11831000e03a87cc8003000400687d3000200343cb80750022000c004c00b0fd1000e01d80090fed000603a8003000200d2001c003000201d43d0880905c6052410688408007000403a884480030964000804700160134080855707ae108c01e4001951a181430386090c5a000400c8a8d0c0a00040018423014e008c1f3801b003a00aa00cc87705ce0062000c00100072a3430286090046006c46b8101046e21dc4304001951a183432c86050c1209642428023090e006c00083f50a560f5c147890f151a181c31686050c12293443b808b193632e417380ff074a08ec180807906050006011801b151a1814526860f04b20fa40108003004a00b4045855119720794299850d0002134427a8062805b008c00d890e804b181432e81010aae1012010c023151a181432e807300b6013c2a1842b0046006c031801d8aaa240a00ac00d07520422009c0750002143c4204001801a004c000803a8027002c000800d004e1d4c00982e709ca1fa40118101013600e40ab848b0c5e0c0c0c984cb012a1332009c001001a009c005802300fe1f8c14387530fd204041738423023600144eb400189ce000412c851700260b9c540808f0c261854303862f0e72009418040138002134c12c854d002a0a2c3098699008e0f5c009400180020112009c04d0017006c0114001800209640098a81001621aa009c2e704b2145428b854d09d2007430e861b150a1854316887706062bdc009401d8a9a145c28a800100ae13a400e8027005a1d7c6b88021043e3152016c54d0a2e1454000805709d20074173800f193621ac010c48b05ce0964578843d02c218b434c8d2307aa01da00ec25904de01f456086b916da18140c2824f0c32161406a83ff00a2066402f847107b22bc442d401385ce096430e86210c362a1434386bd0c5a2a340688c9b0606014c180400b8c261854303861b0c5e0182000c04504b2145c2a682e700260154000800b011a0a3c560861503ba18bc2ee80410601004e17382590a2a145c2a6801309ce2a02009c58f0c2a1af4317857f060601bc180400f84b21ad435b86bd0c0e18543188271191a21da001c0590005001e024804f004600a426084c5000e0084009801d001d004e00180210046001c0248151098a013c01480128043008c0248071009e00a4537401d82de0e5a003c3950066013c0118029009229a40038a830041001e001804f004600a40248a6902a201a4038811b0326003400e8d4f0342000c0b08069001a00bc003808900620c0c31686070c3600b43cb40338006013c0118029009200340a881a11a0900b6650806b005900be0028753005e1d7c4d083170065009e0138002804b134c01b81d503b202e401f81d705ce09642a8805d00ae0a3c01286130d32094c2c484b307d611ac244405d817201b401b403f830a09642a883a5092632e435a86b70c0e1a6430a8a8d10ee048402e85d7037500de26982e704b2154435c8c9b02822a1c614857503aa075c0ec86b503ce060405c8607151a2bdc02e8040802f01f435c8ac1027a2db40c28055002d003e01f800e8007008c01b809101060204001807f012a039a001c081098a000c260807b010601fc049816f14de019c007409381021314041807f076101ee040807f00f6020c07c80918102020c03d807f015d00de040808300f601fc0578d02803f007c17780368093013c02d4015802a0122017c015005d022600a8412810f005412b4029968e00a2042caf50051020e6268028810315dc014407f88ae00a203dc45b005101c6226802880b715bc01440598ada00a2027c5590051013600a8884808f005443f4045802a2232021c0150ec500ee00a87d6806f00543ec4035802a205a019c0150e9500c600a87ac805700a45ff8036804f0b4c014401f802a0bcc3e5401b97fe00a2002c01505e9000e01480850052000c160801a8007005401580030036007c01881430296053c4e989b913d20014272802706450016014801f0036001422a8348806300ac1044005802a0e6450a8005020a286a002c0310056000c1168057003e006c0028033009e01342c9804713a6050c09c813f12ca26e402d89e88067007c00d818d0306274c09f89e88063007c00d80b50172053c4f4402b8052006c00f8455058200ac2ac8cd6803f00a45358a2b003e340c0508a24803f00a420e801b8052007c00d803112ca30ac07c403180360274515401f805229ac00dc01b0052289401a80a912ca29c45f7801f014600c200dc035003626e45348965006629a44b280050526020c4d4838b02de01ea01ac02301ce00a462680ae803700a40068cbd0e7600345f48bdb00760d1c04f809312ca02a401a8a2501c6006a01dccbd0689001601d805914de010c4f4803b008a0014085807f00e213040b6807b8036003a038c05900760114002810b00fe047c23040598052313408f803b19b5011601480a30101010e0028965026604b40938a2b13721034074403b802a00a40068005023e114453380431a2600ec0858cbd0e760d2a01dc0150052344c08d855d19aa0aac01d8ce2808700a4002896513d2331c02c4005805202140068071008602dc4dc8045023e356c06c8004808700a403d8043010102165338022810300a408f80a5023501ee006807113d2047c5158129025e274c4dc80d71ab5) (q (ReplayFast.packedGroup 3 0x3c44788003000203c40238005104e001c1fc800b11ad001e000800301e2011c0078cb915260e9412c871d0c261854303861b0c5e09bc1818301032a065c118806500950016001800101e2021a001c00300ea007a001c0010006002400881930016008c0148543002a006400d80050a1a0a92002c019024a047c143811b07de001c3f08013000a276200dc0470846013200cc7e508461faa00ac003050e0014004802300fe047c00182870016046c4eb81010fd1004601180850013000c14380230036007400c800902021fec0088039009e122c00a84cc803b029c04d87de8033008c00d8003000e00463fd87f50fd2) (ReplayFast.packedGroup 1 0x4e000400687530f2a000c03a875880071e3402187790e9e075c24380168003003403a80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20198 : (runProg 6 (evenMask 217) (s20198,get4 s20198 0) p20198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h56 h64 h78 h79 h84 h88 h93 h99 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s20198 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5422 u93 93),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1010 84),(R Z7591 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z2210 u35 35),Z3550⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5616 u106 106) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R (R Z1337 u94 94) u122 122),(R (R Z2346 u110 110) u125 125),Z3800⟩,⟨⟨Z503,(R (R (R Z5804 u56 56) u114 114) u120 120),Z503,Z503⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R u52 (R Z2689 u20 20) 52) u56 56),Z4421⟩,⟨⟨(R u7 Z710 7),Z6886,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1923 u117 117),Z3318,(R (R Z4873 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5451 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z7740 u28 28),Z1079,Z1079⟩,Z2245,Z3596⟩,⟨⟨(R u71 Z325 71),(R Z5665 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1379,Z2426,Z3858⟩,⟨⟨Z547,(R (R (R Z5840 u56 56) u114 114) u120 120),Z547,Z547⟩,(R u99 (R u65 Z1701 65) 99),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z4580 u56 56) u106 106) u120 120)⟩,⟨⟨Z783,Z6950,Z783,Z783⟩,(R u7 Z1992 7),Z3373,(R (R (R Z5219 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1169 71),Z7850,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2261,Z3663⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1430,Z2487,(R Z3995 u93 93)⟩,⟨⟨Z580,(R (R (R Z5872 u56 56) u120 120) u127 127),Z580,Z580⟩,(R u99 Z1808 99),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7141,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2054 u38 38) u56 56),Z3425,(R (R (R Z5295 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z5550 u93 93) u106 106) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u121 Z1265 121),(R Z2290 u106 106),Z3719⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5771 u56 56) u106 106) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1554,(R u52 Z2576 52),(R (R Z4303 u56 56) u120 120)⟩,⟨⟨Z599,(R Z6839 u28 28),Z599,Z599⟩,(R u52 Z1838 52),(R u121 Z3059 121),(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z7357 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u121 Z2125 121),Z3500,(R Z5377 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z7596 u28 28),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,(R u99 Z2220 99),Z3566⟩,⟨⟨(R Z270 u38 38),(R (R Z5629 u56 56) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,Z1358,(R u46 (R (R Z2370 u14 14) u38 38) 46),Z3809⟩,⟨⟨Z517,(R Z5810 u127 127),Z517,Z517⟩,(R (R Z1655 u94 94) u128 128),(R (R Z2741 u54 54) u61 61),(R Z4468 u127 127)⟩,⟨⟨(R u7 Z719 7),(R Z6890 u88 88),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u118 (R u102 Z1956 102) 118),Z3326,(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5472 u106 106) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z7754 u28 28),Z1129,Z1129⟩,Z2249,Z3613⟩,⟨⟨Z334,(R Z5670 u106 106),Z334,Z334⟩,Z1389,(R (R Z2450 u79 79) u127 127),Z3864⟩,⟨⟨Z553,(R (R Z5850 u56 56) u120 120),Z553,Z553⟩,Z1726,(R (R Z2877 u117 117) u127 127),Z4601⟩,⟨⟨(R u78 Z798 78),(R Z6996 u28 28),(R u78 Z798 78),(R u78 Z798 78)⟩,(R u99 (R u71 Z2010 71) 99),Z3380,(R (R (R Z5225 u86 86) u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5509 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1175 71),Z2268,Z3689⟩,⟨⟨(R Z386 u88 88),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z386 u88 88),(R Z386 u88 88)⟩,(R u84 Z1434 84),(R Z2502 u110 110),Z4020⟩,⟨⟨Z586,(R Z6720 u88 88),Z586,Z586⟩,(R u99 (R Z1816 u67 67) 99),(R u57 Z3021 57),(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z7217 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u102 Z2058 102),Z3441,(R Z5313 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5570 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u121 Z1277 121),Z2295,Z3747⟩,⟨⟨Z436,(R (R (R Z5780 u56 56) u106 106) u120 120),Z436,Z436⟩,Z1563,Z2626,Z4344⟩,⟨⟨(R u78 Z632 78),(R Z6845 u28 28),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u99 Z1849 99),(R u52 Z3079 52),Z4840⟩,⟨⟨(R Z938 u20 20),(R Z7448 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u46 Z2141 46),Z3506,(R (R Z5387 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5434,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1044,Z7655,Z1044,Z1044⟩,(R u99 Z2230 99),Z3572⟩,⟨⟨(R u7 Z306 7),(R (R Z5644 u56 56) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1369,Z2407,Z3824⟩,⟨⟨Z529,(R Z5816 u127 127),Z529,Z529⟩,Z1659,Z2839,(R Z4555 u106 106)⟩,⟨⟨(R u7 Z725 7),Z6895,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u102 Z1963 102),Z3341,(R (R (R Z4898 u56 56) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5480 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),(R Z7767 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2253,Z3619⟩,⟨⟨(R u7 Z338 7),(R (R Z5677 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1393,Z2454,Z3880⟩,⟨⟨Z561,(R (R (R (R Z5857 u56 56) u114 114) u117 117) u120 120),Z561,Z561⟩,(R (R Z1762 u106 106) u114 114),(R u57 Z2947 57),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨Z803,(R Z7084 u88 88),Z803,Z803⟩,(R u71 Z2018 71),Z3386,(R (R Z5246 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5516 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1203 u20 20),Z2276,Z3694⟩,⟨⟨(R u1 Z396 1),(R Z5754 u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1438 84),Z2507,Z4043⟩,⟨⟨Z591,(R Z6769 u28 28),Z591,Z591⟩,(R u52 Z1830 52),(R u57 Z3031 57),(R Z4782 u86 86)⟩,⟨⟨(R u65 Z856 65),(R Z7248 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2074,Z3447,(R Z5327 u93 93)⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z5580 u93 93) u127 127),(R Z189 u67 67),(R Z189 u67 67)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2308,Z3756⟩,⟨⟨Z456,(R (R (R (R Z5787 u56 56) u106 106) u120 120) u127 127),Z456,Z456⟩,Z1584,(R u99 Z2658 99),(R Z4368 u127 127)⟩,⟨⟨(R u78 Z683 78),Z6858,(R u78 Z683 78),(R u78 Z683 78)⟩,Z1859,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4847⟩,⟨⟨(R u84 Z947 84),Z7503,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2151,Z3524,(R (R (R Z5405 u56 56) u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5441,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R Z7701 u88 88),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,Z2238,Z3589⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1375,Z2415,Z3835⟩,⟨⟨(R Z543 u67 67),(R (R Z5829 u56 56) u120 120),(R Z543 u67 67),(R Z543 u67 67)⟩,(R u65 Z1694 65),(R Z2847 u56 56),(R (R Z4567 u106 106) u114 114)⟩,⟨⟨Z777,Z6900,Z777,Z777⟩,Z1977,Z3355,(R Z5206 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5496 u56 56) u114 114) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),Z7795,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2257,Z3635⟩,⟨⟨(R u7 Z342 7),(R Z5689 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u84 Z1425 84),Z2463,Z3884⟩,⟨⟨Z576,(R (R Z5866 u56 56) u120 120),Z576,Z576⟩,(R u99 Z1797 99),(R u121 Z2957 121),Z4668⟩,⟨⟨(R u1 Z814 1),(R Z7132 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2023 71),Z3415,(R (R Z5275 u86 86) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5531 u93 93) u127 127),Z141,Z141⟩,(R u57 Z1239 57),Z2286,Z3713⟩,⟨⟨(R u65 Z418 65),(R Z5759 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1470 u30 30) u61 61),(R u121 Z2547 121),(R (R Z4215 u86 86) u106 106)⟩,⟨⟨Z595,(R Z6795 u88 88),Z595,Z595⟩,(R u52 Z1834 52),(R u121 Z3046 121),(R (R Z4810 u56 56) u120 120)⟩,⟨⟨Z884,Z7264,Z884,Z884⟩,(R u57 Z2089 57),Z3472,(R Z5351 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5592 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1317,Z2336,Z3778⟩,⟨⟨(R u78 Z483 78),Z5794,(R u78 Z483 78),(R u78 Z483 78)⟩,(R (R Z1604 u79 79) u127 127),(R u52 Z2669 52),(R Z4396 u93 93)⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z6874,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,(R Z1893 u38 38),Z3231,(R (R (R Z4865 u56 56) u106 106) u120 120)⟩,⟨⟨(R Z969 u67 67),(R Z7568 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2190,Z3534,(R (R Z5415 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5424 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1017 84) u88 88),(R Z7592 u28 28),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,Z2212,Z3551⟩,⟨⟨Z247,Z5620,Z247,Z247⟩,(R (R Z1339 u94 94) u122 122),(R u62 (R u46 Z2351 46) 62),Z3801⟩,⟨⟨Z512,(R (R Z5806 u114 114) u127 127),Z512,Z512⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u52 (R Z2691 u20 20) 52) u56 56),(R Z4431 u106 106)⟩,⟨⟨(R u7 Z713 7),Z6887,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u102 Z1951 102),Z3320,Z4874⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5452,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z7742 u28 28),Z1082,Z1082⟩,Z2246,Z3609⟩,⟨⟨(R u71 Z326 71),(R (R Z5666 u106 106) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1384,Z2428,Z3859⟩,⟨⟨Z548,(R (R Z5844 u56 56) u120 120),Z548,Z548⟩,(R u65 Z1703 65),(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4583 u106 106)⟩,⟨⟨(R u78 Z795 78),(R Z6961 u28 28),(R u78 Z795 78),(R u78 Z795 78)⟩,(R u7 Z1993 7),Z3375,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5506 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1171 71),Z2262,Z3665⟩,⟨⟨(R u71 Z365 71),(R Z5696 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1431 84),Z2489,(R Z3996 u93 93)⟩,⟨⟨Z581,Z6713,Z581,Z581⟩,(R u99 (R Z1813 u67 67) 99),Z3018,(R (R (R Z4711 u56 56) u117 117) u120 120)⟩,⟨⟨(R u65 Z843 65),Z7203,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2055 u56 56),Z3427,(R (R (R (R Z5300 u56 56) u86 86) u114 114) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z5556 u56 56) u93 93) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u121 Z1270 121),(R Z2291 u106 106),Z3722⟩,⟨⟨(R u65 Z428 65),(R Z5772 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1557,(R (R Z2585 u54 54) u58 58),Z4307⟩,⟨⟨(R Z620 u14 14),(R Z6842 u28 28),(R Z620 u14 14),(R Z620 u14 14)⟩,(R u99 Z1845 99),(R u121 Z3060 121),(R (R Z4835 u56 56) u120 120)⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z7359 u28 28),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R u121 Z2126 121),Z3501,(R (R (R Z5379 u56 56) u106 106) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5429 u93 93),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z7601,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,Z2222,Z3568⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R (R Z5635 u56 56) u120 120),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,(R Z1363 u28 28),Z2401,Z3818⟩,⟨⟨Z518,(R (R (R Z5811 u56 56) u117 117) u120 120),Z518,Z518⟩,(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R Z2744 u54 54) u61 61),(R Z4473 u106 106)⟩,⟨⟨(R u7 Z720 7),(R Z6891 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u102 Z1957 102),Z3328,Z4887⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5476,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R Z7759 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2250,Z3614⟩,⟨⟨(R u7 Z335 7),(R (R Z5671 u106 106) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1390,(R (R Z2451 u79 79) u127 127),Z3866⟩,⟨⟨Z555,(R (R (R Z5851 u56 56) u120 120) u127 127),Z555,Z555⟩,(R Z1734 u38 38),(R u57 Z2940 57),(R (R Z4609 u56 56) u120 120)⟩,⟨⟨(R u78 Z799 78),Z7001,(R u78 Z799 78),(R u78 Z799 78)⟩,(R u71 Z2012 71),Z3382,(R (R (R Z5234 u86 86) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5511 u93 93) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1177 u88 88),Z2273,Z3690⟩,⟨⟨Z387,(R (R Z5704 u117 117) u127 127),Z387,Z387⟩,(R u84 Z1435 84),(R (R Z2503 u110 110) u128 128),(R Z4027 u114 114)⟩,⟨⟨Z587,(R Z6738 u28 28),Z587,Z587⟩,(R u99 (R Z1817 u67 67) 99),(R u57 Z3022 57),(R Z4771 u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z7227 u88 88),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u102 Z2067 102),Z3443,Z5314⟩⟩,⟨⟨⟨Z185,(R (R (R (R Z5574 u56 56) u93 93) u114 114) u120 120),Z185,Z185⟩,(R Z1282 u93 93),(R u46 Z2296 46),Z3750⟩,⟨⟨Z440,(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),Z440,Z440⟩,Z1566,(R u99 Z2651 99),(R (R Z4359 u56 56) u120 120)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6848,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R u99 Z1851 99),(R (R (R Z3094 u28 28) u58 58) u64 64),Z4842⟩,⟨⟨(R Z940 u20 20),(R Z7449 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u46 Z2143 46),Z3517,(R Z5389 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5437 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z7656,Z1046,Z1046⟩,(R u99 Z2232 99),Z3574⟩,⟨⟨(R u7 Z310 7),(R Z5646 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1370,Z2409,Z3825⟩,⟨⟨Z535,(R (R Z5820 u56 56) u120 120),Z535,Z535⟩,(R u1 Z1666 1),Z2840,(R Z4556 u106 106)⟩,⟨⟨Z758,Z6896,Z758,Z758⟩,(R u118 (R u102 Z1966 102) 118),Z3351,(R (R Z4901 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5482 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z7772,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2254,Z3620⟩,⟨⟨(R u7 Z339 7),Z5678,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1421,(R u46 Z2458 46),Z3881⟩,⟨⟨Z564,(R (R (R Z5860 u56 56) u114 114) u120 120),Z564,Z564⟩,(R u99 Z1792 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4648 u127 127)⟩,⟨⟨Z804,(R Z7097 u28 28),Z804,Z804⟩,(R u71 Z2019 71),Z3388,(R (R Z5257 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1205 u20 20) u56 56),Z2277,Z3696⟩,⟨⟨(R u1 Z398 1),(R Z5756 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1440 84),(R u57 Z2509 57),(R Z4048 u127 127)⟩,⟨⟨Z592,Z6771,Z592,Z592⟩,Z1831,(R u57 Z3032 57),(R (R Z4796 u56 56) u120 120)⟩,⟨⟨Z864,(R Z7252 u28 28),Z864,Z864⟩,(R Z2081 u120 120),Z3469,(R (R (R Z5337 u56 56) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1312 u28 28) u58 58),Z2310,Z3757⟩,⟨⟨(R Z462 u14 14),(R (R Z5788 u106 106) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R Z1600 u79 79) u93 93),(R u99 Z2659 99),(R Z4372 u93 93)⟩,⟨⟨(R u78 Z689 78),Z6859,(R u78 Z689 78),(R u78 Z689 78)⟩,(R Z1870 u116 116),(R (R Z3120 u122 122) u128 128),(R Z4859 u106 106)⟩,⟨⟨(R u84 Z950 84),(R Z7513 u88 88),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u46 Z2154 46),Z3527,(R (R Z5407 u114 114) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5444 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R Z7736 u28 28),(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R (R Z1073 u86 86) u93 93) u117 117)⟩,Z2242,Z3591⟩,⟨⟨(R u71 Z318 71),(R Z5652 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1376,Z2418,Z3837⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5835 u56 56) u120 120),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,(R u65 Z1695 65),(R Z2848 u56 56),(R (R Z4575 u106 106) u117 117)⟩,⟨⟨(R Z779 u14 14),Z6903,(R Z779 u14 14),(R Z779 u14 14)⟩,(R u7 Z1981 7),Z3357,(R (R Z5208 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5498 u114 114) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),Z7803,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2258,Z3637⟩,⟨⟨(R u7 Z343 7),(R (R Z5690 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1427,(R u46 Z2465 46),Z3885⟩,⟨⟨Z577,(R (R (R Z5867 u56 56) u120 120) u127 127),Z577,Z577⟩,(R u99 Z1799 99),(R u121 Z2961 121),(R Z4672 u127 127)⟩,⟨⟨(R u1 Z817 1),(R Z7133 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2030,Z3417,(R Z5277 u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z5545 u93 93) u106 106) u114 114),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u57 Z1242 57),Z2287,Z3715⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1471 u30 30) u61 61),(R u121 Z2548 121),(R Z4221 u86 86)⟩,⟨⟨Z596,(R Z6808 u28 28),Z596,Z596⟩,(R u52 Z1835 52),(R u121 Z3047 121),(R Z4812 u127 127)⟩,⟨⟨(R Z885 u20 20),Z7291,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u57 Z2097 57),Z3489,(R (R Z5360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5595 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1322,(R (R Z2342 u110 110) u125 125),Z3780⟩,⟨⟨(R Z490 u106 106),Z5797,(R Z490 u106 106),(R Z490 u106 106)⟩,(R (R (R Z1605 u79 79) u93 93) u127 127),(R u52 Z2674 52),(R (R Z4399 u93 93) u114 114)⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z6875,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,(R Z1894 u38 38),(R (R Z3232 u61 61) u64 64),(R Z4866 u106 106)⟩,⟨⟨(R u84 Z998 84),(R (R Z7578 u28 28) u88 88),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2193,Z3545,(R (R (R Z5416 u56 56) u120 120) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5425 u93 93) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z7593 u28 28),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,(R Z2213 u35 35),Z3563⟩,⟨⟨(R Z268 u14 14),(R (R Z5622 u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,(R (R Z1340 u94 94) u122 122),(R u62 (R u46 Z2354 46) 62),Z3803⟩,⟨⟨Z514,(R (R Z5808 u56 56) u120 120),Z514,Z514⟩,Z1638,Z2735,Z4441⟩,⟨⟨(R u7 Z714 7),Z6888,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u118 (R u102 Z1953 102) 118),Z3321,(R Z4877 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5453 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z7743 u28 28),Z1088,Z1088⟩,Z2247,Z3610⟩,⟨⟨(R u71 Z332 71),(R (R Z5668 u106 106) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1386,Z2432,Z3860⟩,⟨⟨Z550,(R (R (R Z5847 u56 56) u117 117) u120 120),Z550,Z550⟩,(R u65 Z1704 65),(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4584 u106 106)⟩,⟨⟨(R u78 Z796 78),Z6973,(R u78 Z796 78),(R u78 Z796 78)⟩,(R u7 Z1997 7),Z3376,(R (R Z5221 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1172 71),Z2266,Z3666⟩,⟨⟨(R u71 Z367 71),(R (R Z5697 u114 114) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1432,Z2498,Z3997⟩,⟨⟨Z582,Z6717,Z582,Z582⟩,(R u99 (R Z1814 u67 67) 99),(R u57 Z3019 57),(R Z4715 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z7204 u88 88),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2056 u38 38) u56 56),Z3428,(R (R (R Z5304 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5558 u93 93) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u121 Z1271 121),(R Z2292 u106 106),Z3729⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z5776 u56 56) u106 106) u114 114) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1559,Z2613,(R Z4331 u106 106)⟩,⟨⟨(R Z621 u14 14),(R Z6843 u28 28),(R Z621 u14 14),(R Z621 u14 14)⟩,(R u99 Z1846 99),(R Z3069 u127 127),(R Z4837 u127 127)⟩,⟨⟨Z917,Z7372,Z917,Z917⟩,(R u121 Z2128 121),Z3503,(R (R Z5381 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5431,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1032,(R Z7634 u88 88),Z1032,Z1032⟩,(R u99 Z2224 99),Z3569⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1364 u28 28),Z2402,Z3822⟩,⟨⟨Z519,(R (R Z5814 u56 56) u120 120),Z519,Z519⟩,(R (R Z1657 u88 88) u128 128),Z2825,Z4477⟩,⟨⟨(R u7 Z722 7),Z6892,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u118 (R u102 Z1960 102) 118),Z3333,(R (R (R Z4891 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5478 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1135 7),(R Z7760 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2251,Z3615⟩,⟨⟨(R u7 Z336 7),Z5673,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1391,(R (R Z2452 u79 79) u127 127),Z3868⟩,⟨⟨Z557,(R Z5852 u127 127),Z557,Z557⟩,(R Z1735 u38 38),(R u57 Z2945 57),(R Z4620 u127 127)⟩,⟨⟨(R u78 Z800 78),(R Z7043 u28 28),(R u78 Z800 78),(R u78 Z800 78)⟩,(R u71 Z2013 71),Z3384,(R (R (R Z5244 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5512 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1184,Z2274,Z3691⟩,⟨⟨(R u1 Z389 1),(R (R Z5705 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1436,(R (R Z2504 u110 110) u128 128),(R Z4035 u117 117)⟩,⟨⟨Z589,Z6739,Z589,Z589⟩,Z1818,(R u57 Z3029 57),(R Z4776 u86 86)⟩,⟨⟨(R u65 Z853 65),Z7229,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u102 Z2069 102),Z3445,(R (R Z5324 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z5576 u93 93) u114 114) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,Z1288,(R u46 Z2299 46),Z3752⟩,⟨⟨Z443,(R (R Z5784 u106 106) u117 117),Z443,Z443⟩,Z1574,(R u99 Z2655 99),(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R u78 Z679 78),Z6852,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u99 Z1853 99),Z3107,(R Z4843 u114 114)⟩,⟨⟨(R Z942 u20 20),Z7453,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u46 Z2147 46),Z3519,(R (R Z5394 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5438,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1049,(R (R Z7692 u28 28) u88 88),Z1049,Z1049⟩,(R u99 Z2233 99),Z3575⟩,⟨⟨(R u7 Z315 7),(R Z5648 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1372,Z2412,Z3830⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5821,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,(R u99 (R u65 Z1689 65) 99),Z2842,(R Z4560 u106 106)⟩,⟨⟨Z764,Z6897,Z764,Z764⟩,(R u118 (R u102 Z1969 102) 118),Z3352,(R (R (R Z4902 u56 56) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5485 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),Z7787,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2255,Z3632⟩,⟨⟨(R u7 Z340 7),(R (R Z5684 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u84 Z1422 84),Z2459,Z3882⟩,⟨⟨Z573,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z573,Z573⟩,(R u99 Z1793 99),(R u121 Z2955 121),(R (R Z4661 u56 56) u120 120)⟩,⟨⟨(R Z809 u79 79),(R Z7107 u88 88),(R Z809 u79 79),(R Z809 u79 79)⟩,(R u99 (R u71 Z2021 71) 99),Z3390,(R (R Z5269 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5519 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1206 u56 56),Z2278,Z3708⟩,⟨⟨(R u1 Z402 1),(R (R Z5757 u106 106) u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1461,(R u57 Z2512 57),(R Z4191 u86 86)⟩,⟨⟨Z593,Z6774,Z593,Z593⟩,(R u52 Z1832 52),(R u57 Z3033 57),(R Z4799 u93 93)⟩,⟨⟨Z873,(R Z7253 u28 28),Z873,Z873⟩,Z2083,Z3470,(R (R Z5339 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2332,Z3763⟩,⟨⟨(R u78 Z472 78),(R Z5790 u114 114),(R u78 Z472 78),(R u78 Z472 78)⟩,(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z2661 u116 116),(R (R Z4383 u93 93) u106 106)⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z6860,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,Z1871,(R (R Z3121 u116 116) u122 122),(R Z4861 u106 106)⟩,⟨⟨(R u84 Z952 84),Z7531,(R u84 Z952 84),(R u84 Z952 84)⟩,(R Z2160 u58 58),Z3530,(R (R Z5409 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5445,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R Z7737 u28 28),(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R (R Z1074 u86 86) u93 93) u117 117)⟩,Z2243,Z3593⟩,⟨⟨(R u71 Z321 71),(R Z5663 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1377,Z2420,Z3841⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R u99 (R u65 Z1698 65) 99),(R Z2849 u56 56),(R (R (R Z4577 u56 56) u106 106) u120 120)⟩,⟨⟨(R Z780 u14 14),Z6905,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u7 Z1986 7),Z3359,(R Z5209 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5500 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),Z7808,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2259,Z3641⟩,⟨⟨(R u7 Z344 7),Z5691,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1428 84),Z2472,Z3886⟩,⟨⟨Z578,(R Z5868 u127 127),Z578,Z578⟩,(R u99 Z1803 99),(R u121 Z2962 121),(R (R (R Z4683 u56 56) u114 114) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7137,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2052 u38 38),Z3422,(R (R (R Z5282 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),Z163,Z163⟩,(R u57 Z1248 57),Z2288,Z3716⟩,⟨⟨(R u65 Z422 65),(R Z5766 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1472 u30 30) u61 61),(R (R Z2556 u114 114) u117 117),(R Z4247 u86 86)⟩,⟨⟨Z597,(R Z6818 u88 88),Z597,Z597⟩,Z1836,(R u121 Z3048 121),(R Z4813 u93 93)⟩,⟨⟨(R Z887 u20 20),(R Z7322 u28 28),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u121 Z2121 121),Z3491,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5597 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1328,(R (R Z2344 u110 110) u125 125),Z3783⟩,⟨⟨Z493,(R (R Z5799 u56 56) u120 120),Z493,Z493⟩,Z1606,(R u52 Z2680 52),(R Z4415 u93 93)⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z6884,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,(R Z1895 u38 38),(R (R Z3233 u61 61) u64 64),Z4869⟩,⟨⟨(R u84 Z999 84),(R Z7588 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,Z2196,Z3546,(R Z5419 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5426 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z7594 u28 28),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,(R u99 Z2217 99),Z3564⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z5624 u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,Z1341,(R u62 (R u46 Z2360 46) 62),Z3806⟩,⟨⟨Z515,Z5809,Z515,Z515⟩,(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z2740 u54 54) u61 61),(R (R Z4460 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),Z6889,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u102 Z1954 102),Z3324,(R Z4879 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5470 u56 56) u106 106) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7745 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2248,Z3611⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R (R Z5669 u56 56) u106 106) u120 120),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,Z1388,(R Z2449 u79 79),Z3861⟩,⟨⟨Z551,(R Z5848 u117 117),Z551,Z551⟩,Z1712,(R (R Z2876 u120 120) u127 127),Z4596⟩,⟨⟨(R u78 Z797 78),(R Z6983 u88 88),(R u78 Z797 78),(R u78 Z797 78)⟩,(R u71 Z2007 71),Z3378,(R (R Z5222 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5508 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1174 71),Z2267,Z3670⟩,⟨⟨(R u71 Z369 71),(R (R Z5699 u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1433,(R (R Z2501 u110 110) u128 128),(R Z4011 u106 106)⟩,⟨⟨Z583,Z6719,Z583,Z583⟩,(R u99 (R Z1815 u67 67) 99),(R u57 Z3020 57),(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u65 Z847 65),Z7206,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u102 Z2057 102),Z3430,(R (R (R Z5310 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5569 u56 56) u93 93) u120 120),Z182,Z182⟩,(R u121 Z1276 121),(R Z2294 u106 106),Z3732⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5778 u106 106) u114 114) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1560,(R u52 Z2620 52),(R Z4332 u106 106)⟩,⟨⟨Z625,(R Z6844 u28 28),Z625,Z625⟩,(R u99 Z1848 99),Z3071,(R Z4839 u106 106)⟩,⟨⟨Z935,(R Z7413 u28 28),Z935,Z935⟩,(R u46 Z2137 46),Z3505,Z5385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5433 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,Z7652,Z1038,Z1038⟩,(R u99 Z2226 99),Z3570⟩,⟨⟨(R u7 Z304 7),(R (R Z5642 u114 114) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1365 u28 28),Z2404,Z3823⟩,⟨⟨Z523,(R (R (R Z5815 u56 56) u120 120) u127 127),Z523,Z523⟩,(R (R (R Z1658 u88 88) u94 94) u128 128),Z2836,Z4485⟩,⟨⟨(R u7 Z723 7),Z6893,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u118 (R u102 Z1962 102) 118),Z3339,(R (R Z4895 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,Z5479,Z35,Z35⟩,⟨(R u7 Z1137 7),(R Z7765 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2252,Z3616⟩,⟨⟨(R u7 Z337 7),(R Z5676 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1392,(R (R Z2453 u79 79) u127 127),Z3875⟩,⟨⟨Z559,(R (R (R Z5854 u56 56) u114 114) u120 120),Z559,Z559⟩,(R u102 Z1739 102),(R u57 Z2946 57),Z4624⟩,⟨⟨Z802,Z7083,Z802,Z802⟩,(R u99 (R u71 Z2016 71) 99),Z3385,(R Z5245 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5515 u93 93) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1196,Z2275,Z3692⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1437 84),(R (R Z2506 u110 110) u128 128),(R (R Z4040 u56 56) u120 120)⟩,⟨⟨Z590,(R Z6754 u28 28),Z590,Z590⟩,Z1829,(R u57 Z3030 57),(R (R (R Z4781 u56 56) u86 86) u120 120)⟩,⟨⟨(R u65 Z854 65),Z7235,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u102 Z2071 102),Z3446,(R Z5326 u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u46 Z2300 46),Z3754⟩,⟨⟨Z454,(R (R (R Z5786 u56 56) u106 106) u120 120),Z454,Z454⟩,Z1579,(R u99 Z2656 99),Z4363⟩,⟨⟨(R u78 Z680 78),Z6857,(R u78 Z680 78),(R u78 Z680 78)⟩,Z1857,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4846 u56 56) u120 120)⟩,⟨⟨Z943,(R Z7491 u28 28),Z943,Z943⟩,(R u46 Z2149 46),Z3521,(R (R Z5400 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5440 u56 56) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z7693 u28 28) u88 88),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R u99 Z2235 99),Z3579⟩,⟨⟨(R u7 Z316 7),(R (R Z5650 u56 56) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1373,Z2413,Z3833⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R (R Z5825 u56 56) u114 114) u120 120),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,(R u65 Z1692 65),Z2843,(R Z4564 u106 106)⟩,⟨⟨Z775,Z6898,Z775,Z775⟩,(R (R u102 Z1972 102) u110 110),Z3353,(R (R (R Z5205 u56 56) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5491 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),Z7791,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2256,Z3633⟩,⟨⟨(R u7 Z341 7),Z5685,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1423,Z2461,Z3883⟩,⟨⟨Z574,(R (R (R Z5863 u56 56) u117 117) u120 120),Z574,Z574⟩,(R u99 Z1794 99),(R u121 Z2956 121),(R (R Z4664 u56 56) u120 120)⟩,⟨⟨Z811,(R Z7128 u28 28),Z811,Z811⟩,(R u99 (R u71 Z2022 71) 99),Z3413,(R (R (R (R Z5274 u56 56) u86 86) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1207 u20 20) u56 56),Z2285,Z3712⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5758 u56 56) u106 106) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1469 u30 30) u61 61),(R u57 Z2518 57),(R (R Z4199 u86 86) u93 93)⟩,⟨⟨Z594,Z6794,Z594,Z594⟩,Z1833,(R u57 Z3034 57),Z4800⟩,⟨⟨Z882,Z7261,Z882,Z882⟩,(R u57 Z2086 57),Z3471,(R (R Z5349 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5586 u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1316,Z2334,Z3776⟩,⟨⟨(R u78 Z478 78),(R (R Z5793 u56 56) u120 120),(R u78 Z478 78),(R u78 Z478 78)⟩,(R (R (R Z1603 u79 79) u93 93) u127 127),(R u52 Z2668 52),(R (R Z4384 u93 93) u106 106)⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z6869,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,Z1885,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4862 u106 106) u114 114)⟩,⟨⟨Z961,Z7535,Z961,Z961⟩,Z2189,Z3531,(R (R (R Z5412 u56 56) u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5446,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z7738 u28 28),Z1077,Z1077⟩,Z2244,Z3594⟩,⟨⟨(R u71 Z322 71),(R Z5664 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1378,Z2423,Z3854⟩,⟨⟨Z546,(R Z5837 u127 127),Z546,Z546⟩,(R u99 (R u65 Z1700 65) 99),(R Z2850 u56 56),(R (R (R Z4579 u56 56) u106 106) u120 120)⟩,⟨⟨(R Z782 u14 14),(R Z6906 u88 88),(R Z782 u14 14),(R Z782 u14 14)⟩,(R u7 Z1987 7),Z3372,(R Z5214 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5502 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1167 71),Z7809,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2260,Z3661⟩,⟨⟨(R u71 Z361 71),(R Z5693 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u84 Z1429 84),Z2485,(R Z3983 u86 86)⟩,⟨⟨Z579,(R (R (R Z5869 u56 56) u117 117) u120 120),Z579,Z579⟩,(R u99 Z1805 99),(R u121 Z2963 121),(R (R Z4697 u56 56) u120 120)⟩,⟨⟨(R u1 Z827 1),Z7140,(R u1 Z827 1),(R u1 Z827 1)⟩,(R (R Z2053 u38 38) u56 56),Z3424,(R Z5283 u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5549 u93 93) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u57 Z1254 57),(R Z2289 u106 106),Z3718⟩,⟨⟨(R u65 Z424 65),(R (R Z5770 u106 106) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1553,(R u52 Z2564 52),(R Z4275 u106 106)⟩,⟨⟨Z598,Z6820,Z598,Z598⟩,(R u52 Z1837 52),(R u121 Z3058 121),(R (R (R Z4823 u56 56) u93 93) u120 120)⟩,⟨⟨(R u84 Z892 84),(R Z7354 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u121 Z2123 121),Z3498,(R Z5373 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5614 u56 56) u106 106) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2345 u110 110) u125 125),Z3799⟩,⟨⟨Z499,Z5800,Z499,Z499⟩,Z1614,(R (R u52 (R Z2688 u20 20) 52) u56 56),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6885,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u102 Z1902 102),(R (R Z3234 u61 61) u64 64),Z4871⟩,⟨⟨(R u84 Z1004 84),(R Z7589 u28 28),(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2202,Z3547,(R (R Z5421 u93 93) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20198 ok20198)
