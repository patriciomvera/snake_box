import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s36131 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227925) (lf 7305604288900155785236) (lf 90117)) (node (lf 6375858207) (lf 102263641899066) (lf 8781695121958818873412) (lf 6375858207)) (node (lf 12953575583) (lf 9372062976718496792620) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 101166210785318) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 9740205152082650513412) (lf 3440961) (lf 1071975468637208598) (lf 9740205152082650513412)) (node (lf 94569074278532) (lf 126450683002891) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163408068740) (lf 9150503897146556252218) (lf 112163408068740) (lf 112163408068740)) (node (lf 131407143526567) (lf 7453115184498247565320) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3457393) (lf 999917875270238240) (lf 3288604689)) (node (lf 8707709976289488486564) (lf 8043681221830785957916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698504387) (lf 1117004865827668044) (lf 14698504387) (lf 14698504387)) (node (lf 7449944113) (lf 828759097586614280) (lf 7449944113) (lf 7449944113))) (node (node (lf 972865490509791368) (lf 102258474024971) (lf 118759605223466) (lf 972865490509791368)) (node (lf 12819308695) (lf 1144026463994478632) (lf 12819308695) (lf 12819308695)) (node (lf 119860928987282) (lf 1103466580496564236) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105565) (lf 8191048000041778364428) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1138823) (lf 3473693) (lf 1044936278552674324) (lf 1138823)) (node (lf 10625612834976808796176) (lf 1008911876090232843) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1441187619047604256) (lf 981894675969933364) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890961617) (lf 1103503966308384816) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 828755800259641370) (lf 80999653353768227677749252)) (node (lf 57727649128487) (lf 1035951066443415563) (lf 57727649128487) (lf 57727649128487)) (node (lf 127007486173379) (lf 918839882737614912) (lf 127007486173379) (lf 127007486173379)) (node (lf 7047274569) (lf 5903633718300100444168) (lf 7047274569) (lf 7047274569))) (node (node (lf 5570224147) (lf 3219847) (lf 114361558663204) (lf 5570224147)) (node (lf 11879702699) (lf 1144000075715608604) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323589) (lf 139646433263700) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007267) (lf 7453340364479616499720) (lf 2007267) (lf 2007267))) (node (node (lf 120409073885339) (lf 126450682626059) (lf 8191237171017337569328) (lf 120409073885339)) (node (lf 1107989973884518550) (lf 1117012562409111592) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1794139) (lf 1103475377126588436) (lf 1794139) (lf 1794139)) (node (lf 141304358887615) (lf 8191102043237306908684) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1409392645) (lf 3195179) (lf 7305604289999667413014) (lf 1409392645)) (node (lf 15101075617) (lf 109960223293512) (lf 15101075617) (lf 15101075617)) (node (lf 9445602263833815416992) (lf 136347495596084) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892579) (lf 1103509465208782916) (lf 1892579) (lf 1892579))) (node (node (lf 7527046286980775231620) (lf 3408215) (lf 972886381498515482) (lf 7527046286980775231620)) (node (lf 12550774955) (lf 1144050653854679160) (lf 12550774955) (lf 12550774955)) (node (lf 110514274869385) (lf 1116998268758032448) (lf 110514274869385) (lf 110514274869385)) (node (lf 16644907208) (lf 972862191034384392) (lf 16644907208) (lf 16644907208))) (node (node (lf 10182981046450943836164) (lf 9060024331) (lf 8781442903887011250214) (lf 10182981046450943836164)) (node (lf 35737416605737) (lf 119852807651368) (lf 35737416605737) (lf 35737416605737)) (node (lf 6375989319) (lf 1117012562409193562) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543))) (node (node (lf 1279038238836817932) (lf 105562176487476) (lf 114362364133444) (lf 1279038238836817932)) (node (lf 103916399648923) (lf 94564711301164) (lf 103916399648923) (lf 103916399648923)) (node (lf 999920078253867162) (lf 114359276576790) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1157564758855778496) (lf 8560081960708442816524) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 7231862348606289805445) (lf 3473717) (lf 972874286601994262) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 5772050443) (lf 12013854883) (lf 12013854883)) (node (lf 42336097181763) (lf 1144037459110920244) (lf 42336097181763) (lf 42336097181763)) (node (lf 61029942616103) (lf 134705745363048) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302667) (lf 3514795) (lf 972874287273082912) (lf 1302667)) (node (lf 103915728511147) (lf 774704904525938716) (lf 103915728511147) (lf 103915728511147)) (node (lf 7969930299079227113608) (lf 1008916274136924232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906480301) (lf 828752500516749320) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416458903) (lf 85767544340491) (lf 936857585284857894) (lf 12416458903)) (node (lf 3959857203) (lf 105559827677224) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556937) (lf 1103469878763061256) (lf 123709085556937) (lf 123709085556937)) (node (lf 206716307161204) (lf 6272568601973985820684) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 6936696433977169445004) (lf 136348502523956) (lf 130855843856494) (lf 6936696433977169445004)) (node (lf 864795044787617948) (lf 900814490185564204) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825498701903) (lf 909815093511405600) (lf 69825498701903) (lf 69825498701903)) (node (lf 3260681) (lf 8191246158425383026700) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 155659) (lf 3277079) (lf 828752501322055700) (lf 155659)) (node (lf 14966595743) (lf 1116994970222805003) (lf 999917877820375110) (lf 14966595743)) (node (lf 12819325103) (lf 102261292744756) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915530023070) (lf 134704671277094) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 1138699) (lf 3547567) (lf 7231844337501482516506) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 139646433148939) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630151028807) (lf 1116994970223034426) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940557) (lf 3359091) (lf 936839992964333604) (lf 14026940557)) (node (lf 8707709976289488437388) (lf 9150485866255372320796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 182524098199620) (lf 9372062994310682837068) (lf 182524098199620) (lf 182524098199620)) (node (lf 202317522337840) (lf 7453277314084833198088) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 972878685320413320) (lf 109960223064104) (lf 936857585553293354) (lf 972878685320413320)) (node (lf 12819259559) (lf 6711574568) (lf 12819259559) (lf 12819259559)) (node (lf 1531287650685190164) (lf 134702523580428) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2007229) (lf 7231844329804901122060) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1204363) (lf 3211553) (lf 972885281584218132) (lf 1204363)) (node (lf 106113677910173) (lf 1035933474257109003) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 1117002666804314164) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441441) (lf 134703463465030) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 112709673787525) (lf 3391821) (lf 7453277323980437848090) (lf 112709673787525)) (node (lf 57727112224777) (lf 1144037459110920203) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035941177416278150) (lf 1035933474257272896) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7047258185) (lf 828744803935240200) (lf 7047258185) (lf 7047258185))) (node (node (lf 10403111059) (lf 3441021) (lf 936857585150640164) (lf 10403111059)) (node (lf 11745452199) (lf 864785690750451752) (lf 11745452199) (lf 11745452199)) (node (lf 121509793800333) (lf 1117012562409111638) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023635) (lf 8191237149027105013768) (lf 2023635) (lf 2023635))) (node (node (lf 6862900449933387776138) (lf 139647037456424) (lf 8781541988576371720240) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 1117015860944044072) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224209946) (lf 1103489670777962516) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140203773386943) (lf 7305676342096147333132) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 8560009908611962896406) (lf 4630683653)) (node (lf 2617548835) (lf 1117002668079775816) (lf 2617548835) (lf 2617548835)) (node (lf 6644342851) (lf 6711590964) (lf 6644342851) (lf 6644342851)) (node (lf 1859747) (lf 999907976779907142) (lf 1859747) (lf 1859747))) (node (node (lf 647185) (lf 3391835) (lf 118761215705114) (lf 647185)) (node (lf 1417261) (lf 85765396955164) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 8043699260418551283784) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906463915) (lf 6272613635771236352008) (lf 15906463915) (lf 15906463915))) (node (node (lf 85771907383428) (lf 9060401163) (lf 909828290939273254) (lf 85771907383428)) (node (lf 4362477609) (lf 139646432870440) (lf 4362477609) (lf 4362477609)) (node (lf 14027448519) (lf 1117015860944076896) (lf 14027448519) (lf 14027448519)) (node (lf 8523800679) (lf 6272559594774731063308) (lf 8523800679) (lf 8523800679))) (node (node (lf 103914654638235) (lf 112155286732811) (lf 1071964475802632260) (lf 103914654638235)) (node (lf 102816351084699) (lf 7379562415175108132908) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 1103475377529241626) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 114361558466572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3391803) (lf 114361558548502) (lf 319495)) (node (lf 1351717) (lf 126450682986507) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1144040757645852724) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 134705745428584) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 3391845) (lf 114361558630432) (lf 1433735)) (node (lf 95119232770189) (lf 1008892084880834588) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 8265123239698251857992) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 6494001586253917896712) (lf 8523735119) (lf 8523735119))) (node (node (lf 14564139159) (lf 1008892084880637963) (lf 1044949473900167206) (lf 14564139159)) (node (lf 1466531) (lf 109956800512040) (lf 1466531) (lf 1466531)) (node (lf 1008921229322191048) (lf 134702523547656) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 136905775456473) (lf 8559964867118130970636) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117414155484147122316) (lf 139646432870411) (lf 1071984267011932264) (lf 8117414155484147122316)) (node (lf 69823350956091) (lf 9150503889449974857772) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 1103509462792863776) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195149) (lf 8191264172823892541452) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548883) (lf 3195163) (lf 936839991890591764) (lf 548883)) (node (lf 12819095703) (lf 918839882200645643) (lf 999917878088810570) (lf 12819095703)) (node (lf 140200551866527) (lf 105558888153140) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556818464) (lf 1103509463463952426) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 614411) (lf 3211591) (lf 7305649328194964455450) (lf 614411)) (node (lf 11745419427) (lf 1035947767908483083) (lf 11745419427) (lf 11745419427)) (node (lf 98530627489893313900199942) (lf 1116994970223149114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 828743704423596040) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14027071633) (lf 3375481) (lf 828759099465662500) (lf 14027071633)) (node (lf 4228259887) (lf 85768618557468) (lf 4228259887) (lf 4228259887)) (node (lf 114912724082885) (lf 136347495612500) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 882806691161735176) (lf 974947) (lf 974947))) (node (node (lf 85231410240267290920763402) (lf 119856096297000) (lf 114361558761520) (lf 85231410240267290920763402)) (node (lf 16577454247) (lf 123151745466408) (lf 16577454247) (lf 16577454247)) (node (lf 12618104422856248672326) (lf 134704671064076) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153055660864929980) (lf 828752500785184780) (lf 1153055660864929980) (lf 1153055660864929980)))) (node (node (node (lf 1597587) (lf 3227941) (lf 972886381095862292) (lf 1597587)) (node (lf 10805813393) (lf 1144019866924613643) (lf 10805813393) (lf 10805813393)) (node (lf 106115288670369) (lf 1008918473160097844) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191840) (lf 16443441336) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 95118293049477) (lf 3539277) (lf 891813891624452122) (lf 95118293049477)) (node (lf 32438747504683) (lf 136347495727115) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 105559827857472) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032745) (lf 936831194992132104) (lf 8121032745) (lf 8121032745))) (node (node (lf 14161240211) (lf 3359103) (lf 1044949473765949476) (lf 14161240211)) (node (lf 16040452263) (lf 1008900880973791272) (lf 16040452263) (lf 16040452263)) (node (lf 8707800064226900869260) (lf 136347495727190) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1728691) (lf 8560181037701221892104) (lf 1728691) (lf 1728691))) (node (node (lf 8043618172539877081226) (lf 864785690750451723) (lf 8781695110963702595632) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 1117019159478976552) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350171) (lf 1103509461987557396) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708313116862) (lf 8781415867995595816972) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 11074084997) (lf 3522861) (lf 828753600967917590) (lf 11074084997)) (node (lf 3422871587) (lf 981896874993221643) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1008926169741606964) (lf 14161584323) (lf 14161584323)) (node (lf 13134604255219359170628) (lf 134704134701130) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 647199) (lf 3539291) (lf 7305649331493499338784) (lf 647199)) (node (lf 26941055082509) (lf 981870486713860124) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455598217) (lf 9371864833728054919240) (lf 114912455598217) (lf 114912455598217)) (node (lf 15235375275) (lf 7231844327605877866504) (lf 15235375275) (lf 15235375275))) (node (node (lf 1252047977422446598) (lf 85765396856843) (lf 1044936279760633894) (lf 1252047977422446598)) (node (lf 106114751766673) (lf 102261292744744) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 9372063005305799114848) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572230805) (lf 5771788299) (lf 999907981276201030) (lf 121506572230805)) (node (lf 846779546229620890) (lf 864785693166534700) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101304989) (lf 114359545012250) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 7453340366678639755276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 3522875) (lf 8560172038198548529174) (lf 1368199)) (node (lf 55528894308389) (lf 139646433132555) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926090784102505085681668) (lf 9150449853951027707962) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608643239) (lf 5460866824533992112136) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695919) (lf 3539301) (lf 936856485370560544) (lf 1695919)) (node (lf 103915728511141) (lf 8043618171436002656284) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175256455500821782538) (lf 1008916274405441608) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 17114718439) (lf 7305658325498614562824) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416360585) (lf 1116978477548142603) (lf 8560289140584953397286) (lf 12416360585)) (node (lf 1387172460461703204) (lf 109957874253864) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322158224) (lf 1103492968507588616) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 136904835801273) (lf 6493947545257412608012) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846487) (lf 900822184887795723) (lf 118761216000062) (lf 2214846487)) (node (lf 11732417495893935505438) (lf 8265123224305089069100) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195727) (lf 134702523777060) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 999917873928060940) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3326235) (lf 7305703368091958116372) (lf 1138821)) (node (lf 53328528793629) (lf 105558888153099) (lf 1071984268622545000) (lf 53328528793629)) (node (lf 1581121) (lf 1116998268757737524) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 1103489672657010736) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1663115) (lf 3342663) (lf 7305658335394219212826) (lf 1663115)) (node (lf 26940786663461) (lf 1144034160575987723) (lf 26940786663461) (lf 26940786663461)) (node (lf 98531217821735768159698950) (lf 900825484362317888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274597) (lf 972858892499451912) (lf 7047274597) (lf 7047274597))) (node (node (lf 1543675923) (lf 3473785) (lf 8191147092427720228900) (lf 1543675923)) (node (lf 7449468971) (lf 9150566931048665137180) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 123152013983828) (lf 121509793849541) (lf 121509793849541)) (node (lf 811059) (lf 118759604944904) (lf 811059) (lf 811059))) (node (node (lf 102815008792731) (lf 9060515880) (lf 1071957878195994672) (lf 102815008792731)) (node (lf 1107989974287270054) (lf 139646433148968) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 15101272265) (lf 1103464382010146836) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884563640382) (lf 7231871351402665394188) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 872488965) (lf 3260711) (lf 118761215655956) (lf 872488965)) (node (lf 123705863938193) (lf 109960223162440) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545776) (lf 119852807913524) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1859683) (lf 1103509464806129726) (lf 1859683) (lf 1859683))) (node (node (lf 6346382602072256233604) (lf 3473749) (lf 7305793443383040573466) (lf 6346382602072256233604)) (node (lf 102816082665643) (lf 1117019160485757030) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477237857281687560) (lf 9150566950839874437184) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 136355080093896) (lf 5903651732698609958920) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 46732801122323) (lf 3473791) (lf 828759099599880230) (lf 46732801122323)) (node (lf 26941189365801) (lf 105557411659816) (lf 26941189365801) (lf 26941189365801)) (node (lf 1695823) (lf 1008926170010091610) (lf 1695823) (lf 1695823)) (node (lf 958565) (lf 999917873659625480) (lf 958565) (lf 958565))) (node (node (lf 15944730714125) (lf 1035922479140667403) (lf 114361961480254) (lf 15944730714125)) (node (lf 1414164371814563866) (lf 900814488306352172) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 122610245066907) (lf 1103473178237517846) (lf 122610245066907) (lf 122610245066907)) (node (lf 17249067201) (lf 7453277316283856453644) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 13221601413) (lf 3309873) (lf 7231916392896497319958) (lf 13221601413)) (node (lf 11476967587) (lf 1035940071326973963) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1144034160575987764) (lf 15235342531) (lf 15235342531)) (node (lf 13134604255219358924836) (lf 1103509465611436106) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1187975) (lf 3375457) (lf 8191102054232423186464) (lf 1187975)) (node (lf 1351106279510458380) (lf 1144000075715117084) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311039013001) (lf 109957874352200) (lf 119311039013001) (lf 119311039013001)) (node (lf 129757540335786) (lf 8191075019440519381000) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10671546515) (lf 900805692213133323) (lf 936856485773213734) (lf 10671546515)) (node (lf 864788446912544912) (lf 105558753935400) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 9372063008604333998182) (lf 16040845519) (lf 16040845519)) (node (lf 2023655) (lf 972858892767887372) (lf 2023655) (lf 2023655))) (node (node (lf 103914654638221) (lf 123154631229492) (lf 118760813297738) (lf 103914654638221)) (node (lf 12685107357) (lf 900814489111822380) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034767) (lf 134702523744288) (lf 53332690034767) (lf 53332690034767)) (node (lf 3383707) (lf 8560172032700990390284) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40134926016521) (lf 3309887) (lf 118761215672342) (lf 40134926016521)) (node (lf 94569074278532) (lf 123151745466379) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163609419970) (lf 8043681238323460374586) (lf 112163609419970) (lf 112163609419970)) (node (lf 135805324288199) (lf 6124949611188743929864) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731789) (lf 3309935) (lf 936857584882204704) (lf 2214731789)) (node (lf 130304007577741) (lf 9150449837458353291292) (lf 130304007577741) (lf 130304007577741)) (node (lf 120410282221763) (lf 1117002666804543560) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718383) (lf 8560036922513145774088) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563942537) (lf 94560953106443) (lf 7453277332776530870314) (lf 14563942537)) (node (lf 12819308723) (lf 112155823800360) (lf 12819308723) (lf 12819308723)) (node (lf 6107603027) (lf 1103503963624030216) (lf 6107603027) (lf 6107603027)) (node (lf 9187586568371679461560) (lf 7305604284502109274124) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 4228112411) (lf 102263641784378) (lf 118761216049220) (lf 4228112411)) (node (lf 106115691405487) (lf 9150593961442522431532) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862815) (lf 134704671260708) (lf 140202833862815) (lf 140202833862815)) (node (lf 3260687) (lf 7305586274501646270484) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 828750302298767380) (lf 155653)) (node (lf 10805829787) (lf 102261292744715) (lf 118761216065606) (lf 10805829787)) (node (lf 17114341567) (lf 900822184887795764) (lf 17114341567) (lf 17114341567)) (node (lf 1144037465621479582) (lf 134702523793446) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 9740205152083120300038) (lf 3473729) (lf 8560289131788860375062) (lf 9740205152083120300038)) (node (lf 11544076420) (lf 136348502523990) (lf 11544076420) (lf 11544076420)) (node (lf 112163609419908) (lf 102261292957754) (lf 112163609419908) (lf 112163609419908)) (node (lf 127008828350631) (lf 972854494452875272) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9731940489) (lf 3482023) (lf 6494001601647080685604) (lf 9731940489)) (node (lf 8707655931444491223180) (lf 8265042150715703230492) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8043708269824413548682) (lf 981896875664425036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 24696963176) (lf 7010555456314998652936) (lf 24696963176) (lf 24696963176))) (node (node (lf 972878685320429716) (lf 102263909990440) (lf 999900283755282474) (lf 972878685320429716)) (node (lf 16577454265) (lf 5772050472) (lf 16577454265) (lf 16577454265)) (node (lf 1531287650685304900) (lf 1103472078054785036) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105533) (lf 8559982881516640485388) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1204359) (lf 3490077) (lf 7305766418486741418004) (lf 1204359)) (node (lf 10625756950164884652048) (lf 105562176782400) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 175926222913568) (lf 1008916274136809524) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709890896033) (lf 1103509463866605616) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000833945388945089052676) (lf 3260747) (lf 7305676349792728727578) (lf 81000833945388945089052676)) (node (lf 57727112241161) (lf 1117015861950873696) (lf 57727112241161) (lf 57727112241161)) (node (lf 927851487757353094) (lf 918839883811356736) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7047274537) (lf 6051207670890045292552) (lf 7047274537) (lf 7047274537))) (node (node (lf 10403094675) (lf 3375485) (lf 118759605174308) (lf 10403094675)) (node (lf 11879702695) (lf 9372062967922403770396) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 1144050653250650196) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 120407194820755) (lf 136348502523944) (lf 936857585955946544) (lf 120407194820755)) (node (lf 1581241) (lf 1144034160575987752) (lf 1581241) (lf 1581241)) (node (lf 52232909840411) (lf 1103478675661520916) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 8560036924712169029644) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 2483134469) (lf 3244331) (lf 972862191973908502) (lf 2483134469)) (node (lf 123708011454609) (lf 109960491728968) (lf 123708011454609) (lf 123708011454609)) (node (lf 1597507) (lf 139646433132596) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 114362497802310) (lf 15504007363) (lf 15504007363))) (node (node (lf 139275) (lf 3424599) (lf 936859783502839834) (lf 139275)) (node (lf 12550791339) (lf 1144050653250650123) (lf 12550791339) (lf 12550791339)) (node (lf 119311039013063) (lf 9372062987713613070400) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040960227) (lf 8559982879317617229832) (lf 16040960227) (lf 16040960227))) (node (node (lf 10182981059645553156100) (lf 109960223064075) (lf 855785095410728998) (lf 10182981059645553156100)) (node (lf 3288703017) (lf 123151745187880) (lf 3288703017) (lf 3288703017)) (node (lf 7449731143) (lf 1144034160576069722) (lf 7449731143) (lf 7449731143)) (node (lf 8523817079) (lf 5903624713299868942348) (lf 8523817079) (lf 8523817079))) (node (node (lf 1279039888305586188) (lf 105557411659787) (lf 118760410644548) (lf 1279039888305586188)) (node (lf 103916399583387) (lf 1116987273641361452) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253801626) (lf 134704134275094) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 882806691430170636) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3506485) (lf 8781442895090918227990) (lf 1105927)) (node (lf 15235080355) (lf 119852807913483) (lf 15235080355) (lf 15235080355)) (node (lf 46734143692867) (lf 136347495727156) (lf 46734143692867) (lf 46734143692867)) (node (lf 57731273252903) (lf 134706148016238) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433739) (lf 3539297) (lf 882806692772347936) (lf 1433739)) (node (lf 97318390292621) (lf 9150359765465805717532) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560226109437932765320) (lf 109957874368584) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1957999) (lf 7453223270889304653832) (lf 1957999) (lf 1957999))) (node (node (lf 14563942551) (lf 85770967367708) (lf 972886382303821862) (lf 14563942551)) (node (lf 3557187619) (lf 1116998268757737512) (lf 3557187619) (lf 3557187619)) (node (lf 114912724066449) (lf 1103472077786349576) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307144808) (lf 7010438364923710062604) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 8117288054694580748428) (lf 136347495333899) (lf 122060287705182) (lf 8117288054694580748428)) (node (lf 1564735) (lf 8486403088396713525292) (lf 1564735) (lf 1564735)) (node (lf 69825498701855) (lf 114359947665440) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293449) (lf 8560181039900245147660) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 286731) (lf 3293463) (lf 936838892378947604) (lf 286731)) (node (lf 10671579287) (lf 1144016568994218042) (lf 1071975471858434118) (lf 10671579287)) (node (lf 12819325087) (lf 1116994970222805044) (lf 12819325087) (lf 12819325087)) (node (lf 1843297) (lf 1103509463195516966) (lf 1843297) (lf 1843297))) (node (node (lf 106507) (lf 3195205) (lf 7305631313796454940698) (lf 106507)) (node (lf 10847144904496058220550) (lf 1008926169741606923) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687899719) (lf 981886980059775034) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394310) (lf 5682263782215928414216) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456905) (lf 3391859) (lf 972868789983297572) (lf 11879456905)) (node (lf 1433647) (lf 9150503880653881835548) (lf 1433647) (lf 1433647)) (node (lf 182524098199564) (lf 119852807929940) (lf 182524098199564) (lf 182524098199564)) (node (lf 24696913968) (lf 972874285662470152) (lf 24696913968) (lf 24696913968))) (node (node (lf 1269787) (lf 9060384808) (lf 882806693846089776) (lf 1269787)) (node (lf 12819259543) (lf 136347495596072) (lf 12819259543) (lf 12819259543)) (node (lf 52232641470487) (lf 1103486371706159116) (lf 52232641470487) (lf 52232641470487)) (node (lf 1941725) (lf 7305631306099873546252) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1335435) (lf 3244321) (lf 8191237155624174780436) (lf 1335435)) (node (lf 123705863954589) (lf 1116998269764829248) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557171377) (lf 1144024264971190324) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345375905) (lf 13960151157) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 95118293082253) (lf 3440973) (lf 936845489851465754) (lf 95118293082253)) (node (lf 57727649128457) (lf 126450683117579) (lf 57727649128457) (lf 57727649128457)) (node (lf 1035941177349128326) (lf 1116998268757901376) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047258153) (lf 7231799291609604079624) (lf 7047258153) (lf 7047258153))) (node (node (lf 12013723795) (lf 3473789) (lf 972886382169604132) (lf 12013723795)) (node (lf 12819226795) (lf 900814488306286632) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 123152013983830) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023603) (lf 8560172030501967134728) (lf 2023603) (lf 2023603))) (node (node (lf 8043492070650799079562) (lf 139646432772107) (lf 972888581998198832) (lf 8043492070650799079562)) (node (lf 1531963) (lf 126450683117608) (lf 1531963) (lf 1531963)) (node (lf 1558295504352788506) (lf 1103490770289606676) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1153061708850118878) (lf 7453250294686092181516) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 4630814725) (lf 3440941) (lf 972867689532129302) (lf 4630814725)) (node (lf 2885984291) (lf 1144024265575612488) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 126450683002932) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264581) (lf 1103503967784779846) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 90119) (lf 3440987) (lf 1044949473094860826) (lf 90119)) (node (lf 26941055131685) (lf 837755296490520604) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 918844281857867848) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040878283) (lf 6493974564656153624584) (lf 16040878283) (lf 16040878283))) (node (node (lf 1237015) (lf 126452897726475) (lf 114361558679590) (lf 1237015)) (node (lf 4362477585) (lf 900822184887795752) (lf 4362477585) (lf 4362477585)) (node (lf 14966989007) (lf 1144037459110953056) (lf 14966989007) (lf 14966989007)) (node (lf 8523800663) (lf 6493920523659648335884) (lf 8523800663) (lf 8523800663))) (node (node (lf 121506840682651) (lf 9060384820) (lf 909835988728627270) (lf 121506840682651)) (node (lf 855787295844221098) (lf 864785692227010604) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853197) (lf 134702523695130) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 118759604977676) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 3440955) (lf 118759605059606) (lf 581639)) (node (lf 29140078338083) (lf 136348502523988) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505183301) (lf 1144050653250650164) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798886) (lf 134706148081774) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695879) (lf 3424613) (lf 1044936279357980704) (lf 1695879)) (node (lf 130303739125925) (lf 85768618278940) (lf 130303739125925) (lf 130303739125925)) (node (lf 50033081294923) (lf 981894676641169480) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523735087) (lf 828753600028393480) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805747849) (lf 85768618082315) (lf 1071971071664439334) (lf 10805747849)) (node (lf 1466515) (lf 109956934729768) (lf 1466515) (lf 1466515)) (node (lf 8265082710607389065360) (lf 1103486371437723656) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303956185305) (lf 8781325796003048243212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 8117414157133615890572) (lf 864793392096739386) (lf 8191237178713918963774) (lf 8117414157133615890572)) (node (lf 69823350956079) (lf 1116987273641623596) (lf 69823350956079) (lf 69823350956079)) (node (lf 105784551419033653416149022) (lf 1103473179177041956) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 8560199054298754662412) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548899) (lf 3244315) (lf 8191102047635353419796) (lf 548899)) (node (lf 14966579351) (lf 105562176651328) (lf 122060287901790) (lf 14966579351)) (node (lf 17114325167) (lf 981890277923356724) (lf 17114325167) (lf 17114325167)) (node (lf 23623114784) (lf 101166881873968) (lf 23623114784) (lf 23623114784))) (node (node (lf 1155211) (lf 3227975) (lf 7453223280784909303834) (lf 1155211)) (node (lf 15503515811) (lf 1117012563415990362) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 9372062984415078187066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 7231790284410349322248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14027202705) (lf 3408249) (lf 7231916400593078714404) (lf 14027202705)) (node (lf 7449485359) (lf 1116978477548617756) (lf 7449485359) (lf 7449485359)) (node (lf 121510062301387) (lf 1008926169741606996) (lf 121510062301387) (lf 121510062301387)) (node (lf 974931) (lf 891813890416492552) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 123154362794024) (lf 118759605272624) (lf 85232590831888008332066826)) (node (lf 16577454231) (lf 6711590952) (lf 16577454231) (lf 16577454231)) (node (lf 12618104422856248672278) (lf 999876090942701580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2089087) (lf 972867688861040652) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3162407) (lf 8191246162823429537812) (lf 1597603)) (node (lf 12953329821) (lf 918844284206678088) (lf 12953329821) (lf 12953329821)) (node (lf 141300197695665) (lf 112156897542196) (lf 141300197695665) (lf 141300197695665)) (node (lf 9445746397716005126304) (lf 134705745166440) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112710479093893) (lf 3375445) (lf 909828290133966874) (lf 112710479093893)) (node (lf 90067113590792198824411146) (lf 136348770959460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 8265123235300205346880) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 972859992011096072) (lf 7047028777) (lf 7047028777))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 999917875538673700) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 94564711235624) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132620) (lf 139646433263702) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1108019663920054450) (lf 972888579313844232) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1286173) (lf 918828887084204043) (lf 882809992917844030) (lf 1286173)) (node (lf 32439015923739) (lf 1144040757645852712) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 1103512760522489876) (lf 121510733439131) (lf 121510733439131)) (node (lf 1148553160883421374) (lf 828759097855049740) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221568645) (lf 3178801) (lf 972868789043773462) (lf 13221568645)) (node (lf 6644097059) (lf 1008918473160097803) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 119853479051316) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170596) (lf 134704671572042) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 647215) (lf 3277151) (lf 828753601639006240) (lf 647215)) (node (lf 11068262641749675245580) (lf 1008892084880736284) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107668906181) (lf 109956934828104) (lf 128107668906181) (lf 128107668906181)) (node (lf 130857723248842) (lf 7305631303900850290696) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 10256777031044682629126) (lf 837755296490422283) (lf 1071957877524906022) (lf 10256777031044682629126)) (node (lf 864788446912544912) (lf 1116994970222805032) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 1117019159478976612) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 7305577262904345001996) (lf 2040055) (lf 2040055))) (node (node (lf 103914386186381) (lf 119852807651339) (lf 1044943977549987910) (lf 103914386186381)) (node (lf 855786745484361882) (lf 9150449846254446313516) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832738461) (lf 134704671178778) (lf 14832738461) (lf 14832738461)) (node (lf 3449251) (lf 936853185493450764) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 3162431) (lf 936857584211116054) (lf 1630343)) (node (lf 55528894341157) (lf 119855827861590) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 7527172404258653405242) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726957799) (lf 5534653800828964536328) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 7600842271574581133446) (lf 3424615) (lf 972885282389524512) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 9150422815860589019164) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175256455500754599946) (lf 8486511190180933402696) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 7453232278088559411208) (lf 16040911055) (lf 16040911055))) (node (node (lf 14563844233) (lf 1144000076319801372) (lf 8781650069469870669862) (lf 14563844233)) (node (lf 1387172460461703188) (lf 1035937872303685672) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229187940496) (lf 134704134160392) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9445854497302812360920) (lf 828747003226963980) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 4228128799) (lf 918836583665713163) (lf 936857587298123844) (lf 4228128799)) (node (lf 11732696719620923834398) (lf 981879283478380588) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 140202833862875) (lf 1103489671851704356) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 8560289126291302236172) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 882806691967041556) (lf 1204357)) (node (lf 53328528777233) (lf 981890277923356683) (lf 8781695136252470034526) (lf 53328528777233)) (node (lf 35738356162593) (lf 918844280247222324) (lf 35738356162593) (lf 35738356162593)) (node (lf 141302345490641) (lf 134704134488112) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1155085) (lf 3457353) (lf 7453232287984164061210) (lf 1155085)) (node (lf 22542605918217) (lf 123154362826848) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986883) (lf 8043681241621995257920) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755045) (lf 8191020976244990836744) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812111379) (lf 3506553) (lf 8560081973902582349860) (lf 1812111379)) (node (lf 4228243495) (lf 1008892085149630492) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 1117015860944044116) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 999900281473581064) (lf 679987) (lf 679987))) (node (node (lf 120407194837147) (lf 6711214091) (lf 7305766433879904206896) (lf 120407194837147)) (node (lf 1107989974287270038) (lf 1008926169741606952) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 16711950553) (lf 1103469879568367636) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884563509310) (lf 7305658327697637818380) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 999917874464931860) (lf 1409359877)) (node (lf 123708011454621) (lf 109960223178824) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545760) (lf 123151745450036) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6913040483) (lf 1103490773510832196) (lf 6913040483) (lf 6913040483))) (node (node (lf 7526974222789667537028) (lf 3490133) (lf 8560172040397571784730) (lf 7526974222789667537028)) (node (lf 11745468587) (lf 1117019159478976523) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 8486511185782886891584) (lf 114912455614661) (lf 114912455614661)) (node (lf 16644907238) (lf 6272586614173472079880) (lf 16644907238) (lf 16644907238))) (node (node (lf 46732801187861) (lf 3506559) (lf 7305703377987562766374) (lf 46732801187861)) (node (lf 35737416622125) (lf 109955995041832) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 8486511200076538052698) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 1044953869933412360) (lf 958549) (lf 958549))) (node (node (lf 18143888187405) (lf 1116987273641295883) (lf 118760007991358) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 94563771777068) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245001371) (lf 1103478675795738646) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 936845488911941644) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 7305703369191469744150) (lf 11074183301)) (node (lf 12013838499) (lf 1117004865827602443) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 123152013983796) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 16443441360) (lf 1892455) (lf 1892455))) (node (node (lf 1302673) (lf 3408225) (lf 7305676353091263610912) (lf 1302673)) (node (lf 1351104630041640972) (lf 774704901304713244) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128107132035209) (lf 1035937872303784008) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857051963562) (lf 8560009900915381501960) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12416376981) (lf 900805696709787676) (lf 972885282792177702) (lf 12416376981)) (node (lf 105564995960976) (lf 105558888153128) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912858317001) (lf 1103458883646619656) (lf 114912858317001) (lf 114912858317001)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682637) (lf 6711312395) (lf 14497218744) (lf 121506840682637)) (node (lf 12953559213) (lf 900814489246040108) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701915) (lf 1103486373048336416) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178761) (lf 7453376395475658784780) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 1044949472826425366) (lf 9740061023700435124228)) (node (lf 11544076450) (lf 9060515926) (lf 11544076450) (lf 11544076450)) (node (lf 918844288368394372) (lf 900822186766958650) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288167) (lf 6272523563778688778248) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 3288473613) (lf 3375473) (lf 972886381901168672) (lf 3288473613)) (node (lf 103915460010125) (lf 7527172387765978988572) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758980291) (lf 1144024264971419720) (lf 13758980291) (lf 13758980291)) (node (lf 140203773452495) (lf 6494019600652427411464) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14564139169) (lf 9060122664) (lf 972874287944171562) (lf 14564139169)) (node (lf 12416606375) (lf 981896874993221672) (lf 12416606375) (lf 12416606375)) (node (lf 6107619411) (lf 1103509461182251016) (lf 6107619411) (lf 6107619411)) (node (lf 3113076) (lf 7453178237092054122508) (lf 3113076) (lf 3113076))) (node (node (lf 6375596059) (lf 102260353220619) (lf 1044949475913433156) (lf 6375596059)) (node (lf 106115691405471) (lf 1116987273641754668) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612367) (lf 1103503965503078436) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293455) (lf 972859992816402452) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3211543) (lf 7231844334202947633172) (lf 286725)) (node (lf 10805829783) (lf 1035930175722176523) (lf 1044949476047650886) (lf 10805829783)) (node (lf 140200686117039) (lf 981886979388424244) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 1103490771497566246) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 9731907717) (lf 3506497) (lf 6272613645666841002010) (lf 9731907717)) (node (lf 1368103) (lf 136347495612427) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1116994970223018042) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 8190984947447971807240) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715085) (lf 3506545) (lf 828753601907441700) (lf 10805715085)) (node (lf 8707709976289488486540) (lf 900805694092541980) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 1008918473428697164) (lf 1679437) (lf 1679437)) (node (lf 202317522337840) (lf 7231916385199915925512) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 972878684649324680) (lf 105562176487464) (lf 1044936280029069354) (lf 972878684649324680)) (node (lf 12416508055) (lf 119852807913512) (lf 12416508055) (lf 12416508055)) (node (lf 1531287650685304852) (lf 1103475376589717516) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007277) (lf 8781343810401557757964) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1335431) (lf 3522845) (lf 7305793440084505690132) (lf 1335431)) (node (lf 10625756967207516225552) (lf 105559827677195) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421873) (lf 109957874253876) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345441489) (lf 134703329247300) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 81000834017446539126980612) (lf 3342667) (lf 7453250302382673575962) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 1117015860944044043) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 981890277923520576) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 6124994647185017716744) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013707411) (lf 3391869) (lf 1044936279626416164) (lf 12013707411)) (node (lf 12819243183) (lf 94561490010152) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301325) (lf 1008926169741606998) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007219) (lf 936856483759947784) (lf 2007219) (lf 2007219))) (node (node (lf 120409073901723) (lf 136347495235595) (lf 972886382974910512) (lf 120409073901723)) (node (lf 16711688377) (lf 123152013983784) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275530) (lf 134702523645972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 140204310388927) (lf 828755799320117260) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 7305631311597431685142) (lf 4630618117)) (node (lf 8265006124671624773776) (lf 1035937874518523976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4765294659) (lf 119852807929908) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 134704134668358) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3490135) (lf 972888580521803802) (lf 253969)) (node (lf 12550758563) (lf 1144050654123114616) (lf 12550758563) (lf 12550758563)) (node (lf 128107132035271) (lf 918844280784126024) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960203) (lf 6051252706886319079432) (lf 16040960203) (lf 16040960203))) (node (node (lf 10537312403) (lf 112159246352395) (lf 882806693175001126) (lf 10537312403)) (node (lf 35737416605713) (lf 6711312424) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 9372063002007264231514) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521223397525) (lf 109960223064116) (lf 999906881764573252) (lf 88521223397525)) (node (lf 105015911276699) (lf 1144008871808237612) (lf 105015911276699) (lf 105015911276699)) (node (lf 990912328639266970) (lf 134704671146006) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3187075) (lf 891813890684928012) (lf 3187075) (lf 3187075)))) (node (node (node (lf 73735) (lf 3522869) (lf 882806692101259286) (lf 73735)) (node (lf 12013887651) (lf 9060515924) (lf 12013887651) (lf 12013887651)) (node (lf 46734412128323) (lf 139646433263668) (lf 46734412128323) (lf 46734412128323)) (node (lf 56631493189671) (lf 122060287156318) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695883) (lf 3309923) (lf 891813892027105312) (lf 1695883)) (node (lf 130304007577771) (lf 900805692213329948) (lf 130304007577771) (lf 130304007577771)) (node (lf 8560262138234951729288) (lf 1035937872303800392) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8523735143) (lf 936838891573641224) (lf 8523735143) (lf 8523735143))) (node (node (lf 12416376969) (lf 85767678558219) (lf 8191246172719034187814) (lf 12416376969)) (node (lf 3557187603) (lf 1144019866924613672) (lf 3557187603) (lf 3557187603)) (node (lf 123709085556881) (lf 1103473177297993736) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303956300009) (lf 7453160222693544607756) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8117414157133615939732) (lf 136348770959412) (lf 127557845844072) (lf 8117414157133615939732)) (node (lf 35738356244527) (lf 9150485875051465343020) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909938767) (lf 134704671227936) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326217) (lf 8781541968785162420236) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548875) (lf 3326231) (lf 828753600833699860) (lf 548875)) (node (lf 12819095707) (lf 1144016568389681163) (lf 8560289158177139441734) (lf 12819095707)) (node (lf 17114325179) (lf 900825483422728244) (lf 17114325179) (lf 17114325179)) (node (lf 23623114846) (lf 1103478677137915946) (lf 23623114846) (lf 23623114846))) (node (node (lf 221195) (lf 3227973) (lf 7453205266386399789082) (lf 221195)) (node (lf 10847144907794660253702) (lf 1008926172627337306) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 56630687883331) (lf 1008908577824047162) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266394278) (lf 5903624711100845686792) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940553) (lf 3506547) (lf 8560036937906308562980) (lf 14026940553)) (node (lf 3288719403) (lf 1116978477548601372) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 123151745466452) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958547) (lf 8560081958509419560968) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 9060401192) (lf 891813893100847152) (lf 50031738724379)) (node (lf 12013854871) (lf 139646433132584) (lf 12013854871) (lf 12013854871)) (node (lf 47834326425623) (lf 1103490769752735756) (lf 47834326425623) (lf 47834326425623)) (node (lf 1941693) (lf 7453205258689818394636) (lf 1941693) (lf 1941693)))) (node (node (node (lf 1597579) (lf 3277089) (lf 8560172037099036901396) (lf 1597579)) (node (lf 12953329823) (lf 1116998268757737483) (lf 12953329823) (lf 12953329823)) (node (lf 106115557171361) (lf 112155823800372) (lf 106115557171361) (lf 106115557171361)) (node (lf 9445746397716005191888) (lf 16443375800) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 112710479126669) (lf 3457357) (lf 972874286870429722) (lf 112710479126669)) (node (lf 1400875) (lf 136347495727111) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 1144019866924777536) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 7305586267904576503816) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161207443) (lf 3506557) (lf 8560181053094384680996) (lf 14161207443)) (node (lf 16040452267) (lf 94563771711528) (lf 16040452267) (lf 16040452267)) (node (lf 8707854109071898132676) (lf 1117015860944044118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859795) (lf 936857583271591944) (lf 1859795) (lf 1859795))) (node (node (lf 8043618172539944263818) (lf 94561490010123) (lf 118761215885360) (lf 8043618172539944263818)) (node (lf 34638576115755) (lf 136347495727144) (lf 34638576115755) (lf 34638576115755)) (node (lf 12765570287405265141786) (lf 909808496441638932) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1153061708850118846) (lf 8191120057635816423436) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 9463472261) (lf 3457325) (lf 8560027923010472411158) (lf 9463472261)) (node (lf 6644080675) (lf 112159246417996) (lf 6644080675) (lf 6644080675)) (node (lf 13356277955) (lf 136347495612468) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 1103509465343000646) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253963) (lf 3473755) (lf 1071971070859132954) (lf 253963)) (node (lf 26941055131661) (lf 900805692213231644) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 8486421118188385828936) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040878251) (lf 828750301493461000) (lf 16040878251) (lf 16040878251))) (node (node (lf 1252017190627065862) (lf 136348502523915) (lf 118759605190694) (lf 1252017190627065862)) (node (lf 91880723694654925561987088) (lf 981886979388424232) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16040730831) (lf 9150621011627589025888) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 828743704692031500) (lf 7986798679) (lf 7986798679))) (node (node (lf 86322065875085) (lf 5637570571) (lf 114362498351174) (lf 86322065875085)) (node (lf 855787295844221082) (lf 8043645201829859950636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 1103490770692259866) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 1044936278015803404) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1122439) (lf 3473723) (lf 936856484699471894) (lf 1122439)) (node (lf 29140078370853) (lf 136347495596043) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 864793388674187322) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777123) (lf 1103509466953613406) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433759) (lf 3457381) (lf 7305766425083811184672) (lf 1433759)) (node (lf 103915460059277) (lf 1116978477548339228) (lf 103915460059277) (lf 103915460059277)) (node (lf 99739700883462732043010058) (lf 8486484168583169130568) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 7010510420318724866056) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12416458901) (lf 1035913683047514123) (lf 999917875672891430) (lf 12416458901)) (node (lf 12550824099) (lf 981894675969933352) (lf 12550824099) (lf 12550824099)) (node (lf 941365585509941392) (lf 1103489669972656136) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141303956185273) (lf 6051225687487578062860) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 864793387331960843) (lf 8560172060188781084734) (lf 1302559)) (node (lf 69823350956063) (lf 94564711579692) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 1103475378200330276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 8781559983183671934988) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277083) (lf 8191120062033862934548) (lf 77978150488493595035746308)) (node (lf 14966841503) (lf 105558753935371) (lf 127557846040680) (lf 14966841503)) (node (lf 17114325151) (lf 1008911876090232884) (lf 17114325151) (lf 17114325151)) (node (lf 123710025212113) (lf 134702523875376) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1269899) (lf 3260743) (lf 6272640667264605274138) (lf 1269899)) (node (lf 15503581351) (lf 1117012562409111563) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821732469624815622) (lf 7527172407557188288576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 7305577260705321746440) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7674638256168252833928) (lf 3424633) (lf 7305703376888051138596) (lf 7674638256168252833928)) (node (lf 3154468903) (lf 8265123215508996046876) (lf 3154468903) (lf 3154468903)) (node (lf 130306155323595) (lf 119853479051348) (lf 130306155323595) (lf 130306155323595)) (node (lf 974899) (lf 909828288926007304) (lf 974899) (lf 974899))) (node (node (lf 85232590957989897410068490) (lf 123151745089547) (lf 999900284157935664) (lf 85232590957989897410068490)) (node (lf 16577257623) (lf 126450683002920) (lf 16577257623) (lf 16577257623)) (node (lf 12618104419007622332438) (lf 1103509461450686476) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 69826438225983) (lf 6272640659568023879692) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8560181044298291658772) (lf 7158066364012550996100)) (node (lf 15100813469) (lf 918844280247222283) (lf 15100813469) (lf 15100813469)) (node (lf 141300197630113) (lf 1117004865827602484) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445746397715736690848) (lf 134704134602814) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 112711552835717) (lf 3391829) (lf 114361558581274) (lf 112711552835717)) (node (lf 10994466657705893576714) (lf 139647037456484) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729259970569) (lf 981890278594658368) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 8191029983444245594120) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3408255) (lf 6494019617145101828134) (lf 1220629)) (node (lf 8781505959783715651750) (lf 1116987273641295912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 1117019159478976598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 118761215557640) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236565) (lf 94563771711499) (lf 891817192172601406) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 1144050653250650152) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 121510733373595) (lf 1103469879702585366) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067257) (lf 7231916387398939181068) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 10000375941) (lf 3211569) (lf 8191102048734865047574) (lf 10000375941)) (node (lf 3422904355) (lf 112159246549068) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 1035947767908483124) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 999910175803162698) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81605370723245044590002182) (lf 3318163) (lf 7305658338692754096160) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 85768618180636) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119310502109321) (lf 981894675970031688) (lf 119310502109321) (lf 119310502109321)) (node (lf 130857723248810) (lf 7453205256490795139080) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1237139) (lf 864776894657298443) (lf 972881984257245222) (lf 1237139)) (node (lf 105564995961004) (lf 1144016568389681192) (lf 105564995961004) (lf 105564995961004)) (node (lf 14966972615) (lf 1144040757645852772) (lf 14966972615) (lf 14966972615)) (node (lf 17114783975) (lf 7453151215494289850380) (lf 17114783975) (lf 17114783975))) (node (node (lf 121506572230797) (lf 119856096297012) (lf 1071965575314260038) (lf 121506572230797)) (node (lf 12953559227) (lf 9371810775139363586092) (lf 12953559227) (lf 12953559227)) (node (lf 1826911) (lf 1103509462390210586) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8191210129628363997196) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3244351) (lf 972886381230080022) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 119852807929867) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 900822185693216826) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407277777095) (lf 5682227753418909384712) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187857) (lf 3260783) (lf 8560172043696106668064) (lf 1187857)) (node (lf 130304007577765) (lf 7379562406379015110684) (lf 130304007577765) (lf 130304007577765)) (node (lf 120410416455883) (lf 9150593976835685220424) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911023) (lf 936839991085285384) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139157) (lf 1144000075715018763) (lf 828759099868315690) (lf 14564139157)) (node (lf 11363716796102272647188) (lf 1117002666804314152) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728595) (lf 134704671031304) (lf 1728595) (lf 1728595)) (node (lf 9445854497302812360888) (lf 7010456379322219577356) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6375612447) (lf 102263641767994) (lf 8560181070686570725444) (lf 6375612447)) (node (lf 11732696719070832476190) (lf 9150566939844758159404) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195679) (lf 1103490771363348516) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 8781650055176219508748) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 891813891221798932) (lf 1335429)) (node (lf 53330676293661) (lf 981890281211904064) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 109956800512052) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 134704671359024) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 42333143965709) (lf 3162443) (lf 972868789312208922) (lf 42333143965709)) (node (lf 57727112241189) (lf 123152013983755) (lf 57727112241189) (lf 57727112241189)) (node (lf 127007083520195) (lf 900825485301841984) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498665) (lf 8559955857719852957704) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3422724115) (lf 3539321) (lf 882806693040783396) (lf 3422724115)) (node (lf 7449468967) (lf 9150593952646429409308) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 126450683117652) (lf 130305886871693) (lf 130305886871693)) (node (lf 13651122103079349665842) (lf 1044936277747367944) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 102814874558611) (lf 9328951336) (lf 936856486444302384) (lf 102814874558611)) (node (lf 1107986675349635222) (lf 119853479051304) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16711885001) (lf 1103472078591655956) (lf 16711885001) (lf 16711885001)) (node (lf 1720444884026638398) (lf 7453232280287582666764) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 6272586621870053474326) (lf 2483101701)) (node (lf 12953329809) (lf 981894675969933323) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595480224) (lf 6711574580) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806339) (lf 134704134651972) (lf 6778806339) (lf 6778806339))) (node (node (lf 7527046280383705464964) (lf 3539285) (lf 7453376403172240179226) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 1144040758250029158) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125765) (lf 9150593972437638709312) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638249672) (lf 828747002958528520) (lf 15638249672) (lf 15638249672))) (node (node (lf 46732801122309) (lf 3539327) (lf 972874287675736102) (lf 46732801122309)) (node (lf 35737416622121) (lf 5637570600) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 8560289124092278980616) (lf 958517) (lf 958517))) (node (node (lf 1279039888305635348) (lf 1144008871808172043) (lf 891820490707484740) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 981879282806980652) (lf 105016045559979) (lf 105016045559979)) (node (lf 120410684874907) (lf 1103486372377247766) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 972874285930905612) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 7453277321781414592534) (lf 13221666949)) (node (lf 15235063971) (lf 1144026463994478603) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1035951066443415604) (lf 15235375299) (lf 15235375299)) (node (lf 57731273482311) (lf 122059750285406) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1433745) (lf 3440993) (lf 828759099197227040) (lf 1433745)) (node (lf 1351106279510409228) (lf 7379472334386467536924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 128107668906121) (lf 1117002666804412488) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941709) (lf 6125057697579801018376) (lf 1941709) (lf 1941709))) (node (node (lf 14563860629) (lf 918820090991050763) (lf 8191237165519779430438) (lf 14563860629)) (node (lf 105564995944592) (lf 981890277923356712) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085573325) (lf 1103463281693196296) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 8559955859918876213260) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 103914386137229) (lf 126452897726516) (lf 122059750834270) (lf 103914386137229)) (node (lf 12953559197) (lf 8043681230626878980140) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001999) (lf 891800695001890848) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 936857583540027404) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9740205138888510980100) (lf 3375425) (lf 1071971070590697494) (lf 9740205138888510980100)) (node (lf 94569074278532) (lf 6711590923) (lf 94569074278532) (lf 94569074278532)) (node (lf 918844288368394372) (lf 8486403096093294919738) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 6493884492663606050824) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214731785) (lf 3408241) (lf 8560181050895361425440) (lf 2214731785)) (node (lf 130303739076749) (lf 900805693018800156) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698520779) (lf 9150620998433449492552) (lf 14698520779) (lf 14698520779)) (node (lf 140203773452463) (lf 828755799051681800) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14564139145) (lf 3489988619) (lf 909828291207708714) (lf 14564139145)) (node (lf 12416606359) (lf 112156897542184) (lf 12416606359) (lf 12416606359)) (node (lf 14698569923) (lf 666609718516678668) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 936833394283855884) (lf 2105589) (lf 2105589))) (node (node (lf 4228112407) (lf 981886979388424203) (lf 999917877686157380) (lf 4228112407)) (node (lf 140200686117051) (lf 1144008871808630828) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612319) (lf 1103509463061299236) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326223) (lf 828747003763834900) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3227927) (lf 7305631310497920057364) (lf 548869)) (node (lf 12819112095) (lf 1116994971229945914) (lf 1071971073811923014) (lf 12819112095)) (node (lf 140200686117023) (lf 1008908577555300404) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621381278) (lf 134704134406182) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 900799099506311300) (lf 3522881) (lf 828750302701420570) (lf 900799099506311300)) (node (lf 10846892702916925472774) (lf 139647037456470) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 47834058006599) (lf 981886979388653626) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 8559919828922833928200) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456909) (lf 3539313) (lf 7305658340891777351716) (lf 11879456909)) (node (lf 8707709974640019669132) (lf 8486403079600620503068) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 1117004865827799116) (lf 42336231399437) (lf 42336231399437)) (node (lf 24696963120) (lf 7305703361494888349704) (lf 24696963120) (lf 24696963120))) (node (node (lf 972878685320429704) (lf 105557411561483) (lf 8560172049193664806954) (lf 972878685320429704)) (node (lf 16577405095) (lf 123151745450024) (lf 16577405095) (lf 16577405095)) (node (lf 12544308434414017740820) (lf 1103478675124649996) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007261) (lf 828750301761896460) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597575) (lf 3178785) (lf 936856484565254164) (lf 1597575)) (node (lf 10805829789) (lf 1035933476472012864) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389105) (lf 1035937872303685684) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622460577) (lf 108864000139334) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 95117487743109) (lf 3375437) (lf 936842191316533274) (lf 95117487743109)) (node (lf 57727649128485) (lf 1144037459715145824) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035937878814244998) (lf 105559827841088) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032805) (lf 6493929528659879837704) (lf 8121032805) (lf 8121032805))) (node (node (lf 14161191059) (lf 3416479) (lf 936856485638996004) (lf 14161191059)) (node (lf 16040468655) (lf 837764092583575592) (lf 16040468655) (lf 16040468655)) (node (lf 130306155323533) (lf 119853479051350) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 972885280778911752) (lf 2023651) (lf 2023651))) (node (node (lf 120409073868947) (lf 136348770959400) (lf 8560181059691454447664) (lf 120409073868947)) (node (lf 2039993) (lf 1035951066443415592) (lf 2039993) (lf 2039993)) (node (lf 1558297154224275482) (lf 1103486372243030036) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 140204310257855) (lf 7010528436916257636364) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 972865490508840982) (lf 2483200005)) (node (lf 1335331) (lf 1117002667811340360) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 123151745466420) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 134704671539270) (lf 1859779) (lf 1859779))) (node (node (lf 385041) (lf 3359067) (lf 8560199061995336056858) (lf 385041)) (node (lf 6862972516324592599178) (lf 774704900767809564) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912455614601) (lf 918844280918343752) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040960171) (lf 6125039683181291503624) (lf 16040960171) (lf 16040960171))) (node (node (lf 10537312389) (lf 9060384779) (lf 891813892429758502) (lf 10537312389)) (node (lf 4362477613) (lf 136347495333928) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 1035951066443448416) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 88521223397517) (lf 109955995041803) (lf 1044942878038360132) (lf 88521223397517)) (node (lf 105015911211163) (lf 9150422824656682041388) (lf 105015911211163) (lf 105015911211163)) (node (lf 999919527894007962) (lf 1103509462121775126) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 909828289194442764) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3359035) (lf 891813891356016662) (lf 188423)) (node (lf 15235113123) (lf 6711574539) (lf 15235113123) (lf 15235113123)) (node (lf 55530505150531) (lf 1117019159478976564) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 134705074339934) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1302663) (lf 3375461) (lf 909828290536620064) (lf 1302663)) (node (lf 103915460059301) (lf 981870486713958428) (lf 103915460059301) (lf 103915460059301)) (node (lf 8560262142083443769480) (lf 1117002666804428872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927727) (lf 8560027915313891016712) (lf 7449927727) (lf 7449927727))) (node (node (lf 14563860617) (lf 981870486713761803) (lf 118761215803430) (lf 14563860617)) (node (lf 1532083) (lf 918844280247222312) (lf 1532083) (lf 1532083)) (node (lf 123709085524113) (lf 1103478674856214536) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956299993) (lf 972859992279531532) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8117414157133615939724) (lf 139647037456436) (lf 130856380727406) (lf 8117414157133615939724)) (node (lf 35738356244511) (lf 918828888695078956) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451415) (lf 999887086058979360) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 972888579582279692) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3162395) (lf 7305658332095684329492) (lf 286739)) (node (lf 14966579355) (lf 900825487650652224) (lf 8781650087062056714310) (lf 14966579355)) (node (lf 140200551866543) (lf 105558753935412) (lf 140200551866543) (lf 140200551866543)) (node (lf 193520556818464) (lf 134704671309866) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 352267) (lf 3162439) (lf 972865490777276442) (lf 352267)) (node (lf 10847144907794593103878) (lf 119853479051275) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 9150593969139103825978) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 6124985639985762959368) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879587985) (lf 3252619) (lf 828755800930730020) (lf 11879587985)) (node (lf 3288719399) (lf 981870486714236956) (lf 3288719399) (lf 3288719399)) (node (lf 182524098150412) (lf 6711590996) (lf 182524098150412) (lf 182524098150412)) (node (lf 958515) (lf 855785093397463048) (lf 958515) (lf 958515))) (node (node (lf 50031738740763) (lf 5771689995) (lf 909828291610361904) (lf 50031738740763)) (node (lf 12819161239) (lf 119852807929896) (lf 12819161239) (lf 12819161239)) (node (lf 52232641372183) (lf 134704134193164) (lf 52232641372183) (lf 52232641372183)) (node (lf 1810621) (lf 972865489837752332) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1335443) (lf 3195173) (lf 936857584076898324) (lf 1335443)) (node (lf 15100813471) (lf 1144019867529101376) (lf 15100813471) (lf 15100813471)) (node (lf 106115557105825) (lf 981896874993221684) (lf 106115557105825) (lf 106115557105825)) (node (lf 8302034753247350751392) (lf 14497022069) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 112711552868493) (lf 3490125) (lf 882806692369694746) (lf 112711552868493)) (node (lf 25841543503907) (lf 136348502524004) (lf 25841543503907) (lf 25841543503907)) (node (lf 57729259987013) (lf 981890277923536960) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032777) (lf 7453160220494521352200) (lf 8121032777) (lf 8121032777))) (node (node (lf 12013756563) (lf 3539325) (lf 118761215787044) (lf 12013756563)) (node (lf 12819226791) (lf 981879282806915112) (lf 12819226791) (lf 12819226791)) (node (lf 8117504253868195217548) (lf 126450683117654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859763) (lf 972886380290555912) (lf 1859763) (lf 1859763))) (node (node (lf 8043618171440365453450) (lf 837764092583575563) (lf 999917876343980080) (lf 8043618171440365453450)) (node (lf 34638576115739) (lf 139646433263656) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610379350219) (lf 134704671129620) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061708849987774) (lf 8560054939110678544396) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 10000343173) (lf 3506477) (lf 6494001593950499291158) (lf 10000343173)) (node (lf 2886000675) (lf 112155958018059) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 139646433148980) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 114362766237770) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385035) (lf 3490139) (lf 828752502127362080) (lf 385035)) (node (lf 24741897609229) (lf 85767544438812) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 9150503904843137646664) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040681643) (lf 7010483398720960593928) (lf 16040681643) (lf 16040681643))) (node (node (lf 10256777031044682629126) (lf 774704900767711243) (lf 999900283486847014) (lf 10256777031044682629126)) (node (lf 106114751783085) (lf 1008908577555300392) (lf 106114751783085) (lf 106114751783085)) (node (lf 13893198023) (lf 9371981940512506298464) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 7010429357724455305228) (lf 17114800375) (lf 17114800375))) (node (node (lf 103914386186389) (lf 9060401204) (lf 118760544862278) (lf 103914386186389)) (node (lf 855787295844155546) (lf 8265006130714777223212) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305037) (lf 909811794976522266) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 7305766414088694906892) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1237127) (lf 3506491) (lf 972885281718435862) (lf 1237127)) (node (lf 55528357437477) (lf 139647037456468) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 8043645209526441345082) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643271) (lf 1103512766159634536) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695903) (lf 3506533) (lf 7305793446681575456800) (lf 1695903)) (node (lf 130303739125901) (lf 7379535384781250838556) (lf 130303739125901) (lf 130303739125901)) (node (lf 12175202411205714526218) (lf 9150566955237920948296) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 7231871349203642138632) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14563942549) (lf 1116978478555529244) (lf 1071975469710950438) (lf 14563942549)) (node (lf 12550824083) (lf 1008916274136809512) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322190992) (lf 1103490769484300296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956054201) (lf 6272586616372495335436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214846491) (lf 900822189115768890) (lf 972886383914434622) (lf 2214846491)) (node (lf 69823216705567) (lf 1116987273641639980) (lf 69823216705567) (lf 69823216705567)) (node (lf 105785658228184424395685918) (lf 1103478676735262756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293453) (lf 999913475881549836) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3293467) (lf 828759098391920660) (lf 1106053)) (node (lf 1318945) (lf 105562176667712) (lf 130856380924014) (lf 1318945)) (node (lf 9371810785588751483038) (lf 105559827677236) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025179345) (lf 1103486374122078256) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1400971) (lf 3293511) (lf 828753601236353050) (lf 1400971)) (node (lf 1035923583015338118) (lf 1144034161180262490) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 900825484228100160) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1908841) (lf 936830095480487944) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3449251) (lf 972874287541518372) (lf 1204243)) (node (lf 4228243499) (lf 981870487385358364) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082829) (lf 1035947767908483156) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 114361558433800) (lf 811091) (lf 811091))) (node (node (lf 87421711769747) (lf 6711214087) (lf 1044936280431722544) (lf 87421711769747)) (node (lf 855785096216887446) (lf 136347495612456) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 136904298930377) (lf 1071933684980760588) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884563640414) (lf 828753600296828940) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1089541) (lf 3227943) (lf 936859783100186644) (lf 1089541)) (node (lf 106113677893777) (lf 918844284475113544) (lf 106113677893777) (lf 106113677893777)) (node (lf 7121298999747529801888) (lf 5772050484) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746396616225063072) (lf 134704671473726) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 112711552966797) (lf 3424597) (lf 7453340374375221149722) (lf 112711552966797)) (node (lf 10994520702000933650442) (lf 139646433263627) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1477237857281687620) (lf 8486484164185122619456) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 136904835915977) (lf 8559964864919107715080) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 29139004465171) (lf 3441023) (lf 828755801064947750) (lf 29139004465171)) (node (lf 1450033) (lf 1144008871808172072) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898083468) (lf 1144050653250650198) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 991349) (lf 1044949471886901256) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 1008900880973791243) (lf 909831590682116158) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 864785690750517292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 1103472078725873686) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249067233) (lf 7305703363693911605260) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11074117765) (lf 3244337) (lf 6494019608349008805910) (lf 11074117765)) (node (lf 11208532131) (lf 112156897542155) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1117012562409111604) (lf 14161600707) (lf 14161600707)) (node (lf 13134604253569890156580) (lf 1103503968053215306) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1187979) (lf 3342687) (lf 972868789714862112) (lf 1187979)) (node (lf 11068262641749675245580) (lf 1116978477548240924) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107668971721) (lf 1008916274136907848) (lf 128107668971721) (lf 128107668971721)) (node (lf 130857723052202) (lf 972865489569316872) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302679) (lf 900805696441352220) (lf 8191210143922015158310) (lf 1302679)) (node (lf 97318457409680) (lf 900825483422728232) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714439) (lf 1144050653250650212) (lf 16040714439) (lf 16040714439)) (node (lf 2089207) (lf 936830095748923404) (lf 2089207) (lf 2089207))) (node (node (lf 88521223348365) (lf 123154362794036) (lf 114362766786634) (lf 88521223348365)) (node (lf 12685107373) (lf 7527172396562072010796) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 1103472079396962336) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 7305793435686459179020) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134925950981) (lf 3277119) (lf 8191246163922941165590) (lf 40134925950981)) (node (lf 88255274378863047984037892) (lf 123154362794070) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713432342661) (lf 900822185827434554) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777063) (lf 5903588682303826657288) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1140957193) (lf 3285391) (lf 7453376406470775062560) (lf 1140957193)) (node (lf 103915728511117) (lf 8043645193033766928412) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893214411) (lf 1035937872303915080) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 972868788104249352) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416458889) (lf 94567060045864) (lf 7305703380186586021930) (lf 12416458889)) (node (lf 1387172460461588500) (lf 1144024264971190312) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 5839167571) (lf 999873891919446024) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812229816) (lf 7231817308207136849932) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 2080595991) (lf 102260219002891) (lf 8560199085085080240196) (lf 2080595991)) (node (lf 12953575611) (lf 1008900881242652716) (lf 12953575611) (lf 12953575611)) (node (lf 140202833862863) (lf 134704134389796) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244303) (lf 7231799298206673846292) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 114361558532116) (lf 1597573)) (node (lf 53330676293649) (lf 1008911878707740736) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028256) (lf 109956934729780) (lf 175926223028256) (lf 175926223028256)) (node (lf 141302345490593) (lf 999895882152001584) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 42334217805837) (lf 3195211) (lf 6494019610548032061466) (lf 42334217805837)) (node (lf 26940786663433) (lf 1035951068658057312) (lf 26940786663433) (lf 26940786663433)) (node (lf 127007486189767) (lf 9150485886046581620800) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121032807) (lf 5682272789415183171592) (lf 8121032807) (lf 8121032807))) (node (node (lf 1812127763) (lf 3187075) (lf 891813892295540772) (lf 1812127763)) (node (lf 7449600047) (lf 1116978477548732444) (lf 7449600047) (lf 7449600047)) (node (lf 121510062301381) (lf 136347495727188) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1071957875511640072) (lf 2023669) (lf 2023669))) (node (node (lf 120407060603027) (lf 126452897726504) (lf 972885283463266352) (lf 120407060603027)) (node (lf 1107989974287171734) (lf 1035947767908483112) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136354476007624) (lf 1103473178103300116) (lf 136354476007624) (lf 136354476007624)) (node (lf 141304358887647) (lf 972868788372684812) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 6493947550754970746902) (lf 4630585349)) (node (lf 15100813457) (lf 1008916276754251848) (lf 15100813457) (lf 15100813457)) (node (lf 9445602264933327044768) (lf 126450682986548) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13060754226330580041762) (lf 134704671522884) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 7527046286980976582794) (lf 3359063) (lf 936857584479551514) (lf 7527046286980976582794)) (node (lf 11611234467) (lf 1144040757645852683) (lf 11611234467) (lf 11611234467)) (node (lf 128106595147973) (lf 1035933474257403968) (lf 128106595147973) (lf 128106595147973)) (node (lf 136355080093896) (lf 7453178234893030866952) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10182836931262867980292) (lf 85770966892555) (lf 8560081975002093977638) (lf 10182836931262867980292)) (node (lf 4362477615) (lf 5771788328) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 1035947767908565082) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 5534689831825006821388) (lf 2040053) (lf 2040053))) (node (node (lf 1279039888305635340) (lf 102258474123275) (lf 909834889216999492) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 1008900880973856812) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867210) (lf 909809595953266710) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17248821441) (lf 8191147079233580695564) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 936845489583030294) (lf 13221798021)) (node (lf 11476983971) (lf 9060401236) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1117015860944044084) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 134705074274398) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695889) (lf 3490145) (lf 7305703374689027883040) (lf 1695889)) (node (lf 97318390292645) (lf 774704903452196892) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769540) (lf 981894675970048072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941677) (lf 6493992579054663139336) (lf 1941677) (lf 1941677))) (node (node (lf 10805764233) (lf 85770967351324) (lf 8560172046994641551398) (lf 10805764233)) (node (lf 1466419) (lf 1008911876090232872) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1103464381204840456) (lf 123709085573321) (lf 123709085573321)) (node (lf 1693419988264583272) (lf 8781316788803793485836) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506572181645) (lf 126450682724363) (lf 127557308973160) (lf 121506572181645)) (node (lf 12684992669) (lf 8265042159511796252716) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701911) (lf 1103490771094913056) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 972886380558991372) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 999917874599149590) (lf 79791760605864921497911300)) (node (lf 11074289796) (lf 126452897726550) (lf 11074289796) (lf 11074289796)) (node (lf 109964384813188) (lf 9150485882748046737466) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143526599) (lf 828739306377019400) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288473609) (lf 3441009) (lf 118761215754272) (lf 3288473609)) (node (lf 6936768500368374268044) (lf 900805693153017884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 112156897607756) (lf 14698537163) (lf 14698537163)) (node (lf 1144045712428351662) (lf 7453250292487068925960) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 828750302433935496) (lf 102263641554984) (lf 114361558712362) (lf 828750302433935496)) (node (lf 12819308711) (lf 1117004865827602472) (lf 12819308711) (lf 12819308711)) (node (lf 14698569875) (lf 1103463281961631756) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 972862191302819852) (lf 2105581) (lf 2105581))) (node (node (lf 6375596055) (lf 1008908580172857402) (lf 8560289157077627813956) (lf 6375596055)) (node (lf 12953575599) (lf 9150620983040286703660) (lf 12953575599) (lf 12953575599)) (node (lf 1144037465621479630) (lf 1103478676869480486) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3195157) (lf 7231817312605183361044) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p36131 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b41ab5399855612cc3e5c0650f9521de06a87f911ee21dc1f8539781aa1fe447b887707e94e563f980d485070a0c144490b924e242c38e539387c60e829c8c627271f130c2b8538d80ca0a6c01e807aa7171f7c42b538981fa0a7c187800ea5fb019401f84b500f920ee0f680db01da1e541f9841906b5003e032931b11aa20ec143800f000a4bf298dc0650fc6202c98d530fa61e0a329c3c2c906a54c0e00a80d526061f1a422c8d510894e160788570911b243c446538384b20c1244cc87b11314e06213835aa6174c2c06a537f80ae0ba49bec25904f11fd63fa80d4a6f7041c1a95379a67a08829bbc06501ee028403e93758fbe1faa9b9c11f02990ace1d882b2a6e315ec2eb85a6a6df175c6a5536d841a4dae1928416a6bf03b49af5369811e0aca9a8c73726a14d9e1a08422a6cb0fa420e5363926a21a64938868a6c3019407e81f104420534403882aa6bf036c1ad535d821e0d6a251c0730a921134251535b908a23543f7535986460d6a999c093020e0bcc9995357848218da9aac91511011d7e3af93538ef6244c49389248faf1f5c45d53518e861d7a9a7c9351193249c464534d898a15b2947c3490839245648b89148ff71fec06a48c5918a238449d48b5924e22d243ec73d06c20dca41fc83f251e0d32433c87d10cd4d2e3a585df0f354d261b08370926324cc49892d0a68f047c98853458a9a03ca3e8c1030fa11bb603487f910720354376828ea6870ad4420c0d5260621029a0c91f107d4cfe1278669051d20de4878836a67b20ac3efc90f0fbd4cde034829f266d4cee033814ca623019c06a931102a54ce64998866a66f00ec03d47e992421fa291cc71d0ef648e448453358fb21e6a473d22711cd4bd638e92f511cd4cce02b80b8a66320d4997c92110814c3e9878836a65b08ec220532180d24c82995c1ef036e0354051930b8fe6247c3f347d18126013405c47c5906620ec3e287d10fb6225c98553298fee03523e5c0d50fe61fdc3e287cb0fb6224c985d30b00fd4c9e06a84930fee4c964878892a64720ec46a8896a643093c144531f8896163c24c531d823e4c4a98dc07b00060532934c05124d12156050834d0fd2248442a531981324c5e2a380f2a62b4c4406a5313a61a0352403c90f100d4c46403930f921e1fda986c7f92502053242cc7d110b14c2e00384929007247c401530980ce00f407e92eb80f6035497587da902b23dc40a52f3a5e6035297cd2f910654c1e0fb814ca60b247c419481192422042447c91f111d4c0e49087f49147205447b88a2a603209c11152f3a5e61fea0d6c09503594bfe06d83529013202447b8838a5fb053403d92fb90064be648f87daa5ef20a43ffc9210ffd4bd64998908a5e70a1c978c7d110754bbe192810706ad0a0e41d80d50fa21fea13dc27b003a0a0a0d8c09503614bb61278286836304a40d84853869a035442992eb923e1fca974c071065e095c14b49018e0a1f563ea8900a5cf1d0c3cc92e5a4521d72971c073089a129a970c01f006609e2927c053249d4b7e3cc87d992621f64491c9230ef54b760858356a5b702540d852d981de105a95bd2b710cd4b5e13082630e654a861ee85d325411f5e3eb891aa5ab02b429b52d3831a06f2968c7430f352176493885c8fa724543e9888108394b3e19b841ca59b1cec2bb8584a59703c430352b98ef6184495c8924a5931d4c963c73f0f7a0e943bb52c591be1f5c442841ea587096c01a487d8fb221f2960c60f0e7615dc46e88b70b094afe1a49246a57b183495dc8b52573249c46d485f90be107c3e98880a56f24cc42d52b586e609763bd825d10bd1d8639b8760a567207c45bc917116d231e463893310354ac63a787aca55f016c13e52ad919e238443752ab91664aa649988c6917f24cc45f52a7903e4a9648b885ea547174c056823903cd4a8611b80ad03cd49063909240a53f0f743c8529d86560b1a94dc6dd0b9613f429652998f2e1c0c498893311f515ce3068915122e23722b4c56901be15ca94bc7b50ee94a5639d85770b054a4e00d803108f54a461fe83cca4ab115492a528f923e214a946c3d707a14a2e06d80df0c0121ce48f8872a5131ee4943c3db0f214a1603984a2a5072254940c8f7101119e633786790e6549fe07280eb006949f639c865924f71dec475825d922e24a212dc25b04ba1cca93cc0730a9e128a93bc74f0bfd49d62ac80f2a4e7173c29952718a9649be1048600a4db1d443bc526b80620522934c06d09b6021a933c6e10f21499639f874f0eed498e30e92618a9615c292fc06d0216021a92ec10f06b1496e087925988620d6a92bc3270dfd495604c854f0a05494e31586230f21494630d86150f21493604c844f2499180e2a480730976113425245ff8c0603bc2ff52498a924922927c06d021a1344043524d8a22151c281524b8a92131c2515249898e15c2923c77b083a2494493887ea48b1b8439192438ba60f7c3c8524187ba48fe2e98790a47b169491dc77b118e48e64998922a46f097c16352358e6e1d7c329891311d3249c474523385aa48c63bd884d120624aa917c127026207922afc55f0ace03ca916c7370e861a4434a86970dc61d7c915c79924532444913c9331261489639b87470ec1488e09881aaa4430d1c385521f8bae15ec2d2521d868e0b523aec7370eb9) (ReplayFast.packedGroup 6 0x513e2a584d90ae14fee17c93faa7fb15e42d2532384924ff49c6428ba6460a2aa26c11306b512fe25f84a4a89706dc11053eb80de084407952af80b64fac957544988561e42a23d3750145511636e86d8a8871bdc3d5530190064c02a20c41707b250daa1fc32706a550f61938356a87713740c1543981e215aaa1bc36707a10fee1fd80f2a86b0c9410a93c2a4eb085493a483184960ad44188276a8671bfca18c6410db150be2228490a85b1b7c1835337842201bc99b542b8446028ca14c7e91051509e99f847ea82f1564a0b542587260e2c39954238aaa12aa93ac33324e950862aa84a8a6474c8c24b541f90021faaa0ec6410d21506e99e8222a833155494254178f5250029ccc2cf273150561b083b4a6b70b349ad5413806609faa08c5492509503e94087cca81b15242b5540b8ee21b02a04c2fd05f61e42a03c65b0d7d50162c7814ea8072274980540186661bfa9ffc02504f14ff63ed9305050d4fee29380bca7f3221c3bd43038aae03ca17fc3030f1a0bfa9fbc3dd03c94fd622684bf08fd4fce36e8790a7e349ec32b53ef88324d829f6c60b0b3d4fae0178148a78b1fac403933aa76b042429180bca753113423f53a3908a0ad29cec6df06094e66021824b26b702849ad82b4907f023c165824b107d4e569d2807ea7131dec9bbc887083d4cfe22984510e654cae03d931fa5f64c1a932c7b524c920c641888428fb31f643cb530f924a4c2e46b860c90ab03ec02182d110a94c26088856a873f22bc4924397872e1cac1cf526b851a4c8c24941538402054a41fc30d107d24ce00f926a90ab022c42a492f81164c2a141c069050524b6034930e8ddb0c74376492b81f24caa494c0912731249e18793a28f8b01ac3e2492183e24c22159c08f0565247e04893b4922f01ac99f490f8a7a4c7a486c08b26ed05360f8814c920701cc9e248f983e24e72479c1f1271123b604593a880ff019403f407b80ca01ea040c065010101f6032807c8107019404146558e72195232bc7390cad06460468190850f01a414340a58116029215ac08f0569064e0468192832b02340ca449580d61252249c06b0925028604580a089df0244277449180d6124224cc06b0931125e0358496851701a4145428f80d20a3a144c06905110a36034828c829f019c0a7415180ce0542276c09109d913c604884f08147022c05143758e7a0dd21b9c73d06e50dde39e83768b131cec2c445878e76161a2c2c73b0b090dc639e8370856f023c15b44f3812213ca3b1c7370ec5160e39d85828cb31ce432c46518e721942329c7390ca523ae48b88f29187245c46148e1922e23aa46fc927121922a649388a89093249c424481d924e20723e4c90f0f9120c648788309003243c400489d923e4e523e1c91f0f85222648f889c910f22244434871911221c2432c88910c921464448850904b222441248d791c2237a467c8e1119d22ee47088ba915f2384457482391c2208a456c9031159226e481889a91ab240c47647cf92661f3a43dc87b11ad18fe46a863e91ef235447c48d391ee234a416c8f710591f1e49087c691172484445482f924220ba3bdc92f0ef52496496877a921b24943bd490992561dea472c9290ef51c76486871c8f9f242438e463f91ca18fa00ac7cf00291f363e680148f931f2400a47c78f8e00523e1c7c300294de607e806526f14fa61d881f9062e0fc2976c06925d94c1e08f8067260d4f960f793e4a77315249dc53498e7a4d2294ec09725394a5e39f9296a4db1cfc936524b80e6492a924c10d2491498e08892628a07026428140c18126030205ec09301790a5e0388296858f025c1635237812e48da3b9c73f0ee5129603984a48177024c05d40b9812602e205fc093017d021e03680868eeb1cfc3ba47798e7e1de23bbc73f0eed488e04a9222835702540d541a9812a06a20d7c095035d129e03984a6895301cc254527988aa49e292fc05124bd49a60869268a7cf1edc3c8533786664d1241fc83f056920ce14f8101061e01a44199336a6f34de403d53e5811a046c0da8190a7c7191c01a53e18a4615b29efc861109b240c42653dd81fe4cda0f1c7210db107860f1878f03c14e5e188810108360d329b9c6e10a5949c60fc806926e5179630e927082a7179498881530bd2202c43c83f48bcb179c2f29396895701cc25553db8c324f661048606a7af4c6c43cc8d510f110fe3c0878f087110de21f8783086d229643d88a4901f247c40753d5811603ec16880430141053608c814ca7a70c1c9e8c10706b54f3e04a820f27854f3612b827ea797036c06f86089083210415b53c980da014404347f98aaa1a5206ac7f901a94f1e2cc8636a78b044c2a480f2a787044c9e0c54b01e54c2e98580a4a77f0c9c1ad530d80ca0354032930ca77b106c11053bb911e1f6a9dcc071098a19f425453b78a0a15b29dac44b09e54bb618a92eca767044c44953b19122227e490889e9127025c19080f28fe7019406a87f3123e1f6c03f800505051fde06a87f30fee247c48787db112601f40038490a75f01c419180f290671f6c48f883325d94eb606f80f106ad4eae2a58608a75300e4052530fa61e03529d3c0df06b54e963ef8842a73303fc29d9398a74703fc2a0866327314e8606a87f70fbe01fa9cfc6270ae11ff63fe80d4a73b01940a7539b81b6)) (q (ReplayFast.packedGroup 6 0x2afc046808f134228141f489df8ef621c41dc49a1a9a62aec2e689b90e7e22c43c88aab0e721ef4514808b011e24244d0884d298d26860d094d3157617344dc873f11621e443dd8aa113420234045808f2a160b047b749b9811a023c1ec89df140a0d841dd886d109a53224d0c5cd29a62aec39f88ab157e023404788b10f221ef44dc8a2903d207ac0d08217140a0fa41dc886910fe26842104a598e7624224dcc5cd29a62aec4558abf011a023c3dd87bd154228a4a5b89b9016e2964a5888a72672373c0d094eea96f534c55d87bd1452022c047834705b22144a5b550b8b9a07346e7c8ab011a02440478dcf09fa1b742e285c3214a1cb4369832d0ab21bfa6e7c60b011a02440458a590a1622bc4928dd11b9e151ca84c1090add541e1d48776aa0b11542525503904a0702a80c6df0f21120e39e890888f311e400f848293430d244d054ff92121f5438554fd821202f2a7dc0590a36113c23d54f991762492a7bc5db0c1d534ea69873711bd53d645a88e90ca21c5c2c154f38bce16b2a78c577116a160aa77ca0529db0fa41dc54eb8116023ca5f54e990d64a9443e54e785824a32a6dd4db0b09539611d843aa9c70f8c1e654cf8b96533aa6ec5cd29b9538645a85df29bf236c30654dd834217022d4c5db0b51536e45d891b0ec153460468091293e15e446594c5916e1612a52c71b077552863a187609b030cac20b4a81919e5312455cd8111564ce43da8abb0e6e248a455cd810f6e2a84540891b11ae22ac6e4c5d50c192a066c087b529a22aea455c8ab15222a044898dc8950336043db8aa1011a23249b88a809b9322ac54894a11b021ed455d87830efa1d5c6e48733294a281420687b30d9a0f2aa52c08d011e0eec38a87609b930234047835f06ce3722a50cd810f6a2aec39b808d012215d491d85aa94d3161409a81eb1297085c30948ab9b021ed455d87b715421ee451487810efe252c04480910116536c2ba872d150229a43a388ab14b213f42e186d90da60cb437b94a1103e52b44b6819b01e602b42998fe70ac6167aa50cd810f6a528455d48ab8122022ca5288ab0a15536e6c087b515761cdc3c08091011616fc27e8a59073e142aa61c7290b7d3606a618d80a9b30f5c3c854d78e8e1d849aad355083d08e611c822b01e55326045808f07ba0f7c51494c7937252fe1a382d89b03360455094bf298a2a44a648a5914d21ceca6354d582760702a69c91329a353443ae87471501534635889a0a993360455085f32992533e27e85bea99313f46c08aa10be6252c04485c30e521ebc10687ab06661c8c36e86f70f2203cc1df856528c608e431954c5811a0244a6254bf811a02442e494c5152152e61f1841ea96b07044ef813b14d152ae99c881a9ba70b0436a4dcb919e16aa6e4c3bb14093606458894b011a022c04794b9297e2a44a648a29296a2814a5587910e461cd439294cd295a25b40d08d810b8237241e68dcb1ba617f42fd832b292e05d40f254cd904a1deaa55c08b011e52ac1eb88211372277c42682db04da2682a5ad4b5011a023ca6654c9811a023ca648a0513be532e39e94caa99b277ca65c92306c24ce41dd54c9916252e41ea87910e6a1cfc55d8aab15021d1c353875ea97f52e445894bf12da023404894c90f221cd44918a692552527aa64c08d01225324a6185aaa9930234047870d0e36248c3bd9339104a0eeca568a0507aa28a2a5fd4b91162023404894bf298b527c53454bf811a023c46892a910e2248c387873507761e441ec8a04a9770b041e554b9a97252fc4b654b9a97228a40468091295a208440d8825115a4aa4a5d8a910b561c343bd54b98eae023404894b9140a0ff43d785d5298a2a442e585b10b5e29646e794c7873e52c2a62c08d012216a4a61c8cf298352d449254bf811a02442e685d314d22a4452c949f296252f645688cca9731d5c0468091011e52e41dc83bb07c61c3c3d789091246175445692a90b522a44a5dd4b10b962962a5cc871296f1deca5ac73b14d152ce1b083ba916322c4a5886dd14b152c6048808b0a1522c655588b110a2022c04786df13720b6c13789a0a95f4d4c3b047a78f4e0f32a56c08d011652a2a55c08d01160f644b694a9843a06faa53d3712942232aa52c8b70b0611bc55554a3842e10eaa50c9150ec1527e2bc85aaa93b01a444b932525e2526e994800b05115266048853f1139525e049810501e552562e585c4a927113425e9284a923016405d548f80b609faa46c2ab2917112c259948989264f069dd807ea507082408893c0921f019c2c7890f2506053aa43c04100ce03e4a42814d10061f9aa42c1bb0141520e188841b07e1520601f80ff055612d403f547f8c821b4a43bc311083621daa3ec0fb0a0e0114052547b81f6141c022892ea8f317440f55477807e12c42499475a77601f2a39d1a5233f12c48cf54719fda19a47ed546f809a02eaa36c20b025206a2a35c6e10a6918d62dc92228c5f166431a87810c5d51a61928356a8530284a148222a8cf106c0f99378a8cb07f499d5463835206b409885bea8c30d5c078856ca8bf044c1ab545d807a01fa9f1c64927c5516e2d08600a8b3152c303467f8cfe1a143995399836e4e6222cc45908ae1cca420c08f062e0ec442054578c4e15a2a2ac325084e5132a29c435085e1e42a28c5490949) (q (ReplayFast.packedGroup 6 0x4d1ab1ec9132c7721741b8563984e24d22745ce771d1a39c40db8e8a9cef58e473b81b91d7158e60dd81b51ce958de1398658a83f028ca0f8140a913004c0029488a52f1d3c94b562b87b258aa4abc957147158d6013801708fd58563a983a52b8151de1a48422a2771114a3b5107938209c45114ef180e601c40368ef1220e0a9489d45af874e16ba90dcaab10c20dc2907d44d235d45ce0368f388b5f16bc8f180eb01ce45cc3da8606a2e703ac07387770e9e181a8b8c28f1012053a8b2d20f22e2459432f9172a41f486c9068661241d486e3318669243516beb1a87710b5e03ac073859d0c0e5852b1ac3a70b5e58d24abc95702762712b1ac0e901ce01c403783970ea60e74ae08367082d58ce985879aac631b943cb530ba61624eab17c41d2c5b221c49e4f0d85323c32a5ac3df296958ae2e681a103c958a607480d906b5589e2e68790ac4b566c43e562380e201bc206910986ce0e82772d10905463b92b10c29f053644422d7c59d074e16bcb0a561d85363cda2d7c0eb01ce18043da873f01b2009c00b961d0ae216bc23f806d1e2e01cc8e691c1096226222d7c06d1e2e01cc8e6806f20d203a406c8063004e005c14f829b232244841ad835705be0bcc16483db05ea45fc7e48791062a00e407b85cb0b5e16c423d91d7216a470429d850703ee24bab0fc07300da3c4c14d911eac3b03ac06c80710ae2452ab0dc017004a09fab0cd5d529bd585e30688bf11b158568ee961381d603642b8561180e201bc2018396ac1f03ac01385130b6a140aac7c7892b1d583636786d10d15520e0f99482ac170c3c14147c58f8a0a22b04c5cd03d5581e24980d30511581693f84a4ac07155c25256018cfa559aaffc6f30c821a2aafec7570f5957ee18980fb265157e62dc92daa47f0f6491f55f783ee047c0a755f588ba1ccaaf9c0d901ae113c02e8034abe316ec92a55ef862a0a3aaf6c05d090157ae0818086a6ab4d543b1496d839e25b2af4c2430aca18caaf3c3df03ce51e4af2c12325b552de1ea94b6abc701bc0368241030157860388297005603caaefc91311d21942aeec8c7037d576e3aa87aaabb31d143ae52878f7e4a1aacec7130e2a5672aebc5d10c65565e3ab84032b2d5756354846d29e9574e27e8534aba322bc47755cf813e573648488ad0a1d572e1cf8508ab930f7c37080b7060950c604c8097286156a639e95a8ab8f3bac8a284b1228d23fe47088feab8b1cf4adf55c38ea257063de8774ab7f23949528370ab7b0f8c3d655bb85a23e92269c5cb09a556e631d87392471134e04c80932b72135c269852eab73039406b8099012600b400c857108fe14baadbd40f029956d61208182ab67090422055b19176160a801c5d30a653ff68018ffd036e3d32ad3c5c92b4d56be1b995ad90ca24743b055ab8ca6218646a8860ab470f7404980952b453db61398f6c933b1ac4353899caa07540c3bd55a984ba4d22ad3c099012a17cc2e155a58d621d72ad1c5d10476079aad0c6ab0ca5567e2bc8584ab3b16141b9959b90ca22f24d3c6ab134d566601c807aab2f1ee43d7466d8cda1ccaacac9092b271f54381559187b6024c00c80970056563e13f8306ab1b2404484558b92122354328548b8a76522aac4c019005609fa31fc9090faa1c1a00ac63f0029561e1b092b4ab0b176c2d35583807201f49ba88ecab0308cc21d557f812602542e8823503cd1f5e3eb8584aafb024c04a815d02c60782abdc0e301ae0d5aabcc7d512115316a6288e4aaef53e42c155758f1e11023afc7370ebd55ce194825f052d55c697e956fa5f64ceaab6c3232acd2de65c48b7908d62da2ab5c7110e2e1642ab4c26504ce1ccaab3c257052d5596a7e83df0175558e303956181b615ba9d8d3b109e5557e089856eaabb01a412487c2897f113425f555b8cd2125aaacc0910a7a2272aabc2ab22a1555618d82012651554e07d81011ced5546106954f878e06a2aa6c7490f31552e0879549840e03caaa3c10f2a8b082407955438aae12a2aa0c32106ad54fe2a4856caa7b0c8416f953b84b20b1aa9ccfcd00824082498c931122154de2bc85a694ab5494079809507a128cea9b8a3308da2952a9bc46f08d22902a9ac347248d54ce38295318faa2462a3ad47509214d3e9a785a6aa5f04440828f56aa5b168c276552b902a1fb4051419183ee047c0c85529a6ea0282a93c8d71249549604b832b01e5548e92a95218dba1b52a8fd24d1ea9547608c811f1e81546e09792daa74b4e949b45519859a093c9b4551780be09faa8ac05f0069544e12582cf26d154463db87aaaa1f190c3ac8732aa1b0d441ed86e1015e0c12a85c30d04960b2c15a55058a86197c24954ef81e2037c14b801d010d534e2a79504a62b07c498a8150a9930f1c94e54c787c60ab41e5435d820e02f21aac35d01ba0d52a60d2a5110152de1fb8367079552d62e980b703d5528e31886330b3215b26e7cdcf168e1aac6314dcf8d621a9c5a24abb9576110255fc3e329452aeea1a8636955718ec3294aa18c761f3a502c57714092a462ef8a81a696183c514c8d7127528169a58585116e24da4dcc59b0ba218c24d0c7bd0f2125b609181a891575304411808b115625b404694b49163207446d48aba98222ac5408a9091572aac39c94d3157617344dc873f11621e443de8a291156) (ReplayFast.packedGroup 6 0x3a6c2b686dd00da35d434b894900e23bdc0378eb300e63cbc0318791085a494c3b687b7142e3b5c5418a870696106cb3392e69d371854039806d1e5e01bc759858f00e23bdc2158f0b1e760a844c649218f0605b4318442d8f7e1e442168630885701b42158e99085640e425680e901b2248425896532052584ca2691eb250e0d5a490c0732061187e0368e988857185430f892123b610acb1449218f121e0c3c685d5095a03ac07480d90ae218c4a29944c8c3f01b430f8f1923b612b407580d900e615c48e791db095a01bc03684b12cfe470c8f59253030d187e30a861f086658a230fc5d502da18c4b1484ad2c26109c30f892114ef01b479a4a658b1e29da490c54100e201bc03190ff22ce41e48f880fd0b1e2524b23461f895a584c990461b80e601b47974615895a03a474d903314ca3c9c30d861f096218544908f8f23b6496c31b4f8f895a12c430a967f0c3601bc036897723d61e447c7818701d259b24bbd67f01d603a406c91c3289a499c2b64615ace247f430a91f892433c9c74d903314ca186cb398e9b20662994793861f096201c40378f8f124243cc837915b11e6467a4b6c24f0505248674d903314ca3c9c30f96811f1e01c403780251242411c8309053291e0a7c187904b12da507c7b382d112ed25b6037807120a6092407e80e700c60f5c4b69043011a07bc9c687db260a595444e49219d3640cc5328f271f1e593c25680e700e2009c00b8025124244f4870948f01fa07c488b938d0fb61f849a0882d0446089420c8f9307ae25b4856847d036e148c7de4f93836601c489e941f07c23ef41d581b7215a0f0c8bd83152a25248674d903314ca3c9c7c7964f00e2009407f892121ae523c0f8910b007a0a9403d87e1105a088c112841b22aa3e4c1eb83bf283e42740db8f9e9f27039c038896d265642727c7c61d02da478a490cf270c3e299474d82530a0a14447c7852305922484b4180911fcd3e3e793829f1d363e4c7c7567786ee483e43086589f27483cb3b4253895a094a7c7c29f12ed2486187829f004a141428896831f1e3f9ca47853b12423e4ab41c29f01fe00e405287eb0fbe01eab40c4ad096259fc30d967d2ce559feb1a8e3eacfb12b407580d90f2259ee36e856cace759cc8ed461f94ca187c990c073240544ae18a93208c3f2994037807320ea40cc74d8f270c3e187487d81f101fa01c48b1964f01d20094a47912b271a1f8441682250832513447991a4a3d703ac06c91eaacf30a6c99152678856499c1ab5677868e2612b3ac023002e0522909c337053e3bc2907c023002e0f740a4461f80e6482230dc61f0f7e03a4808861b2c5246b2808d20f2425187e25680eb01b201c40378063004a03fc80884b12cea0a7c30f91fd242641fca47862b0ada44cc88085050a4600f40f884891fe1187e037861f0c3643fc4799078aceb45b430d9166a0234044b3b807311e659d2b3bc07300de41d2b3ad2090c3e43eab39c16d0c6d59c601380170b9e11ea793ca6500da3c9c78c566f87ae06a2793ca65204e3c9a244c30f04920b44244541f81b2005ca0f4489925e029424487eb106e0a22793c4ad00e601b47978f27095e3cec1d386c0acdb10aca26560b8532582ab35c74f0ee547ae290856c94cb40cc74d806d23d6299430b81751e3559a607480d906ad29968f5806d2cd23a6a526c1a106ce0f32519ca33149a11ac532566982ea3c5ab11c7572c4547ae8198e9b2cd247aa28ac0eb01b214542b656698962117c039966b0c2e59a2b35c07302ea59328f5d0331d3612b4013801723d6185c0ba847f238156b6ad6887cacd305d48e851eb895a59a28d0d1eb28aa4682b34d63502ea4712b21d1c10c2e4712819d6432065596e256859eacb30a6c890503380da596c81984ad2c6a12c425680eb01b215c48fc5033895a03ac06c80732c865962815c4ad0d814046039807122c53a6e74d8073202240ba813c4ad2c6940460398e9b2066402c30b9030a01712b4b094e9b9d36593c25690272c264044b0d900aa02301c4808829b1325409e2568e9b0962009c00b902b2cd211fc81356698c2e58d4814502bac6a40aa129c0eb01b215b2128c25304a21f3ab33c669063a4ca4992849900224c42b32c7cf12213a6e0368e911d363a340bd8e989d3701b474d806f042e0604b2186171d2d59863ac8694ac9f12b407580d900da182cb2796610ae23a5ab31c895264a4a049948009029d598630596609e4b12bc7925661ac9e12b407580d900da59842b88f16acc305d4b27806d2cb703ac06c84ad0ae23cd2b2bc023002e174c0a44f0d9e1a3be2979c30f00c64bcab2ac489051124ae046892aac9f5954b2b81752c9d595eb2b86972cb615cc3b1565f913e20d2b2ec31b001d596eb2a84ad0b5e03ac06c8071004a15c48b3948f225e0a6c4d15657acaa593c25680eb01b201ccb2b81752cb315c4901565789665954b2784ad01d603640ba857124291a4e42e83768d1f1a4c393868eacab12b407580d900e659542b8902eacab12b425896132c6a409ab29c027002e11fc6d4565180724baab27c4ad01d60364b21857123b559368e6964b89624702a0fc1dd0171422e0dd941e9ef33de484581b91f153de60dd81b51ef1592627e86d2ac8f0c6c98a56458dc202dc29b5643895a59062d7859eac7f112c276534783ee)))) (q (q (ReplayFast.packedGroup 6 0x3f403187db0fc2200c44e882d11f2088c30585dd2c8124fe1df842d069603f407380d900e601c40378023002e06cc0dd81b522c241cc7ee90bf03e202e40d482c9075624fc99982e3225246249c68249062a4e9249fc06f00e641cc0389161234624fc812495f8b9614ca49fc07300460c3c18d8315233655448bb489b869604d42cac06f00da05fa25bc0e701b2008c00b81d32cde02e21dfc3bf03e201bc03981f520ee0d2c03681352016185c0c043bf895a03ac06c8571085a0d2c07e803b026a12b406c8073002e0efc41587df00f612dc2ca9565113624fc05c859b05ee0bec35986c12426469a49fc0e901b201cc00b8025296a0d5c13c8e96913701bc03681808b2b1f7c03984ad00e2165470286b522c5165607e806d026a12b4037938d0b2a060435ac6211d2516560398017004a09fc6fa44b7885a0d2c07e803b10561f7c03d88290fd204d4039807100de01b40318dcd28f23a2449f81810b36257c4b1896f0e7615dc3a386b50eba2464488889b117e12dc2ca846908c6046440087c704a23e6a6e6c42d069603f401d882b0fbe20a43f484ad01d603646e68e29276e028a74bd2131de24e3488a4e95802e4ffa746c43306a538a63c787890f1a01cc07480711f8a3e6c9ee8e291f6d373607480e701b201cc0388023036606ec7bc8f9b03524f741ea83d71d190efe305842d069603f407480e701b201cc0118223044a06cc0dd84191b9a3de40d48e8907ae0efc7e7841b1d1b0d4c7db4e8981ce06cc0118073069610b46e68f79035617240dd8fc5095a3a248f58fd7096a3f7ca058fe29d1301cc6c687910c4a3f7a6e6c1b50366039c06c8023002e02ec2e785230a2e3a246e681ab01b2005c05d85170b9e01cc74687231c8e185c2df4e8d81b2005c05d85cf026a12b4037806d1d2606026e6c073095a373474990c09d1303640d98017017206d407e803b01ce01cc038806f00c6008c17682fb07ae06a485e9091214642e484c9041088e4e3408c8dab0fb920060dd88009b57023c12787c6900303e4051461b9002204a0e4c0e7004607241df81a8885b01b4039842d1e5912260dd942a885b10b4244861b0b3601cc0368f310d5e01cc0368f310d66268a244c06d00e6122479744b9808203e484544898d2e01b40398f1301d21dc425c889b12321d8c1d189a3289a28ac1a48f06885b01b40398f13074e01b4039965b1e5d0d2e25680eb01b20d2c2b8848900da3c5c244842c8c2b01cc0368f2d1e4a3cda216c42d1d2d0d2e244834b0c2a36ac0368f3b0c4e05d47464dab8c2a12241a5806d1d9a189c78b46159b56182c244902706961854256807300da07d47448d691d223c4c7888541088a3c5c3108e951d3a39fc74981dd2ce93a763f880eb01b201b40318023011603e402287fd06360c542b68f0f1dfa141405181b3036e554475e4e9580da01cc789806f1d52163c2a080eb01d2226443d84990bde196c33487930dfe3c7a744c489069601cc0368e8902ea3a52749c6250f2203ac06c85270ad93a2630a834b204e1224256806f00da10b47498e89095e163c74e8f270d813cee0ba8e969e5701bc0368eb0946712b45194e9780da3a5a793c06d0ee23cac52f846d14f53a3e256806f00da3aac257940b1d6d38a6219944c9b5712241a5807100da3bac0ba8e8e89130d2c03980711e4e12248a38175201d122679d803f1e4e0d2c30a80731f263ef47fb860b0c42189c3128ffb03ea122480e8e290f2259d407e8017004a06cc1ef8f9f04f2587a244c62100e601bc0ba8ff9091236ac2199022891301cc0378ff9091203f4074944d2032409614f800ea04723cc80c4ffb80e6401c0ba90e49fef402c7decf27069601cc8e68175205d3e7ea0d807a9f273cec25a8f27069612b47c9842d00e6502c81a4f93a04e12b407580d900e659ecb264f8f85a202927b3c6272c253cee03990271e4e46f41a5817520493c9e25984b10c2a409c1a584ad01d603640398f271e7659342b88071228a163c0ff854100c6189c871859b01fa252430f8a832cce54cc3b14f3b895a0d2c81384b1096605d4a05902c9e4f01bc83281751fed3c2e31390e29d3701bc03681f503fe3a8274cc89f09dd29deb14843388665122490c771205512260388073201e0c3c18d90192046109cb14442d82ea0d2a215c86506ed0d2e1a584ad004e008c00b842b0b9e174423d8149091110ae215834b095a03ac06c856b0a3e10b4244c07300da3a6481884b1205110b61a584ad085603ac06c96570ad510ae30a80732072480c038806f004a29dc8b39079291e163c897829b13190d2e30a806d08560d2c81c8f35264201c403780250a82459c83c91ad291e07fc2c780ff053e44bc4a4824925e50d2e21586150baa12b407580d900de018c012834b1d36402c78584b12cfe3c9c2168ffb20c241bc49080ff053e47aca479253209615b4823803d0a0a148c0fa84891ecd10b630a8f0b095a10ac1a584b11e4e163c2569635085a467a793c0712c6a456a785c07300e2458c039806f20ea10ac03991a5061e0d2c14f80ff0c2a07fc0074ef781fe0a7c187889d26221f6c001807a9d370d2c039842b0c2a01c403791cf20d645348c9861f8b1e10b614f898c869701b478c900b0c3e10ac30a85d5095a03ac06c807300de01b44908f0b1e5e3acc2a081ff0b1e) (ReplayFast.packedGroup 6 0x17bc30f843302f60d2c256862b2c261884312967d00da1e146b686b58a6a28ca315c53b023212b4038806d2016185c35a8d791ac235946b3862383fe163c080830f2621187e30f83c3012212b407580d900da188c28b8d710d6a15c2311c3c3095a03ac06c806d0ad6251435a894708d235b230fc3c3011a024404584ad01d603640368d5b1cea3a04b0785150ae21856312879087870234045808f01d2039c0368023004a185473a8e7b07860b1c1ef81a88c2b023404880d900da005c25b95650a2e3afa243c805090e1fd22f7c02702a60efc49086148bd720ac4138807113a121e243814e8867009c0a983bf03920d2c256843328161852219c4ad00da502c2f584ad281605ec07580d90ada15c4b3486210c2e18942cd86e1086517ae6bd84af1ad910ce07480e701b201b401184330f220d641ef82f707ae06a473b896f12c6163c3578f3c804f009c0e484b30962054c1df817b095a409ca0590f4804f009c0a984ad01d603642f586210ae117ae01381c909620d2c0a983bf095a03ac06c80630bde17ac2b880fd023203a430586170c4a188cb1a81f10232187c403882b044608940dd8419289a3ed2311c60b03e203f407480d9002e10bc30f8807250220ac3f08223044a4e340d9841901720d6c70c94092225187e4219465234117be0f880fd004e072425984b10696054c08c84ad00e2584c30b859b0bde187c421842f22b9187e30580fd01b201c400b88071056088c0d980bb0a461b048af45ef82a6185c30581f1069604640e48071204e3e648ae81bb2602210a2f5c1f101fa04649ee829f061e1f6c3ef8803260a23e424584872935009e1a581c9077e054c25684b10bd60e8cb148027002e11fc8ce45eb896212b42f58071053e58d48ac45eb82f6586c07f803b00f61f6c9828803023201c481384b122b243c4893830f11f209242458288886b16043994153869604d403884351bbe054c8b395e32c5246b407f829f061e586c991912e82a70d2c09a806f00da054c0c0428d8fb64c14146415382a6377c30e86230c5610d40e484b1095a01c48ad91fd12ee187c8cf4153869604d46ef95e30c3a085c30584ad039210d42598119077e018c3f7842f1c5207fc2a0858f108638144a48a17101a21ec3b185eb0bde2474443841f08460fac1f480ff02a538a60e4834b007603a4038916d1fe24844808808b08964f743ed955d2c3644ca702c58f1bb9377e25680eb01b215c40e484350962409c8fc4ddd874e2a0a6e6c13b14bd10d61a5813500de01b40c0806d1e6a07241a584ad01d6036421a85709283108c30988d7110910d608c80e701b201b401180170c16187479c81ff0a82163c421880d046a21ec4b185eb0b4206ac76081b90b463a0c799851701750efe03683bf1e2e12b407580d9086a15c244dc041023207c49e28800886b226c1df806d0c4e3c62217c0eb01b24f821dfc3bf01fe072425884ad085e58d48c5442f877e03f407b81c9096212b407580d9085e15b42b884350a463c2c8e144359f0e189c7e5442f80e659341df80f71f9203f48748e2d01d2036400b835b06ae08cc21a842f05f202ec2948790877f01c41df894122964e34b0d912092830d2c1df81c9096212b407580e901b201c481391c31c4a45149c693dd223a462c1ab944d05ea15c43109286877f409c1df484383fe50121dfc7db10060724258834b00de470c8e0906502320efc313964321c6163c47c43bf839212c480591c08393210c03981c9077e12b47b391cc927f0f8c1cb484380e607248e747ef804e005c288847a8393409c0e4442d83fe4cea0e4c42d00e60d2c1df81c902f6480a231c3470845072625680eb01b259ec2318073095a01c4037817b28e6391c83a916302324f743ed880328ca47bcb09925303924c1c86047c9a3e612d490242f185e23a52231c4312c5111860fe965c83b307643c843f1896a38ea1dfc42d069601cc1df90e508c6437c1f8966905f2118406c8017017601cc6ef84ad01d629dc2e8856b21f11186b3482f900e6377c53b852521f10fc6039806f208a046403890d5007612b40318027002e3e2c04580f707e21f243f580a101460b242828e9521a24e3412487dd08c21f1a3e4c07300de411408c880728ca43b4a2a90f887e301cc7c580f700de411408c807121aa00ec07480e701b2008c0d98f7903520eac3f790ed03fa0c6ca32800f10160a6c43c90d107e210641a982c905be1f2486d47ef8046039c0d483ab01d2036403984272aa2436c9c387c980e201cc86a824f062a03dc04584ad00c6009c00b9369108621143e487ef11da1414230c46108fa43ba231c34b00e601bc1df9045023201c486a842d01ce008c9ee830f0fb64d04401946521da118c0d9893f1f163de4aa881a921b60eaca8c493f869610b41df807308c606cc0379045023201c486a93dd0fb6200ca3287e310b20c3c14f80ff01b2005c05c82c9069a107c44380731bba1dea231c07300de411408c807121aa4f743ed87dd0ffe1fa407f803b095a018c0a090f9127e43bc2348463014636ac7c590db26fe4344aae8091128a145c87b493f80e6009c00b847b0a0a148c0518f8a877f0efc49f8e05085a0d2c256807300e201bc8b0907323464f7414f830f240625046e64e05927e0efc216834b00e601bc839811927de58a26e6c1f10232)) (q (ReplayFast.packedGroup 6 0x4ec7c54aa18e9a2a827c7c6b70d193e2e3a394da9ed311dc29b4f678e6e1cec6204f3b8dca553279cc2710d5649f279ac26906ed3cce033931485d7198c1754f2f87460e5a795c8df12264d424e2c02713893ca61a494fe9e4f0c841ad4f25ab360dda51cc02714713c8e36787b09e431d3c3d74f0b82460522784c20304893c1e2a2892e9e0b4d8c3cc4f038b0a1c6c1b94eff8e7604eca814efda6a61d8a77dc747295d3be610e84869de71a6490d4ef18ba2579a777c53b29193bb602f84809dc703e4a144ed981f64d6a420c1f91081072634d81c88bdf03e42f74ed58f0a563a767c08b2bf53b2e03495549d93152cab1490f83fe243a217c6df085d3b1e0218f8e9d8b12cc7924ec18b96574a4dcc23513713afe2a1955a9d730c94aa54eb580825212759c57b29e50ace18b82b29d6314ec48f49178632245a486c03912193a4e2e68e928a2b083c28a4153841e054a400c04110013abe2e996449d571a645554ea782125592751c10927f50536033814c91db03dc4764ea187aa4a4273ec7b91cf9251610789449d3f1ed4b354e9d809a57aa31ac20f0c693a6e3da92b09d2f0ca491b4e958cd21f12749c1a10b853a3e046808f29653a362ac832d01e53a262aa949293670b5c39e839f05ae52c44d94e858e560f2a16dc27305b53a0e11d95d685b348c416c49b393661b7452b49b39d061b7c4d94e83811e022c13982db10a21cf43bd49b38dba26ca4d6c367073125f613895a085af0b5c36f89ad068625f216bc97d0dbe1b7416b89ad13b62724425826f0d562384741865885af022c04782d69d0711bc4e642d78dbe26b44ed826f05ad3a061fe87ac9cfb100cafe4e7b8d3a09bc5554e79805e006c13f47f78fee000400694749cef1c2ca9887629ceb03fc3e24e738e620e7271dd2fb00f938a608480be9c330b2c9cb47c5a9121f12702c559042a1ea43024ddf849e57ba6d5c7b70f5d35c602d81489ac31d343a3874b1ab12b1e3548ac68d5f1aa435086af1aa5357e085835a95b7309466c813b16092b265638cf90d622dc2563c6b30d5e2eb2519c46f08da2d9a4bbc6990d521a9c67e496f99f21a7c67b487b807221ea4a3c8ff0e09251609895f89243092418d828691f3040ca3748a385be4df244dc64500690bae3a192e50f2d0b9e33a960284fb017c13e86c105ce0bac3b585eb0f22147c2b4487b81ee54a403d46b5826216f496d45158aa216ec30244b78dba191c27d86d28913122425b8adb04e22b8225bc26d04de2baa244cac715aa09cc564442f85820c021dfc23307ba1ee421d434b86460a5a129c059017107263a2863b2bbe1d72013c253004e0724037834b0962409c837434b80de01b4759425384a601bc01383bf039212b41a584b32c26502c83d43c38ba607aa1a5c06d004e01bc129900b1d61094e01383bf03920d2c35a83c30966185c31384ad00de094c21781f52816420a217c06f085d094e259862700de12b4129842fa8164122129c4b3096212b40378253085e502c838442f80de10bca058f6884a703f401d860b0912141412943c38d6a185c313806f00da009c1df81c9069612b46af8ea11d6a3a6c43d85eb096e0f0c28a8e72896f1504037806d01b2005c2179565096e3aac28285171d3e1114757811b036a168c27688a303251456037806d004e1ad40e483bf10f6189c30b8eb51d363a84310860b069612b402080f90376502c75b8515059250a228ac06d004e01bc0388ea50392198c2a08d5f077e03a406c8e951d4614547468ea690f712b48f58e8e8d6b12b40e480272c6a01bc79584b120d918ae2bc85828c4722d446d86128c3f1e5c91487608bdf010424445158492582a243d5270c2510ce30b945a804f409c01341538b7606aa013c02702a60efc1a581c9086617bc243900b02f6187c28a81190c16185c315804904a607c403685050a2e188c064854109123a12311c06d0c46226c73e462383e20464038806d0202122473c86231d0918ae0f8807100da3bbc7828f29061e04042c785412621145608c84ad01b201c403680171ac23b1c765830f0a2a584c30b8ed903fe15042c793112aa6145cab245158a2a03ac06c86158ae217ae3108614890f07240a980270bde187c21983bf02f60d2c08c807100da018c243862b0a76112c2f58eef1da23c1418781f102024c4a2f5c11900e201b403180490bd63b1c7658ecf061e07f4a329313100a554c3e38dab04923b249bf8ec48bd7012408c807100da018c0f885eb1e063ba4a32831b100a4c4c3e38dab01f2092477d8e7d26fe3b7a2f5c1f1095e0464256807100da018c08086b51df23bb43b8841b062217ac9f682248d6b04040f8811900c60c3c989462b895a01c403680631daa3bcc7848f2103e20404187841b0bd608943059612890f07240a980270bde187c21983bf02f60d2c08c80e900e201b403180250c563b547798f231e1207c4222804902020c3c24388110fd21f1c6d582491dfe3b8c35a94c9058e3afc1d581b503211ad616482e9290a3a02315c3bf0392054c01385ef086605ec1a580d900da018c00b853b089618ac35a84b72aca141474c8805029a4c1c75c46b58f1e1e3430f817b023212b407580d900e201b429a856b0c2e1ad47778f051e520c3c2c78ed10fdf07c408093108d6b1e343c786b48c5707241df8153004e) (q (ReplayFast.packedGroup 6 0x179c2bd934f0f2d541e3dd859b2a0d59ce1ec841103320f32b38c46d199d59be237846d199152ce2b093c6a58315e49604565881e52cc1e5455d8aca1574079566b88be139277dc7371df556fe39c95be9137190c44d566983420f32968c5790bce4b42462c8c50b254b4648989111192489c96885a692631d0c49856678baa55dab2dc1a122c152be39c94af11be48a43279028acaf22243f356558dc61ecab29c7392055558eae8885aa90b5214079450faac6143a8f8c57b23e2169aaefc8f111d2221c47e841d2bbe1c12b27c74b0af6179c9a7879aac9b1ed4790961b0c01591e05983c2a3df09cc8f753a584e24e92b22c18b03c947be8f78bc4ac870e9c3ba564186921aac382563d91be21fc231563b874e1ddaafad5f50e1558d61a392212bea1072b18c3472a6a58a646f93ff87c623f49ff8e9aabab1aa43558b2aa033575480c561fa9820dcab0dc7b51d36156479051f1a3e2164ab09c5510c01158e2ad8562860701cc18155bf84e656fab07c46d1835582e2eb860eabf7116425555f9a08e1962a37c3d928dd48ae9158760abeb1f5444154a78e8e529aaf7c0ef0ad557ae37185d522ed578e1a395e2abcf1d543d655e38c7e491caefc6e307c63a6aaecc34706862d72ae9c3430e0956361a3958c8c7f0d1c31f55d1a552169aa70d4e12529241646b8904ab6317541f1909cab570d2459755a180b207a2acec5d70c19566e2349188ab1f0e9c3bc4bcf805e00cc2c04345868a0cec06a4b5f8dca1c12598cb5f179e0d245984b5f868e0d0c5af558781be181aac2c469252955de37187aaaacb17543d75563915a22e2aaec5730ec1556e91d9536aaab07940f48105017952be3bd886506e21c54a5755538af2561216ac34305a955361a0841caa2715dc8c44021812a0084a89554ba9e60f2a958c1112561549e9b885d720f554662a8855322ed313ea8c8c590bae313aa8cc5df0bb6311277ec7371df9544e1e683cf012e53caa81c095012e0f3aa79c36d06de00d2a71c095012607a295ac73d2569536e1fe843aa9a314d4a64c1090ae152ce19687aca9531dfc3d6549b8d9a1cca97bc14125ee088aa46c7b907fa1ebaa44c5d720f6487a98ec0672639521611b843ca5cb0fdc972547584da0dc279ac1351e6951ce0c585aa8b4b15ec2d247998e961e62a37c1a12891514e0c5944986ce10341e65437a43a0ab4a15c367081a0f2aa14c273205b40b43af541f8b3a49b2a0dc8df10fe108a9ffc6e30e094fee09d94c4a6a30b441bb52358e8648d28f8c8c3119545de3da91769e470f5479187b923e148d69a8923512261c64b1d53f980aa02e29f7c73d29994fb64308aaaa173176c85c53e184e609c459853dd8c8a1cca9e2c27304e22cd29dbc5e70bb634b29d2c273165d4e1e39783caa6ef017423e5369a4f21a3a9adc26d174940b638a902ca64756ac1bb532186ce10241e552d1a5a2062ca7153158e7e0d9c979c7530e654b961d189aca5ab1cf446f47d38fa61d72967c36707a545ee19b917aa58315ec68852b7ab6223ba594c27304e22ca2959c78f0a6d4ac62e992d4a55711bc7f152918e76237a933c1d5060d225e47b88968c97192c91c525388de462291bc46d0b0548a62bc9188a43711bca7a52138bce34aa908c46f2045480e38f87210d1547f67a991f38b1e3d6a8f8c3fd1d0947be1388b36a3d7177c3cb51a3834a10442e087290f5d40ce2bb9032a3430f8c967519f90c20dda8cec8d70bbe18328cdc5bd0e65462639d9576a06b4a9445b903506e945ee10b8422a2ef1d3c3d546578a1a574432b516788b657d2215c42b0ef50d4e0898352a2c71c8c3c8516187aa0d9c1fb83cca2bf04ec781515d80ae02ea8adc3370601456634d95d8a2ab151c3164f03ab3a3c0a210c825110e08741eb928d0796062c1f194a90842026c19b8304a25f042405d51298b3e4532893c2711555445620687570f5d442e39e94aea1ff177c96050f9a9f2162287bc577298943ce2ef92b8a1e34ddc49e50ed835650da742ce850f5d43861b390df88160f2a86dc3cb041a06aa86bd27b0ca5435605a8304a1a304eca6850c1a5664b3285fc7510d2916962f385a4a173177c69350a387b6268284ec7b51e41291e0138a46941f009c50750998e6e1cf44f050918656422e1068416a1071d3491c507b9192537a83cc18b296541de01792da8ac7158c0795075842e107a839c73f0f761e42838c22701e541b6206906c94d3174c489891b116a235c534506f8f721eaa836c7570f65419695b9414a0a71cf4ac3504b8b0e411e45d88eea08b1d5434a504387364106105812903553c0e3b0891310ba22d478150358e361612819d59b0b0940c690f92ab259940be0888570a05b58f43b14f2387fa3c8a815c6a71df940a64898762a04f04ec10e81c2a04b18ec34c958a9e4b3c942c25023a9f2161a80cc8fd0e0540463b88ecca01f1d24b18500b9d561c1414c866a9ff7102c1cd4ff98ea21a2a7fbc59d09bd342e2ed85df1a153f8e2bc949f2556160a7efd4c108453e4e2bb8f929fbb007c13f4fd78e3e1e427c5c5771f153c8e3dc8f2293431cfc4d04fbda7f210827dbd4b3256e4d22498c9310ec11f3e3a687ce9f6b0fa46484a818bbe0fa410e8a809f3f04ec9664f9b88da4a527ccc6950d1a1adc94246238276087431192cc9f27) (ReplayFast.packedGroup 6 0x2a1c5378abd141615dc53f8361116622ec38e88bf123655ac32e875ca977009c51d506790d21932797c07100de3cba4c9c18d26e1162e3ab858a8243048408c85848c9b0d841db458b953e4b9c2c58a870c9a5a541b0874100de01b4ad781351b9a52ec4b1464d80e201bc1fb8f2e8b17264c2c589390bbe4b9c54f87370e824894489885d116a419c50583612692242c53792950c9a2ad2833d2e71272489448988b50bbe29cc2ea8a9f0e5253744b99067259a29ba833c13b14dd264e1d1899325ce24e49128913116a1d5c2ef8a9f14ff01bc0368a6f259a04d409d817f046625ca4c9d2e70eae1d6453f8a87074601cc038806f20ce41443318992953f1d5c49c89cf01d6039c30389e70bbe2a7c03983a323a12a7e49c89cf13ce177c07580e70c0e4b9cb90807100de41544e783a3153d5c86175875913b90bae33482eaacc3177c4f352e78eae4b9a99ec0fd04424cf403e553180e601c48b6920926161d043cb86690eb22ae2973c9390ea62b0455392e6a97708cc1d1817ea5cf4c2c3a0807100de59843cd4a97896247ea539c939152e177c2ed8a72a46b009c805ca3b0bbe292a553cac10bbe2a0a551d5310eb92a7e03980711537451c532c58f229d287e038806f13ff1cbc393839c932701cc038806f20ce0e5c33492e6927324e44c947d78fae1d724ebc07300e201bc3ac96f10e5e0e8249cc9d713fe2a6c1388a1f15461ac449c86f1246a2a9a51fc3d72975287e0138a3f13ae27fc039806f002e00942d786b7153609fc3558271209a299489649ff927203ac07486ff153e275c54d863b04e225f447888652692588c4ff4939943e009c51f972115465c8c54f86a3153616bc2ea9177154e009c51f9723153e1d2437289371e760f8c038806f074a0e5a49bc63b126a24dc49c88e911d61f54805572380e601c435b868eae43287c8d48a9f2e4239f455357218e8a5694488922700e201bc79d966187c63cba8d8cdd305824e1a6e9c6df1ba5287e50f91a980e201cc8d3c6412cc1287e50f834901b203a41ad8a9f0d46469c35d834900e601bc2d785d522ee2a9c37291a914ca418a8d3c07300e246c48d38669227d5c46344922aa9b71ee4a6d546b816e51aab42c5cd2d093a0e3df8e82885f0f5c2174ec781f63b1a760c6dd1d8126e63dd89b89d6b03e475a4f218f6a3c82b47c5cd2d1d598e3a987bb074e5c4213ec4cf04f920ee18f883aa627019c989487783e621da298c0672cc514be298878b0a5d5c7e0f896caae3b20e43f0971b80f600141444fdf9fbe21f29a8c8df11ca21fc9529351084543e639d90f8ae331ce446f434f86a20d3c07957078f6e1724b8346438c864a12b8bc3e3251d3c863a787ab06663c82b8ac7550dfa1eb2b89c13b10f95c462cd8776ae1f04449a252a7a54e21f2b86c69f0ebd5c2e21c9547864e551ab84c407080a03cab83c5f30c65536e1ea94daac3f587cb5f5705843a183ab81c05900ba0782b80d6d506ad5bfe04980990a695bf604a80990b895bee29e85a32c7d5be60aa839ca8831ca4395813280430f6404a809701c2038ca208020adef040c05e56f58e5e1c9c1cd56f390221f726b0c7431ac11a1e3438732a8f30f7411d9478ade31d6434856ef9b02081c10681e6a7274e4c3e956ed8bbe4c3ab75c08703015ba61b096daadcf0ab4a0a56e5812a025c1e856e38f0607aaaddc3e92a99443e8ba95bb221d41de83b82c6adc346048c982cd1f955b3e04c96ceadbf181428a96dd842a0f32b6dc3e9076d5b66a2c85c2ad1f067cb4756d78c0e170ab6ac321064e1b52b69c321058d57be06d95eea5cf0f8c97352ff81da4bfab68c20d25b55b3e22780349e571cdc79556cd80122272b65c119029d5b2622d85029a534edc69485df1a79217e42f8370ad073c648c9829f22993d9e39e8f669ac33584b4156c787325b160b483a0ad870cbc14b50ad838e07340c4508fa15a106c84756c18aaa12929a3c58f268d5afe1f4841ea37746ecb5ed1e30f2a479ab5dc19b0b815ae6013962113115ade3ac83690e65323e64785df19115a7e1368fb6ac435a7c770962122095ad61369348ad6732ac1f48c84ad63037406d8416a37346e48ee436986d25ac2b55c07101d23bc29dac05927695a7eb55969ead630dac01a56af8a9615aa798ceb70b1e3cc2915c331052d3bde3a1922a8c3f1d0c30f4d0d80d23bda685cd0b1a195ab68a6912305363c629b1c3e90f364d8c1dc51b9a3c21e548dc56ab854a0a6477556a98336089c0f24a97954e2a5c2eb8a86ad4f3c748cb829f22a15a960b981e0ad4702dc80156a18e620e62782c3e91e0a0ee2689c3e90769343668685e71a255a7e89c96211e011fde03587f6ad3b17448394125824a049c3995071846241c2b46d68d22720a8c780546b8ba651aab4dc5cd0b7d5a661d38398ad2f0fa4b4ac9ff0bbe27e2b49c771238121061278840ad230fa479d4ef180de039c20b8396847308e407980ab1de15a3e2bf85c08d271a4c47e568d85420aac77543fb858252da1fcc3f907f55a2e36f85d1250d5a261ef80ab06a20c12991c27326455a1e3a38a3aa41f483c1b8568583421712b41c7491a695a0631686370bee08e2b3fc6a91851575e2ea95d6acfb1d1c3e9567188de59c2ae8d5d1124523163a588c50f2d59ee3a887bb0b2e1adc3b9534f8e96))))) (q (q (q (ReplayFast.packedGroup 6 0x4443184f779eee06e40da8f889eef3ddc0dd9088a00340047a953f7a83a1bfa99ed411003e021a800d007036e40027c3cf87036a3dca843c1b9210d4c5e99e9317175a1a645d853a1975a2d1c1398b34a71709b41378c6295472a8c385533d8d621a9c34f8baaa62f1aac3518d52a1b300f486c52e78556020a963c297070e4b5a050c039014148d612d948ea413047c0c951af87ba079a8b9d569058d45b610683c728c5455e0f8933ca2ab16840d55133aad24a72884d38b069944062a3856ca1b30a9403d507f86362272835c4bb0945419e225853b0925415601c807ca077036c077856ca067083c0d45013811e02347b7483f9e963d1441f8f48a017014413f4ff187be1b7cb4e4f2f821a136c2b88e9d0ad2151c29a46378f7618da779c10b26b13bc62a7845509553afea4e84931d5b003400982829d4b3cec1a4962e9ceb0c9c9d392569ccb15143774ddd89fa52526e6c5c90be61702560c5f122aa16fa55ec05f05012ae63a987748e231ce43af871121ad2a9e36e89a0953f08b42008436952314042df48e79e76239c7554a87874608cc21b4a7f80be5b3a539c5172a1129be2d19096941719a433091d2940b0c3c73a49f98dba48fa0edc203012a044498b41d983b607624f3c1cd0355277603293a0897f19f425f49738076046c0da80fd03265bcc03e496386f60e1cafd494d8a76112c248494b823607bc0c94267858e099c36949498252054a498c4d9021a185cb5748c58212151c28b80bb003e140a45fc3a32c211e9e833887e8ccb1674932461fa06621f22f1c3e32ac9164607f807e891f1d1cad6448d84e23bca128c3e508390716090893900e601c40378251091a48944889227038a279c2ef934b0c3e0f8c37183a10e5e1a5480789dc838b04840e28251091a123c49c9225122621743a3817502f615cc4d48a6f22be25cc505962b14e655722b9c5732449162e07e814d007638ea2b9c5df0ae5123e2478939244a244c45a8a7f244a2444913807100de162a247c0e900e201bc2c88ef0891b094409089cf091a04d42478a870e8601c4ad692e513f116363208dd2891b048412889cf091a123e5438a17294224744438027129224e407580e70c0e01cc038806f00da018c52f915f1e0604e409e848f0b1a178c2f08665083e3bdc20e821f06264c4499493250fbe01f47528ebf1d59199650b807100de0f8c88496968b1b01c4037893107c60fa41d087312cc1123e54389392942246c46b8a730c1912360908251139e2a1c49c848d0ae65282246ca7314be3c0c6e68963091a173411993f6891b039c038806f00da008c1d192e502fe08cc0d4425184a2123c5414251838a24e4038806f0b1a04d40ba82510b5e2b041cb83e3091909460e2893904a22a9a2c6c1c5024224e42c680270cca16bc2ce900a8ccb2b0455383a30e9658cc515807107c60fa4b628367140d163649c806f00da05fc10b848f154e16322c8c36707391636560807100de183c46c92270b1724fc9a5448f838a24e42d782518b3a48d20e2c1c504a209e6037806d03090946128827912720714a50891b11ae01bc036894b0301094613c81c501d6039c3038ddd127201cc038806f00da018c2ef85af22e648248b6907f207639944a6803b0232060410b8a6b0b1a1d2c2ef860f11b6236445a922704a24a549a58445281e519213cc1c5024203a406c807300de01b45438181042e09e456085af258e28bc1ad89a9069241842c791a484f32a1c49c92e7244907160e28a87026a24e4037806d14de4b3445d88b51236236c13c8187042e2af43074279950e48941d38ac0838b04d407580e70c0e24e4038806f0046005c0128149036607142ef91730b5e45b483f91e302da009c88080fd091e0c6c4799679235e44cc13c82c905e624347f8448f8bbe24c4246ca0514d507160118017029224e409a80eb01ce181c09089cf14be123c2468f03154e0e9c2e6807100de01b40c381c51ce61702247ca73091b16bc7818a8282431d5c09043eb8e561ca40d094dd07b21e9a090d06b117e3cbc2d789390e82048453585772c2e1642090d06b1e5e16bc45f858b153e03ac073860702421d6455c848f00e201bc82a9531158227844a6893900da29ac24683e307d60fb41cb817b02ea4364809821f02724c4a246ca91140a455c10b8135070605fa090d06b1e5e16bc45f8ac113c2426449c8a6b0aee25343a080630eb22ae424686690cca1e5c4628935127622d448588d7259a04841b1860f027a56daa98c0eb01ce181c2d78ac12a6224e2835c8bf1e5e16bc5414f2f8ea622fc49c8757154d2af6039806f239e163c8354a9f927228ac2d7874f145e177c50b48bf8b1622fc54f8939142e177c3ab8a2e917f2a7c45f875714e522fe7978a9f127222fc2e687410ec2244c42e8abd22be297c2ef875714dd2af62ea8abd12c522fe49c8f2f153e175439485c1031656bc10e89390baa1d043b0891310d2217445f8abd8bbe1d5c55e8972917f1ca445f864d2cc122fe39488bf07d2598255ecabd135159864b194dd13f156be3a089390ec24b9e48d88d70c253cbe54f89390eae59844e74a9f953e24e255ec72929ba282e505934904e22ad254fc7412ab922fe3ab8a869167068438ec3d90799197627486d28b171d5c2c58a9f25ce1d043ac83a31e5e0f8c1fb89310e6e) (ReplayFast.packedGroup 6 0x3d7c73880fd1e9e07b407780ed1e960c4420d82ab27ae4c6c3c9887910b2520c9cb83ab05923a5c37f8f490d120ec47a9883f1e821fdc1078f5a8d071a0cbe356cda1b23d12341ce7101fa5f5c7a0820f1eb61514be98f4f03da039c07080651afe5f6c1548f451e9a095c3fb956d070e0dec7a986830e6604c4a8a8f5125fa55c4b6687daafb73d3c7ad80fd03da4c6c43c883aa7af03f420d82ab27ae0fcabecc0ed0d12559a3fbc0fd03da036c07684b30b1e15043fb8311062e3d2c7a482df06ad5f5ebe98e712fae3d4c2a197d4afaf047cbe98e712faa14fc7ab8f5508aa07b40778e712ae23d4425d9284afab047c04681ed26195f4e73880c706320c7c1898f491e9e3d2c108820d1e7e3d04a9e8f45007a0aa4995553d881654f29a0c073133a03cc19297c6a3e7097c7a482571e8a00ac01297d30d124d048f98f52afa700cc01580252ede3d4c2c78f5b1eb2156493a87a9042a5eec9ed97a302295f46344976eaf9f2674be497cdaf1e3d3abe4c311063e5f22be5c30d06325f267a58f5f022615349d757c78e023d2a1bec37d0cfd5f1625684b5094a11347a851718012002c8b857c3851e2024afb57c18836227441387fb10f20e14a4193e91e7e0eac7a093132ef2045cbd457bf83e25efabded7bd1e7d4d069a08e71021a3d5a9a0c6891ea619dc7ae80f5007a12cc154807f0fb64d04bdd950b1e955efe79f81f32f7b0e3c7a757bb82263d5abdccf551de23d4abdbc3811e995ed62618f58af6722549408150af6301b408580f2af5f3d5cbd6c6171eb15eae1d597a9836606a2bd3c1f306222272bd2c08f062e4ca29d9c30f062a3d2c9d98f48af4715343d486170c0d492e22a924aaf430a6cbcfcf4d070a3d1aa8ad33f2a295e760388d7f21b201ec7a2803704ae00fc01a933f1ea15e6ebc98f4caf33058c7ac51f3a4ea47cabcbce712f2b05e47ac5793870a3cfabc8c3851e995e3e1bf8f4caf1b49e47a9428380d21ff414188a5002613ca4b6c08f12d95e2e3808f5caf130a8414c829f1eba3d1473892691ead5e1e7ac978582fa3d3237ec0730cea3d744ce86fd2f074a0c7ab46fd8dfa08242aa86070c3a3d5a0afc0c503fa3cfc0af80831ce15e067a681691eb105960b28f4caeff53a432643bd877a0f7c94e577d85e64ed2336c6730cd95dee1ef80ab03d53ff62338ffc9f6b3ed4660577981fa0882bbbccab15f204ec60c43e187c21e42b5dc5cd2d7540de81b85071ead5d6e047975aaeeb075cbb9558381ee560abb9c05502915c9602c9724aee301740a45725889e5c92668c79519a15dbe2ab84aaadaf01649d456a780221242b46d103224a454414d8f1ca207440c151829d1dc1440e88282a91dd508be11786309e1b5a34b534ee9896243d2302c6052dae03ca76fc12f03513b767868ee922063b747868ee922063b7a59ccb3916522d82774cf0d054e0aa414e8ee89dbb0a8476e576d99c62b6c96656438ea6590abb5ce7b16d15da61d38396aecf042cbb2c053010d5d8e2cd85feaec30074019847e934f0fa4923499d933a269abafc13b25694f9e2e893e6aebb1754acb56d781ca038404c80952dad5d6e18b9312aeb34b3439d94f8aeaf160498a56e587aa5b92baac6df2861490e3709242aea71cac397868aac3f0d84b0f47c98d2e12cc3e449a7934e1d4c34b83a70eea1a5c94b80e501c6026404b877f2ea350cc36b510385460aac1549102a83715ec2d3528d843a506a800c097012a0d9c9464f799ef24002ba7c6070b921712ba6c1b704455d2e07280e10c0d5d2604b80952e895d1e04b809507ae0f3aba2c3d5079d269e4d38ab2ac231d543209610a7bb1d549ee5033806215f4a4a90330b7d5d0e1eb82e3064a0f4410680f2a05b1ab4816548587be5212a00c55328015d069ba88ecae7b5cf4620560fac1e30cab9fc16307355cf62378c34ae7716ec937541381fe386a9f0cb4318b609bc5df535b80be504c23f4bf7a7c24d6c5fb573984e22b5ab9bc71906e15cd639f86c0ae6706ec244573180a209fc12c827b0f121e1474e925f060952161a79484ae5f4eec4a651018a2e04248805353a6a64562b96c23b0c614bd697a8650ae570924b94c30f05115c9e9dd8080ae4b146c24054918a465242b91c63b2b155c8666e8c29161304ec5844d1b963a04ec68d570b82762b4ab7ec10703d55bde3c3872301ca5bf430056dd8eb20e82b62c6df2d43190436a561b87fa586c84e8e9b07aa1ee4b8594daad2f1904b4ac6f10da956f637195bcad275a4c8fc56618e660e2434a562f857a4a32b0bc6e32b295846378868aabf70154060502d84e240b2adbc6f11cf9551e2ac9546ab5f1bc48bb4e9389fa3a4aab2c20f2db944fe3aa86f10d193c3689f8f0d1dcd44fe89f829f0536446a89fd10d054a44faaaec06501fe0c3406a485588360c4442a55098f161e340f3543584ae523a884d0d9054a442297bd177286a3a6a8cdc11903e24bda843c04d2ded3e1e02b94fc8c7b466c1e841538dbe0b041e783cb0e5e04bc0a986d888cf54248438f8684ef0b440098007106a1fa44178ec704ee18f4233958a824f048c09385c0a5331a643728749253154c604b832d2e1d54260dd8f86a9bb1ca4b50526b8cc60c6c9354e958a863a52a32c0f700fd50762a484a8a81f1ee4b8487aea11311ac3284f898c5a)) (q (ReplayFast.packedGroup 6 0x23dc01888a31eb638ec33486611ea63d742988f569c771e543408e6491472b2c01894231ea65e447a3866900d204a47a0808d0d0207e43fd92f10036377c147892d1e920924bc48f4511463d2a565c5430a7e5ee2490c759025a04ac6bf86410e651a1e7ab8113021a3d2c73884b325cd1a063438f5f1c763d4c56581170052001c6bf836b1d7e196c37886f30d0204b42bf8f3f0c123d6c4878f550d9e3d244908f569d7f2b2c185802f052d1a1e18f86871e9d38ee56597cd159600c418f97d11ebd1a1ebc78aca8d031a043434acb80463d1c5658f569afb22942794acb863a3d7c003854d27652486be583151e8d1e963d2949a90771eac39386d28fef07fc0fa8f3f0ddb5e647a1467b83fe0804bde4531898a504224ac31d0b1e19a4be144278a8614fc7ab8f531eaa026448141158f263d0c0f880f501ae3d2c198800700ea04547a6837f1e9e5f2420d93d707e63d7443a86770fbe559cb66428b83e2045c001951d2f524de20b0c1611e85084614f8590840f0c9c9a241c3ad4e210a0a7c7011ebd001e0038f56802715041458f52800f001c006d7871ce1001e0038f4700d207b40098f5d001a3d3c1038211041a08547a18f3f1e8254747ad80fd011a070c0a78f5305163d34a2a84a31e963d44187829f007e4baa145c5450a7a3d7c24a8f54829f00347a7820d1e8202341038f4301fa08547ad82111e7e54740038f4703da03b42a0858f108634349a392811e960c543f08f49271a053c7a241c3895a133c2628f511ea600fc71d8842801b004c7ae80071e8e07b407780db01da0c6c0068f3f0416084c1028f411eb63d0c04680fd03863d2c2138531104e0a2a298c0071e8e01a40f69559113a3d542a285411ebe3d4c262849588aa0b9a213c4192899070e0068f3f040a3d0c07e80131eba001c7a381ed01de036c14f841b03860a2e112860b0ae2135c7ac41c3801a3cfc1028f4301fa082c7a0808d04263d6c0038f47063601a40f68827105a2274b8e85410cb6109c7a94151a73e3d0a006c0071e8e0c6c0f680ef01b603b46bf81c324e200340a88f411e86083c07e88f31eb659e47a5858f1e9a3d14a2f966d1eb23d4c17a84c30c29070e0038f47063607b407780ed10164a0443c92f103860a6c14f8f451e963d34a2f944d24b60b7c20c8f431e920fcc07e808f049e377c3c986ed0cb6495c7af41c3800e3d1c0f680ed2cba248497680ff1e8a3d247a5814f85be517a009c0071e8e19ec0a780fd1e86081479f82091eb6081c7a780131ea603bc06d93911eb1004e15186630966163c93580130515053e33d80071e8e0a8c0f6814f1ea6198c2598ebf06363d3c0e192fb0105053e2988f55000e3d1c15184951eb619ec0778f59029e4bf4a498f50829f02440038f470fb61f7c4018ecb029e3d3a341c6410d9e1a3233dc0071e8e0a8c06484951eb615047a9853d1eaa14c64b18f58892b001c7a381ed0426085479f965d1e9d109e29e8ef11ea90f4e344838d89865072130c10101fe5e5c7a141c383da084410682151e7e5474a028f5a82b303fc86c400d840a080c006414f84220834006d7d31e7d001ebc897871e7e39c4003814f1eb1001e7a182071e9e08247ad82031e8200340ac80071ebe4c1c2a2831f10165f5443c80ff107505667a182071e9e080c7a0800d01de03b407380e11afa098412f8f4907a60ec48388acb299a070a0a7ce71001a03f40ac8f5f000e095c12f8f451e9200f403d87db0fc6200c42c814f1e9e1a0c70c943c829f07b410691f32a3a053a0acce7101fa07b4a8b81590002000c01e93131e8a0c4c18c87f71e9654f47a44159801a03f40f6815900f60024ab7415980ca00340f680fd26564bac7a0831f041a3d3a006d78701da39c400695671e8a0a94bd08f4b1e7e109ca268f56801b12547ae8e710cb619dc33e867b1ebe3d4c2a1800d1e7e08147a180fd22763d4407380e11afe0a4cbd0838d02b254547a2400d892a3d7433b8f5f0cfa3d4c2a18e71001a3d6c10a82090a61109e7388f4d054a3d2c21884270a6314c47a1400d9ea6163c7af865b03da05444068899092e126403c800d00224c4c18f97cc892b39c406d80ed05563d347a5838506fe3cfc34192591e85001e07682970cee5c447a98f591eba055c79f80070b1e3d6c10a82091e865e14341400781da055c79f8f5d052e196c0f68151101a4a0444c87e12f0a39c42598081000e1252a1ecf5d287a3d2aa8bc5430a7e3d4c7ab8f5512c7130c93c483b90763d2a24bc58f092d14c63418f5d1ce203f47a780ef1afe1fdc7a282a51e963d34a1e8f5f0a623d4c33e8962a87b036c0768677287a0d6cab983db285914c60f6831f0a8614c42c78f5b041e3d04a8e808d262514c62988f33011e20fe0068f490932196cab947f78d063d7473880fd01da095cb0095671ea6196c33b8f5f0a8644eca8b8f508d0739c407e8f4f03da039c0708d7f0d063d7c41f97d705523d147a682572ada5f641c3837b0cb61a047a9873309661fdc7ad820f1e8254749839571101a4a047a888990fc2545403e857f000e124c7ab853b2a3d5f5e3418f5f1ce203f40f697d71e8a00f4995807b1e821f6c10788031eb605442c78f531eb21a24aa184c31ead5f5e3418f5f1ce203f47a797d91ea612cc3fb80831eb61f6c10788032fa74c1c7a0483f8d06) (q (ReplayFast.packedGroup 6 0x41121f9c3911e8e0a0c7ad812b1e820acc7a9800701e20fcc04780911e923d5419685bb1ebe18243688669208a22aa1f9c00d0cfe3cfa1c8c2831eb60e441948f49011e1a041918f4b04c2003479f8067065e3d3c0fe87fd114a12543fd887901e2001c2198f43083607f4304879307e512560958f4105663d4c2d085bb1d623d52219c39106523d24047868106463d2c130800d1e7e019c1978f4f03fa1ff445280f105063d6c0958f4105663d4c7ac8619086249bc7aa85a11d6106567af8195262510c62a8973a87230a0c7ad834b02563d040068f3f0d02045c0118029000e3d5c941854b1e8603cc0f8810d1ce23d6430b86010b763d54048930c8697008c014800701ea03cc2a58f5685070a0c7a38431065e003479f81ff05663d4c2c7812b1e8204c40978681022e35fc1a59311011e02447a48f550da20e44399434b805e0d2a218c2831e8e00bc21882611e960c8c1a5c34b0cb60a5a218cf4f08620acc7a98117001a3cfc0ff858f02563d040978681262206547af839b0eae1e54544443185663d4c08b800d1e7e210c4068899100e0a0c7a381ff0b1e019c340843126225e9441f443182563d040988d7f04c23d2c19192c70cb60d2a141c4311e960acc7a984331ebe19a4141800d1e7e07fc2c78681022e0d2c8b8931085070acc7a9800d1e7e045c1908f490506210a219c4311e96003479f81ff05663d4c2c78681022e0c9c46984328863003479f81ff05663d4c2c78681022e09842188f5f08670654988443184c2003479f81ff05663d4c2c78681026719a4bc48132832b023c0488f490d9e3d52099d49d1d5a1262095c12b08623d7c0118029000e0c9c09997bb01e504ce21888a31ebd04ae7a5812b04c204cc7a38687001a3cfc0118029000e14e40798f57021a54bc73888f31e8504ae13084311ebe04cc7a3800d1e7e07dc1598f530d02045c00380f106660cb47a78f49076204ac34381950a8216847ad86f90c1110c62188f4b04c21bb2218c43101e20acc7a981331e8e003479f81f7022e001c19083251e923d3c12783b1092a245c7ad8f59106a20447ab843303291bb615986ed1ea510c61598f530a8604cc7a38669001a3cfc0fb808d0d02045c989834b85663d4c0068f3f022e008c014800701ea03cc7ab854b0a8e3d6c4878f54826700bc218813304c20d2c7a54133831604cc343466d8a96185c300413385663d4c0068f3f004600a400385390a8615047af8f5b1eae0cc4b8793c301e60dac08681331ce215fc08a93ca88635e3c006818b288219b41308f571e960c8cbc3944d06d60e6c738843101fa3d0a336c66d1eba19dc1598f531ebe1bb62a18687801a3cfc04681f70cff045c34093128cdb062c1598f53001a3cfc0118029000e1a5c336833111a619fc29c80f3263e1a1a33fc00d0566062c34b866d0662234c79f81f7011a3d4c0338681022e008c0148007113a03543ed928110863d6c2ac868701e519b6a2097530d161cb4099414f8d12053a159c2b30bdb15247ab42b380623d5cbda9284850720246ef4165800e05864818f568257205c43c8845102620dc12782b3050e0d049f4400d850600347af83311e8e04ac1968f49064e3d2c976829f02ca39c2095c283001a3d7c1988f4702523d041998f4f065a3d241d8824f0d0238ea006c5ed050604a47a0808d025a04ac3408d7f001a3d2c19083231e923d1c336883502c2196c89581651ce20a8c7ae867f0cf23d4a33fcf4700d2150c3fa80fd0dd905863368283001a3d2c1918f4700d204a47a085ed011a1a0456587f502ca3d3473880fd02c119b60948f41050600347a583251e9e0c847a483b106463d1c127868112410036bcf9789006200342a18f571ea614c4bc5400d84c200342f681291e820234340828301e200c43368f530cd224b2336c4ab250a196c25687f28bdb0a0c07880dd02523d04096812b0d0200c40118029018a07ec0f781f91eb63d0c7a792752f2a3ae41978f5f1ce23d2c7a3829f0bda3d4c74a84ad2f5e15c47ab45ed800e35fc9a08f5d0cf212aa141c2832f6e3d3a141d7911e8e01a40948f41011a1a040fc85ed11a60a0c29c85570ab2154c3fe8f531eb63d5445285a3123d0a0e2f688d302523d040fc97911e8e0234096812b0d0200a40038d7f1082196c33f866d1ea63d7447b8e651e9223d43678f5b1eaa15042d182829ccb1a0412783b1225638ee41a8921a65e0ada47bc00705420a8c7a597b11ce123d636686cf0de21cccba78e3a908317b446981291e825e447a3812d025600c447a884112423d52420c0310bda23dcbb78f5311a604a47a0808d0d0207e4bc88f4700d204ac09688f50ffa22942258069000e35fc27985a11c761ccc36688409c771e8c30448f78bda234c0948f41011a1a040fc97911e8e01a4018812b025a23d43fe88a51eb638ec7aa85a309e6112c47b4e3b9e82248603486cf108321047a448f591ea3d6c2a088f7aede3d4a47acd7f2ede3d4c47a853b1ea923d637f86cb0f461cca469c0230052001c07a80f3114715347ab45ed82523d040fc97911e8e1a0408b80230052001c7af88a301ea03cc7ab85490a963d4c7ad86690f2a3d642f688f51cc917b67ab854b1eb6151c7aa85a30192205446981930bda086c0b18f4291473d7c49081291e82023434081f92f223d1c0348acb0ff6) (ReplayFast.packedGroup 6 0x3d3c1968f492f0e39c400180131e8e0a7c0b081f3095a3d0c97692f902bd04ce0a880d11ea60a8c0998f5501a23d4c2a4800700e6054410381612a4a3d240098f47049e045c001830f2f0e39c414f800d225620d4997889f056e0eac2b6850509e216840c78282840f04cc7aa8091040e03447a981510547196ca0e4207822e000c0098f47061e5e1c738829f04c224b20b0cf4f040207cc7ad92631e8505467af80d11ea6000c262978a826703447a98ef10026001c0688f5300e64c6400183371ebe04cc19a8151098a1d64341415181a25e32099c0d11ea611542a48007268214c47ae41179eb25e0479f853901a23d4c03980032f0e39c400395171ebe04cc7ad853d1eae3d542619319022e0542099d5171ebe5e0479f80d11ea65e1c7ab84c300521bf4aa140d182c20344bc0813282c33d5cbc38e71000609840098f47061e0a7c0b084bf06950586331834a82673d5c00180131e8e0c3cbc38e71053e098479f8f4d02c2196c0998f5f069612fc2a08f5b054600a2099d7871ce2000c0098f471e7e3d5c187829f04c23a542a18133095a163c7ac8f5b0c2e49820b0c00300263d1c18797871ce20a7c13081611ebe19a42a188ab1259058679f8f570006004c7a3830f2f0e39c414f834b0a9a198c25988ab140a24a44938f551eb600a430e86cf1e9244ac98287db29023d647a884cd0a2215aa009d7871ce205841948f49065e3d3c0098206854705ec7ac416180e2001c7ab93191eaa0a8c0b08f5285473d5c03880070a9203cc016899d1eba19f4262945082c33d5c038800702c23d6c2a580f3133a0d2a0b2c50509dd05867ab80710696000cbc38e71000e2674079854d1ebe197c18987f71251000e7ab80031e9504ae2b682f50ae21b84943400386965e1c738899d0006196c21381611e8e04acab684951e8a00f42f68f530cbe12cc7af807f0aa615643ed8f551eb6223c4a68f4d0b1e5e4a0b0c003133a001c33086631ebe3d4c193830280075e1c738800300e23d1c151899f1e9a000c0b080e92701058634b89d680072674bc38e71001a001c6bf843300060a8c15484271e8e3d147a693af04ae0e1c1bf853906f60bc4a8a8f51096a058489d8f5282c33d447a78f5f0aaa153c2a4849f1eb61ecc297903719a1000e2198f5f133a1a5cbc38e71000e05840b28f470d1e182444980f31e92000c192808f22563d3c41b93050fb6020cbc38e71096a3d447ac8e892a2e3b2c7ad4165933a001c9d7853902ca3d4c7ab85470a965f3c7aa8f5b2f0e39c404884b30cf60bc43e54165864626740b24161933a001c33f8f4702560c8cab68f45092a1a040b04687a5ae0a5a340d7871ce212cc01e8539291601fc7aa87db0aa2223c7ad84972f3519fe2198f5f133a5e1c7388007063a182444980f31e92000c89593050fb619fc7a98543097d19febc38e712f8a5e1c738807f007e3d447ac844d097a1292304c31d133a5e1c738800701e214e424a84bf02c305847a944bf89661f1224ad78705e239c2219c99d000e03247ab4427af0e39c415182a91e8e55b47a2440586264ca21f9c25720150e561ca81a88723132c33e94ef095104ae00397bb275d004e7a680131e960c8c18b808f2f7e03f40388007070a3cfc7ab812b1e665d6ca8e8095279e240c8fe412b82260c8c0038539084e4ebc0958f5e80270c5c156808f2f7e03f40388065001a001c19b828b05560a947a68f5d1e8a5f0412b85390722101403e80131ea2017c1f944058a7201c40068037007e3d441f9d6cf097e3d5429d8f528723106c3ed839110e60e561d59482802712b425880131ea63d6c33e94208723003400387db0fc221cc41693e92ef25ea47a0428baf7e3d2c130800d000e5e3c7a7841b072a0e447a68385070e0dec79f979d051655ba1cacf4f1e9202547a092cf0762260a1c8d7bf04c200341d58367290621d443c87df26365e741ca8f3e86973d747a68f5909ae502a17ac56d0b9e15c2178c0fd040f3d0c7ac817b1e99000e73880fd1e8609847a58f5701ea03c4193832306423d7c7a38f490cc20a8c895883d1132000c7a98207089611147aa8f510a223d6431384cd0ad5000e73880fd1e865e6479f82611e960c8c7a382a3064e3d7c33083211e9244ac98287db10724a047ab80c52676000c04084ad096a128c7a842b38dbe0c22141d2db1e81081e2599504822b07d4aac40c98226081a014cf431ce204540148f4b00e63d4c29d8f550192034c0388f471e9a03a406c85391afe59e47a2835705e20bd453b92510a2615ba08ac12b000e045419393c2825700340158019005a02644ce8f551eba14ec7a98675098a5812014c071005104567a18e711e96045c29c800701e623cc7a381152f5a14e40038606822f0cc4014c8f31e8d00366bf82b31ea604ac7a0812f026200342a185410a763d7c7ad8f551eae1b2c39987a32f5a1452006c3911e8e0a0c7ad82b31ea6001c7ac800d04c20d2c7ab8f4b01e2185c19383210c023d7c7a486691bbe597c24a400d801a3cfc7ac82831eb604ac7a080230052045c0f881fd1e863d3cbc1861901ba03c49ed926f080a067c784419585920d5208bc00d1e7e1a0408b819507e6003479f8681022e4c4c1598f5307223d1c33486e305063d6c0958f41004600a4003808f012222ac7a48f550aa216ec07993cb0da2)))) (q (q (ReplayFast.packedGroup 6 0xd24661509581f20292842c6a72cfd40f639d873d181d34363978d0c9d7704ec82948f3a13e421484a903d11e63aea0ded2a7037947f63688732a3e706d4b5f4d459a5235127aec1ef1eb93afe3208ebe90c30444430497383de25ca8f5c2152f45125e2a08496a3471d2c8f5503389f240ca0a9c3d702a5467e047955ca2e303fc9734ac18b922b028b4c29f2aad44fe29d963e9e7f044c09b45678f7e3cfa24fc567093d19ee1d3867aa263044ca1f512f8c8244fa82ac0f720a9436607096f6a1ab00e4a324a738a8e29ca4a5c1b512952a7e1d18a9e9ac31e4c6b04021805a00827c4c5cf1f11404e04590128363082c0d8506d8212524213ec25904f9411e39d95caa06f1544b6f500b8e6e1dea12ec73b04b93e663a88f989ddf03fc7774ed9861a3b62010c01900413fee2e794b29f7b1734b5445fd8bfa468a7c4c7bf2bd1128e93c84a30a65109e2dd84269ebf016c9614f5d81f25d32050c2cd01413d6e1b0966488530834a924425884a10a43c84e738e5239ca41ac63b0d3620d27acc7452e19250610e89409eaf177cb194ea191be236caca96670c1916e63988729291a16e47504f559056201c0a64f538dca5652494c7b912513d4637083c921aa53ca7a7c69b0ebd20d641a92949e9b1adcae148f587ba23d27a5c3a52c3524de3728937201d3d263a583e926ca58b43cd4abb8f7e17441ee8abb070d3d1e0c695d09e8b54cc3ae4f438af2567c2d38f41826a591279fc5d12e593cce37094d890c315341034835a08e1942417c6b7283d0dd67c4856d0c5906f609d81bc84ef194c430837484eb022c03280f72ca104de2a6857080870a64124806905a2010c045883504ee1fa441787c727aa09d41b2813725693c262fe8f090b8616fc10687290f653bd677a8f098f161e0441d4ef58b8641b4a314ee58bf61bdc8374ecb813e48c416e46ed86861bb275fc6f128fe1b6c36f8e969d731ce439d8cd89d631b643698ead865a1bfa738c08f2685399631393089c77017423f437586c20dd26efd19f155535fe8cf8eaa9a1b0e6c1ce832f0d0d334689b83b1228522c696988b12c152eae31d85ec971f1ceca624b7d836a4ae2494c9290f5d2de639d8fbd2b624ae2565c3fd1252523253bc271140928ce1a48b2a940b1cf4484877b11aa2194b9b865293cf09c459649838426181a4bbc3e92695135626a847892df135c2b4496d83e2088a4a3c1f126f124b61b0920e92531ee421d84392a8e1eb2493c1a9035e083c2df4105820a23dc5be492181360b34887491f88b24a1248bcc25121f306c2378c1c91ef2de4082846916e104165198b78817f041405f405980b2509a47ac3a32b01234e2a0858f0931228e152946690f3151c2814877896220fa43ac53d2a5921560779560908b079c02a81e49083016c02b81e8907f4f044a6483d80ca0a7c18792ea90171b7c85141ab824606aa404c055225d1fee02a80ba8fef34a46a846af8d5e1a643508b708d5f2dcc3548baa82671abc09945f58bea5aea3f9c6dd2c911f2e01982c7065a12da3e2c64905451e8e02280f9036e54ac0c946fd878e2512376c6ab0dca251c73d46818dbe0b041eb83068cff1cf4923429d8cfe3b94154829d1de919fe898961d22d119ee2ce87530ef118260ab83671ff517b623786508b131e0429b44958e8e349c3a38495205a3112278c713298912fe1ef81e4893f08fc31744958e8e2e3a245c0990aa25512219c77f0f1a10e2218c3d50875109e1079612880b1ca4398839a872b48ac36a43878f7e0f74a72437b8dc215b21a5c11324c10cd609d96250b110c0e16993df06e10bd62bb846f0b050bc610a8606856f1b7c16086d8854713f4a22428b81b24ac40888a7f0a650a2639d955a85071b84b5142618e5e1c9c1cc4207866655220c7c12313cd0586080840482bf06ec42a415187ba10f20a7c7812dc504ce4bb896e822f1bfc2a986d881a3000c014c10705c65502007c517017d001e27b80058dba51fa001c0071e96000c1888f4f061e5e3c7a34003800a003c7a397811e7e000cbc38e711eae54bc0898f4311e63d2a007c00f1ea6000cbc38e7100523d147ab952f02263d0c7a582a50516097c9dc8f5d01a25c447af40d180063d5c08997c68053000c06e800f1ea658047ae8257052e001c0a78f4a801f5e0479f80032f0e150c2a08f572a5e3d7c0148f5a800f5eec0014005800a3d1cbc78006800b0344bc08f3f0006003c00281f12a5e3d0a002c1171e960344bc08f3f000603d406f97871ce2019444e932925d634343ed8837000a020c14484ad0916196c2548f52801f5e0479f800301ea5e1c73880cd001d045e06897811e7e000c07a97871ce2043c7a181f1001d03460019787022e39c2003c0071e9d003630c8430800f000c0688133011a3d0400497811e7e07f400197871ce20034003952f1e86106c99d9361101606cc43c839482675e0479f81fd000603d4bc38e7100ca22749948827100e5e0479f81fd000603d4bc38e7100ca00340038f572a5e044c7a18f4b260e106c43b8f412f565de208bc29f01a35eec7a54013874e4992001cf57022e03447a980730006004c7a3830f2f0e39c414f826100ca001c2a4813306962674079832d1e92023c0a8932912da1f7c32d94810c063d420a8c13301a23d4c0398549000e0d2c4ce80f30666) (q (ReplayFast.packedGroup 6 0x588c00b9099134625ec4cc899f131626344bf91590e8a18ec2bb8f5a802f009400b802304fe03ac1d380e901b201c4036835b0d763b72075c02305d60e9c0758365155e266435883490fa61d1c53d436581d60d941a4836500460bac1d380eb0b5e2784138841d10fe192e474885d2e6e25f22d7c07100da03a406c835b004a005c13f83651dba1a5c075836505d640b4b3e89ce86cb008c1d389a305d61d6403980710ec226a4320922c85d703ac038806f07c65b741b382eb12fe0fa43b089a885d703ac1a480710eb201cc03783e32dba1cbc34a86e313ae1a5c01183a706ca278417589ce86cb01c403783e32dba009400b806304fe03a406c835b06ce03ac3b081c50b320d94138911686cb28041f48ab485d71d1c7a24063804e26244e2806304e22902031c023138a0e9c5238027131216bc3258a4525f6244c474885d06e24d241b1836513de588c525802713121a944e2894300e601c4037806d00c6005c0128a4104fe19548968ee7221a413401f844505d61f1c40288428c9701cc03886412de116be34b80eb004627141d38a47004e262435f83490eb216bc1b88865123a5a1c3ae45af80e201bc1af8715272509e61ef80b70dc20c22062c0c500f904863db95e681cf192c8c44023804603ac073877314be1d1c037806d024205fc09a89cb038a56b4b1189f48243085c4e5812104f1039e47880238b5e008c07389e08ee71e5c0c3c5990309039e011806f00da039c10b817f139e04d47c540e780de01c41cb83e3004603aca6b89ce80471e5c075806f00da008c09a8187024205fc10b80e704f301c4037806d072e0e741f1835f083e217c9aa888104d2440c48a92251319039e07585af0f2e008c0c3893900de01b409a817f042e09e42ea81c501ce036412280711506175c54985cd072e39ccb1183e30b824c6c503427980e201bc307891111c5061e09a859904f10616037806d0ee5008e07585af0f2e24fc39d84ad00de01b40118187030a49c410b977503663c647e5935112191dce3b98186927f3c0c5418599038a187cb118a069223221c49f841e91e316bc53547978f2e165409a85af148e27147818a388f2f01bc038839707c6085c07585af148e009ca6b8a3a8ee708d493845af80e201bc7398a1f262a5aac932859d00de01c47398a1f262a5aac06c96630b5e17548bb93bf00e201b400b802504fe5ae2075c98514461dcc513863b01d628bc4e0910712fa23c443293492c4627aa3b9ca0f0f2e28ac0758a2f0f6a1d3c35b859d0ee51e5e0758a2f1eb2289c3b0c07300e21d0e32086f1208903aea978a17141e16648b78a2b0e861d8448988b50f2603ac074807300de1e5c50989110cb61b9437f920b0b1e4202488c743144e244437191a89427283c039806d0d2e139422f9295142524463b0959312311e5e8b78a2b0e861d84488922700e601c480791a70f2d45be3c98a0f01d603a4039807100de59ec2cb8a270dfe1d243728a17241642048b7858f0cc654f28d3c6e3234e289aa9eca23126e2612a99c63b0d321942a97c793038954b616283d0aa570174ad0551f86ce539a902c73920490f2639983c922e52b2e1ea83fd2a062b2a79bd70912512a5e79b8a972409547636986d9065a45caa8bd1110ee2445a12ec25d06e61c6c81153e18786174c3c6853697ef2fdc9f05487a90e43a2a82c18d2995484e48b8c3d08d230ca627cc4f24263142a72cac91c6553363bf86d2a1d73f340dd90ea959353343538ac8a99b2b1c56486ab16e952ce04f8002a93b49e4a3f4f9185963e42a4dc34916d1125e0ff858f2f66125a7bdc08b01223dea98ec08d263952462db85512d91520e5bf86ab1a0d519e23795cca8cb1114993c06b0a864c9aa2ac7b72e295106399943d8afe50f2a1fc2350ba212faa1ec57d00693d567aa8220a84f2cd41a38b62a83f51340789360a8171c1c3718dc922ed501639e9629248d18b63db8dab0c62218431653f5856e154c6e9431580ae09fa15ac24f062a0ad29f6c94b2de601ea798cf311e794fa636f8649057e1b529efc07f21aa00ec00153db87ae0b049ce53d78e7a04ec2154e8d812e3a3276fc20d078a3b7a9e5c0db01de15c232ac63b04e21952909cc610bce311a6a5d2131a954f061ea83caa09307d40ff9048a3df4e2c5a951e984e656a25e2d1ef169209bc1388bc4941747a45059150a35b485c38091aca773356434c8d5697ff2ffc34c8bfa8be317242f885c2a7234e440f053b383c207ac2e696d080f700ec07e807aa68f12c49a353af86aa46429c8d60903614e3602f93cca703023c1869328a6c3044c2b85347a85e00fcb934fa9811e022c7d450f1a1e23cea129c53304a614b29a2cc2918fe33f45ba82712c721a749f6534391b218329a0c3df15da2c7c9898ad6925b09c4355892ca65f1d5c2f98daaa65713f4002531f923e1a5232ac69d0ca94c6e0c587a6a6271aac53b52ada55a16a280cc6a920314c3627493098de251fa797d24f1e5d4bee3a286a50eb94be68919193053245323d3c7a7083d4bc62a98502a5cf085c9c452d389d21b5a967c333082d49c600b802300da49c20dec18d027606f2963c18d2ac621f2935d26b10554b0e202832f1ce54a9e02f93f4a4e305240c2526b900e57da92dd2932ee1496607b9598a41f0fa4491933526721c54b6d509f976a) (ReplayFast.packedGroup 6 0x190437893090f5a4954b3042818266273c0998277138a1ae40998479133e11bc85d83b108de1f5c0c6920505010ec69028cec85032c1c2e8856923f509de75c83b109d249543a2873f0f6a1d3ca8c850308ba1ccc1af8389050233246398cc5199633342bc86990c7613c45eb8667192a27043c883dd18362bec139813b04ed199eac695eb247913c66658ccd0c76332466285790e7e3ae436f86670f22245c1ef8afb247204ec27843898e7e1d3c39986f1217e0e2474d4281aa32140c22e801f00661ed439f8eb9112e20d466a8c7519b2336c34c863b09d62f6414086c51d360f8ca9a8e7d192d0a065ec8cd91d721b543c886e32b1a325c1ee8afd0182307414089a3813e06347b644eb8e7e1b7c3c883df09d520d675c883519d633b4b379024906b3ae44d1846f0af21ed441a86678e7e1b7c3c883df0ccd268e2bc95190a06007c01887b50e7e3ae44d18be12bc632744d489c18d8a39f24d4cbe10f220f745828adb02920304a5949a38e7e1b7c3c883df15b62e3a44bd5190a0600cc3da873f055a1b3c3648e9b22ee1e4494e85d507be225a3d0d53311de22ec3154745876249543d08ccf19961a9c3af8745134633323d0c3b124aa1e844d1c6c12c21262e1ed84408f43272c09989c5133e1b6e237922887633ae43d083b307621ed436d87cf199233145eb8ccd1316332c75c890911aa39ec08247cf87661ed436d89cb07663ae43e7899917b2336c48488d52ed52666237898ba9f218aa41ac5af13511f3e3a78eb917c2578c64e892511ae541c671959d19e11bbe37b91768db71cfc36f86d90f2218e41ef84eb199231cc6628ccb199a306c663857906c21d34adc44eb9d7213ac6758cd519be59bc2bb866689d73ae427586db18ea336c60e8cd312460d842bd87ce8db715e42378667a40a309c583813b204513ae75c8c7b19b233dc6128ce30af20d8484143b18f420ecc09989cf076611e41d889ca8767190437886da87633ae409986b9133e27143c9857908de461c4c590bb23ee13ac3eb83b1076647b43d486db240218e4323831925ea5b048fa86670dde419a3ebc46f18fe31f441a8c768f430ab43d089c10fae1cfc3da874f1d364274ab486f90d8e1b342ea82c70f221ccc1ef835f112f225c6648c731836541457d489793963ae444b8999134615e423792051e8e31f24cccaff15fa2c1c49185771541225e4cc8b048faf1e844e087d7199e332c66687451e9d1f5e3d087d7112e27063aa86f129524c2244bc133133e271423789a88ddf225c37749a9a40a49f45f18273184d1f5e15689c11352270436f930913961b7c98482ad0fad270636f9309026627044e7cccf131a33324e0c6df261227044e5cceb19aa33b4b37920493831b7c98489cb0d7204cc23c8eb91382267a4e5d34107be3d6458349c18dbe4c244e089c599ba263466d49c18dbe11bc720898b0f221e7c369863924f617b24cfc13319f233dc4c6c7450ebd1e8615683e30f42263439f874f22661b7c984899f1353332463995051835267e75c89a919d6267c66a49a99d7226644cf89a398ea541460e499f88de248c902933918fa5054613499998f65414612498d8f420cac1f182ad1d7226644d182c704ca26a44c6899e93534f743c29308931b0cac163864904ca04cc35c89a90da61e144c649a98f521e946ea8e590b4639b24d1ceb907c6266436f93090fae267e6758cd519da262623792048faf3ae44c487d72a0a31d23ebc579027648440998cf919ee1d143eb4999999231cc0c689de8f430cac3d087850dbe26363ab9172931747fc8fb85a321751f5e3eb8cf8931330a460e8c27122e309441a8c1e8f430cac23c87a1058e099c13287a90de21e9439f89888f430f8c1568eb9057e1e8439f87b50f220ef45778ae5282a4ce449147a188f21e8439086d30f521bc44c4c1330d7239646ea8e6d1c82168c675966f19a91e8615f83e3055a26243d0947f1d72262c4919339282a31ec63a8c79295e31fa4c5cc291eb2309a4c4c791077a4d0477d8afe930b0b049c382b692ff5b549bd497b92f60f1c6ee497b8dba13f415186d70c82505a4abd4cf1d261cb448a4943910e402a49fc5590c0d24e61ec9626922b172c27e82a322da170a488ccdd2ce233e2478c017287a2a4401a48bf8b9217cc39687270b7e1b2c3b947b18d8e1ec2440c01727c518b600b85f32b4e18b43b9485f8e0210723e9cb0919b91f1e1a38b2a8f2f1bc42c647738be654423b0c40d1d35195600b83fd2e923d2a2d7c6af0d461aac67b45958be6565a1c3c6f12bb50d9620183be85d717cc3db863081d74b1430940e98d7a3a7a038c10f1e4d009e32086df0db63a5c85f4017804e005c1d280eb00e2009a06cc7bf048210ea037d1cf229a19a48f3406d8f7e0f74996402781d2291c03680e9002e09040138a3b244a244c42e80d90b2a59d409a89c5070e21f41fb89ee80db03a400b806f00da0d942cf8027244a28e44898577116a161409a82eb03010d9607494ba85d708cc4ab41c98c1a1c0c0e2c5d50dc641ba0c3c2991ac9061636f86d481d303a4075c017117e0712074c18701b30e8c00b40738b2e4b22038c59b0309018e1ec8a4c804b1684281402383ca3a9c0f04017804601cc03683a700c603ac0128017134626644cf86bb2cd60722012c023074e03ac0318599038a))) (q (ReplayFast.packedGroup 6 0xdd62ba8eb906ea16be49288bb15ea303409d92cd19310dd60738eb92bc63ae407383750aea16bc3078add043a28cc5bc460fabc62f7a2d7c3750aea3ae431685af1df22bfa2d7ceb901ce1ed407483750aea183c316892511764b342d78ae5043a2de41a48b3a8c5b308c6708b03027643da307ccf1160a30943118ce28b5f04ec41a457581ce1ed407485af1d7215d4307873f24862f248f48c0c8c1f0dd40738eb90b5e03a43da873f248615d445c85d50c1e1aac59d91e92ba9183e46f88db11fa18b41f18e9b0dc656343828bdf0836183a45cd09d07c618b6a9a8a33248d15d63da873f24863274af18be086eb039c06080e90e9e172c2cd862c81d31e844cc837501ce030475c89a90baa17ec4e083a9252e1a5c2ba8cc70aee03a457d94c50276306a074c017146e1d3c3da85cd07ba08cc79b8441020e03a40f54575a436236c460846f0baa1d3c39f86670aea338445c88d50bda54cc31c956b19e61bc42428e9b217e5984a488ebe93833ae49878cf09353565c1ba499986ea16540604917a8c6170a1bac0e701823ae41ba85f311be236c47e8999122e03041ba85f30baa3ae447288b711be236c3eb857585ea1834670437581ce030475c837511be236c47e85751333325c66b949b281515d606085af01ce245c75c8999198e24244568923267242741f1846f231215d438d83b70316171c27485089333239445b82f50fad245e07380c11d72327446f88fd11b60dd467882818502502a1bac7b50b360dd2073c5af01823ae4477891712b6039cacb85d50be64c3c67a43ad8dc24a22073cc9f133233d446f88db1b92337467a875713522f9467380e70e9a33f437885830f65039e3ab953511ca22dc94a85770ef621441f187b30dc65634073864f075a48724d4cce719ba239445b92cd026a5c84a5a89a3842e121a4cfc017016e52d4757946b03b607a24ccc0170be6327c52488df10fe1d5c3b98dab07c60ccc20a855d20ea5c1a4adc4eb11dd0dd62e485f306e9245e4778eb9122e40ac66e43758c5a0dd43948ac0922f23bc75c902b1d72333c47288b705ea339a477c27719f117c637090a2880f005c2e5874f0be63c8484e8f89080e503c2ae95190be23a0ca31466788de53d446d88fd0c1a57ac38146378b3608d431b44f187be02dca3581e909d251ca13bcefb19c503060608eb904ee1d3c278866719aa31d4a838cd319ae15ec2eb8f4715fa22c61ee85d3154d199e27882770cce1d3ca8384032c9a1d1607680db06ae2a7a36dc6dd2d29199e27882770f6a1cfc0608eb92486199c45887b50e7e490c1ed874f1d7215e41d486db2eba3d1a36dc01712b61172333c73f0f6a490c63c8aef0af24fec60144f18f4209dc2788697074e4a5a278c27701823ae42d787450cce33ac64d8c2117ba09ccac689090dc61b7427846678af2199c36d8bc9181a09cc50246db8ef62194b188bb92c722caa333cc9d17c23094333958d124613a437193391d360f8c36d94148e8b1cfc3da92430e8a22c66108ebb16011d1639f87b524861d1475c88350af23d1c2ea961722ed20d639f92430f9f2b949898acc8e8b327456d8b052cc633c4671821d11611b6e15686dd0dad16be63d8c0326262d2a2c1c3e32a6909de13b83b187623362278c84d11aa487432982ad0c721b521d8ccdd183a40b45b443898dc202dc183428186922dc213bc0c11d7209dc140902b19dd0a062bc8eb9018209dc14086dd0eae1dec43883b109d633f432093090de21b5427482ad247a17543d983e307120ed2275ceb920550ec632d935326890e261b08c28850340ac63f427799d631ec1408cf7002e1b7498484f709d21bc432086d50eae15e413b923d298a48a40c5818d0baa04d422f8b05070e1ecc2e98783082a549495881e485033d6467c40e9826a5312060c0c101d20a041c48ccb199a1a645b38a7718350e263d080c101d20a041c4846f076233b4a9988ef11760bd466f43b18db60e2606080e90502062c75c8ceb051217548bb85af2c2d0a063a7873f2b5e19044a2820f2a361cca074c4f101d109de378864112460a2495485d5293e0e1c27494cc81d304cc4e78133138a267c2379205245233b2060c2770e461ca4396873105021ed41c480c12b5e1bc49848ebf004e11642aa8f98818320d40608cd919b61a645b48a771839030613b8281018215d4074846f0e8a160c45c88d52a662dcc4968c2681d316bc07440c185021d1413b87b507121c8c75c87cf0762335466c8cdb0c7613ac5ec95e3192e26a45ec86f90d8e54ec1638791003a0f7460e80c113462bf21d8c2770aea3ae41d8846f133233b495b953287630a0448b8c9d0b5e0ec248bc27705021ed41c487cf0e46202c48b89a99d362f3c94e49178df21b1c163801d005e26a23a2cc7b0e8a31d2140c28109e31b042784897a43640a2278d611225e495475f42818266273c099828113890e2639496c92922510a140c2770aea494c4cf427784ee1e2c14084f10c824c2492a838889e313c441acccb0faf2d9c9898c1a89e313c43d0ccd916d24c4c60e44f189e211bc3d08ced2a6623bc45d929519bd1e8636d84f08e8b11bc63c87a118f913c62d78277050203a61d88c9d01d213c41d4929689e3005c521874f0f1e1dc422ec40312510ec65b88349280a3092140c2770f0e1e043c582810eaa) (q (ReplayFast.packedGroup 6 0x33ea2fcc7b70bf12de60468f7a93eb0194975428b815a0a2a1e0c3c113e920f607f883c93bf024c4ef4b7388d2411a49bc6ab126d21de01f8876914700f445148f78a0a23da490c33712412dc608097a696a303fc8844b2b863a3a524d4d503135103a639480e8961347fc90684b11e792bbe3988aef1b9901860598060960f0d1c9b247d78822103c3eb4b0584761744a3c8123235d13c622f84f086bb1dfc3c1830085e70bcc1ae4b038af6179c7a34b018b321efc9ab4aff8f7e09047fd4afd8482062257dd3bb20cd1ab685c86ac95eb069457a85c30e62559257ac1a50b892abe557830095df17cc76f8daa8f931f247628f2c8347285c0d1949495cb05bc0ba843a95bb5dbca1187aa864755cc1914243869e090c1ed843c825b04b41cd4adb80ae016c0f548ef91de07aa565c5d10f7e4a7a103c20707410c8e14b832306012b0606e80f10add2aee60383e918290e56ab98394956b08349674aafa2ba0c12550c5d71a9d091606f80ef04892a7e43081808bf31d5c20a85f90f5d2a4e09d8b8e9523292412946a58b921e4205ec01b01791a6e34d86a48d0f101434346ad9a9634e2352cbaf0d4a355234dc69b0d5a2eca541c845017a46ba53fc033058d29ee114843a84cf099c36b4a6bae162e1a52ac3dd2c1129369d28b409493036cac34a33a9e224d24ebc05f060d266e2df87870e65265e20980f292bf102420580f28d1f181c10785c48153172c4af85bf0152285a321c68f0d1a1554321490b86020c5418240598a5a0164299485f803602c49d9471d8bde0b7234fc21501e5005635380148cab565c2ac8e7c8acf0d9c1fb904322c10d961d18364847f08fc103443187ee10c200ac6b1172600543588a4d0eb62e247c98dce88bb0dacb7c422fa69253049b240158eb64c5c00a875b133a1ac4564845d175e1954117445d88ba00543ad8ac9074616642b3445d8d622e4c5b086b117121ac434f922510be2d441f1836707b2018c9688b9c845f1edc2e8859908ba08bc2af469f87d2217a00ac01514a9123e14996f0889315644eb424d880628ca00ac71d0eb6373c3588b930d622d441b0899b132e1a7c912848f122621749a48b89008e489448988b50e8e1cdc2bb8139252a242c224824d00291c763588a490e3a0fdc53591608e3b29243588b610d6229ec38e8bae94f70f64206944914d7018c0c58b9d294e2e4a38ec3670d62217ca5083e31226018c38e88c9173a062c5c990b92835217ea50891d110e217c77b4a5f82aa00d2525c40101e529265248a4a94ab1ac45d24a4d8d622b52525c6b1171129263ad86b11b9e457c56a4a4787ae46c24cfc5d3133d291628086d294870f7c520c0b70ba6079a0a8c7bf04760542500c7bf2b65159e11d95a31402159a278c5d309e128ee37986f501e5153e37995ff0a9e51fa51cc7392b1508be2fc822e946f57742d54a338eae0e8c4944a2f83320d3a515d4690875289e7e491d70a0e4702511d2db235d256e1ec8367081a59ccb34964c8fa71aac88d465588265152275c36907390efea5a917b04f10e261ef838887634f4c18040e98e5a1cc498f40c1876203a432a80c087630ec406080e909d60efc75c895b19ce30a42bb87d329890efe1fe83d50f7227e411983bf0e4a10f49e080290d822b241e181751cd113ae27580c101d209041d194da88bb174422e4017802e3a3250fc0172881285e00b943c9427005c5654a0f802e3d7a503c0172c35218600b88608853005c2144a01802e2aea494c017125127d600b8f508917005c245489b802e226a4f7c017263127ae00b951493c3005c53f40c9802e0322103c017040d277e00b974293af005ca4249cf802e5ada302c0170c09272e00b940e938b005c97b49c1802e54c24d4c0172a950d3e00b834e9333005cb844939802e5c3a0edc01703b523be00b90709183005cb6743f9802e0fe22aec0170ab90da600b83688473005c11c4563802e158a45cc01729e5224e00b88928faf005c52a47cf802e525a3d0c01725051d8600b92748b5f005c9e74575802e4f0a079c01701e5157e00b855e806b005c01a44d3a576582a074c7a11d7203a42d780e9193a101c3da873f018227e464a846f181a3ce45ab40e981d2134c20387b501823ae42ba87cf0cce087495c85d52229199e611931316dd15d607485748c5b0874a3b44d3acc6101a140c3d709a503a6203873f01821ed445c89f905020f6475c8667124a1dec45d885101d2306c3168bd681d311bc90280e90de21d82333c4070e7e03043da88b913f20a0436f89390f2e230433387d691831aac357466788de199c9148ce885033ae4678892511be235c47e82809173101c06083d92d3a1034a1586c71d3520d697386328ebf22046e9462d84e650da275c8ef0b3e13ac2b48479122247e2269c2c12855101e75c88ef09a6101a307c5f3299d134e2698c2926262dd2269c747221642143af445d802e1edcb404407a056339a1bac13b0c3d03a666682f519c9039ea61877281831e8406080e701d20dd4203845d0b9617c43a78eb909a64a5c34b860f11ca238445b8ee50c5a20d422f92952c6e307a41ac6dd09fa172ca68929a8c5b2b745dc8f9f17b5183e22e85759d72239445b976c89a7039c1d2837488bb005c07380c101d20dd41ee84070e9e0e94932929709a61172203d5a7080d) (ReplayFast.packedGroup 6 0x468a822c367147d40ce3a686e52065410e1398c0c894749e42518534a067177c3ec502d9a1211bc691502b922247e2814d4cf0fe60a8c6ee8a49041e005a812c4f704cd297e36e84fd2536156c758872d1bba533c107945886b30d6492e96fc86d31d641b496c707360a4c52f50239cf235c280cc095012e024ca848306a0230f8ca6e500bad8a1b6437996c8994311b42358ca0a00f0064016847f2dfd40162e88235278d051600d819f028a55527ffc05308fd3f7623f8e3b2c8d3f5e42e886915053da62e980b31ed13f2e36e92730da651140568016927f06741e849158e5a22040cf8ddc91e324543694071816e0f7c36e85d300e20e2413c94b503ce0aec15f944d02460d6c80195f30a6d1e7e9ba90d48acb15941ec8f8b0e5a24fa2b2c6dd0ba60f642b291631f1515d678e8edf1f9915960d0879e893b1734b4788f08937127424d44498ba61b84ac883dd0f723f5c1d687250892490492280b7296a46bc09185650aea10f22b2d6d10fe61ea4a6744498f720f741fe96730aca523422487ac8aeb3f5c3d787ad041e0c9c2ba92db0b7614ca517ca2f27b53e6e12c948e9f27051cb234f8b89fa5a1249fc5d309fa1fcc7498af5127d3e262e984fd0336170a7bdc0331fb93de6b4483f89e831be45234a8390fa3d0432640bd950602f496d4f77831a554a4d4c73904e648ca3ebc6dd07ae0b0434080b5015e13ec04988b91352437c3eb86f909ee1b5a677c6f119dd3db615c80f29ebf02d423b8ec09eb71b8c2c6495789fa0adc4c2872d12ad343e37182ad2a41265e09d8d0e8bef1edc2fc87570df21eacafe85f7132d3cb651f91a1085d273e32089ce99eb168492a499f8bf613fc67a40e1803603824bdc3df133d1b6e32086da89f7191c27d48efa9c623ba054c0d701510a2e39d94668347174c14540e181c2068a42fc3df10bd23c679688f0804f009ca3f495792f6255a0fbc1f726393d5e3a58f56878302541e047a383de1e8a4efc10713bd2b2e51182f915953d6616081531d090486378812099ff5c4c67f4f518f7e09047a7c3a3086128be16089852e8a291c2a98a2e9e970f8c3718a469e8b04ecb3b4f3d8d4e1ac45994f3986861c2a79bcabf29ed3cb604a80990b853c9e1ee9626964f0d245934f09a516005a762cec50645197638185090dc61972781d4910da53be607892d89a1b1cb46864b05a96e4584ab98b04817b02f45114a83847617441ee8a82960b41041cb4a23847617445828a2294030e8c5004291852231f263dc75906ce0fdc8b089ad0e6619dc2de86d284871efc2018e7d0caa17e412186f89253100c3ab8928887f31ec21f4ef5a2463c6415291929dcf51b40bf4ee589fa1fcc2e582b71d62156407789169dbf5d0492c4edd841e03ca76bc4fd0fe63ac466782538a9a094a762d57305220ec275fc0ab0162291651d8a449d771efc3524dd59baa509a75cc56309cd3a7e20a8996856b4bb499882b49bab0d246ea4e959de25dbc36b4e8d8d562fea37cc6f90dee03ca6a6c6a31a993a2e3558b7e9d072e2c3558d1e85e7015c1794dd586862f4a6becb530d56324266ec26f19b91e7e27e85cb1bba170c396879f0fe5359623797229a97352458f821d19812c9e1a38b269a8b0d0c7a24d298ac221e2670c6a91805241606e85708e1318344828708922333844884cfd8e724fc267dcfb51aad33de69892cd1a3d33d67848ef4886b4cfc21a4cf38aa6245a3e5c8810f9600d2522cc77012e220452280349793005477e49158ab23ac2307c5f3117e183c48a8bc899df1d5467747b18f620f2a2f6c46f209617b2677c6412a423a5c3464ce9822633a2676c0b500691b0e32486c299d7292448b4ce9adaa0d62548d45915210916122902e8d872204361809718ed339e0d085cd0afa14042e24ce58c8e1f2e3e584fa999f037406f86fe8d87220436686c301c6333a24dc45509363ac2670cce11a3e11a42368d0699c311ac2368d008d371a6c9dc4cdf8f761dda66ec73921ad1296252960329a603c41334cdb8cee1b5266bd36f1a853356199811699a71b9496f4ccf8c8e31dc93f86fe89f713eca224ccd8aa21b5a26fc87924aa137a3fbcd290fee35142eb8d3699974eb49b04cc98a9615b2663c09f05b933167bc8e8b09623ddc0018cc5036e3ffa662d0050962401a64fc03108fd31fe63f8b6e993b11b4a704c9b8a9215c264cc5d308f132566be87fc98ff177c5bb466198fe198433191d498ff451c32f915298fb045c36a4c7b821e5c02163c32d058d31e663b9257022e191c93f4c778daa1b5c04c888090af44147cb82cf226d20de07f830f069a215c3ef88372e3531d62a49360952f03f411247c98f922a5a639c11328c130a68e6964b1e2d309e8d69214984b5084aa19176825704ac1ab4c1b822215ba606c46d2bf23e6a601c73b1212235423686510e2e46220e2d019038a58625f2cedb20223b5a5f1c41b029a413a5f0c7570ee5226ea87889b139d2f7e15289f497bb5ba48f9887c85d71724175462b9d3a0c22278d59f0c5604d42784bdb812e024c1834bd99d3a3baa5e5c34317952f5ea5a807184f201c41c44bcf89ae1b025e4c7291b552ede75788c105052ca65948b3904de2eda55dcabb18c124de3a48936814303dc0504aef8e562bba31bc5d10c6d26161eb89849773172c8194bb38182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x319c3fa87e918f611f602f803908fa4b8416480a50a0a11e263dc08b1dd600e4b1089f498cf0444869810901b603740fa81f303de07c48a79143212e414430b866d084e29242d8815d081a51b49c8977b0f1a099a23ec47d1c761414400900c93d71ce449145af9b621e42245c87f2b75112605b8ec10afe13f437087f327d21b5c396872f0e421c9c15d8ddd0b5e27ac15942298dc211241d69591046e08a439086f90fe50a0e24587a105052ede0f482ad20f10eee43e885b26720d841ef838904f20ab419b83bb1fbe062c10b8a408aff067c2bf8ddc97631d4cb4c46538ca619441348eae96bf084ca2c4b0584f60d5488d45af8ba60a0c2d785be825f04bc9794a878342547a519ce05206e1b5a4e5c73d271219fc3bd8217066e2194a5a8f3504f10f0639e892327121dec99c8217078126161f187af0f5a175437192b908361c1a12ec73b04b90f064328a8282a70f6c51f82c1148e26140a984fb0e560f3ca8685531396495c1e048f587b61b7c1608a47130a054c7918553199e495c55745638dc2158c7b48bb691e3319c6a9931317611d165d28b930bbe2d1439e930e8d3f177cb8246358a2211e22d9c0fd2805159ea188a3a89c31b04a7243458bbe4c2c8d142af8fda14f404880f91d6a0354110826b055e0d14919443f807203dc21f445b888e141c21fc8752cae028a21ac54b0d3d10ce34c8c5a87ef1ce485d4357982a0d1c5df42619d520e3c775423d8b4217fa0a7d0811785036647885be810b2f2404240a988664e82042d4b705860d9cb7283fb07ee0e8c3a280a9029e02145438437160a08f427f80f2810b52dc16183fb06ce5b949d687452f620fdc1ea82c5010a441c1d18337049a036421882ad04c209a47b38d35246630045af8bf884c334d435d968c81530e8c1fb80a8829f0fdc1ea94b7058a0d9c042910707460984a6e96e5049a10fc1fd88f11d6216fc9d68a871609021621f94b705860d9cb7283fb22c20fdc1ea84310eb2190404283a30c12159c06c839b11ea067454382330efe1df40148357275a5ec40898733029e160421a815d08b6116429a84e1179240aa219cee527164f145e140858c821d64a5b82c306ce5b948b081a5010a13fc2de80f30e661df42d94085a96e0b0c1fd83f707460214054c77f086616cc1ab4085ab6e10c41ea83f7074603643ac83670c825b94a5b82c51e92285c7b39161034a4b94b2d86350e460ab41fd947f18f61b8c51d8689010a08f421b8337019202a45e4902b09c6117c5198d35271648ca69acba91a6a2ed27a4d161034a1d641b386412dca1ccc3c2877d28fe28ec2d9c23d1e9d10fe8b083671e9216c42d985b5087e1d64320899a887f0fec1ea878107ee1e2ca5b82c506ce441c1d18f4f04c210fa7a4c78107ee23d41fb83a316093b965d6938b17f53b4ea5594d49d7b419443e44318ea61ef41d284312591338e1f19044983f1af4b0a4b6b99c6307c9898b6a9a8b09c47494bd1aa6a531c919497d8d62351216ac27105aa212c95288e128ea1c644be4b3396662d841a18bd097bb221c432887117b934ce1eb82c121d928ce5f78bf917d628cc600442d823210b260bc5df1e912786399825b025e278259ccb6316a60fa45da428780d6024429d93288087092414c8043061e0a1a2c4c77f0b112ca65948b39182e09b45e84cd79e2a3c6c2d18ebc8d5b335c3568d329da33b4425784b51da53b5e1eb87b907fa28bc7ac4d218b961b747728ed69a1f348468792329f17539c39782b69d270d241174af5927a25da47fc3d90b9a1b7427e8f8b1d262bd4391872d24a23f2a32cc6a908d61c0c47f86589f0f15dcacd4ea7a4f25074971852c88571cf421542fd80ae3a9c7c382fd24a10b7e16f827aa34319d4aa1412b81de036c076944d09ae04aa8c3c0fb27010a46ab98291072945ee08681030a5d45be1e2951a8387200c447858f0a82070a66bc6ad19ad2b7622c8adca1df2f2c596834716b52f2e1a48bca9da343bc2598ed0a2db03c49d34c9f8036327a8b1d1670a05457606e9438a2b30c9474d4cdf8ea6337a897c06500d63c4a79fc5450a8647424e2cf3f13891bfe2a686fea25b1e04aba47f98ab21fe2891d1470a82453a886cd8126d60c12599c349068e2cca885c5d5261d4426b61922b1d35441eab996c30795440e00a87f6a1ef50ec0bf50df8b9617c286bc54d1d61435639f90d4825b04b439950d58f6a490a253d4211de2129c22b85be8313175c98740bf8fa202fc0c44d359ece5bb45cb4b5f92121f54b768bef1a6a1a8c5af50bf8b6e1802690d5792ba528a62ef860d1452403a66dc6411d2e336a275c05102ce13aa5afc34316bd2c865908c650276348285dc73b0e7a30f263cd6d518f142e636f850111e212720c4d5fb031142663558ad69ab32ed434e8d58a10b24f49a54b05960a1d642b3508382762e2a840cbeb02762b8a757c38904f2117c190944d1d5d41d62ea8f469473462438b8a38a0e30f6c4944abf8bbe1d2c8798abf2669293652693a504de2ef2827c1bb05b94136371932aa09719c44ff46878ea61cfc343839684a7037c27b825304cd411e3bf878d088129ee6b0879a88030f742008a7a985b11b46164d658e7235923ecc74b0bce1f62819c739206510c61b383f72e7e10c27c9c3dd04663e4a815c56908f2167c8154a339466) (ReplayFast.packedGroup 6 0x77402a81b300ba452c835811f249e3baa08fc60b1c0603f4111882b105a1f7c08f910502b244e48a68ea30bd5047e9da85231c065df417482fd227244dc891919e808b452c08f9097039e01148a2805d1c06453426685eb0a4211e208fc16521a618d4775803901ee01148a2809b00ba17440d9860b0142062c7ae81e7105620a43c187df100e1fa482a80a3095a14148a5811f199218c208fc05d0c2e4ddc8a7815d089a41448a3811f1085059602e89492295011602280f701f205ac775404580ba453423e905102e6011422f81b30c160284775914b0c4e434c4b6882b10521f7c3f4905525fa028cae391510a0a15249a6405d80ba12b48a58c9b228a05940b781b310ae141428b8f97008a10fc69ad05501ee511a42bd14b1d1205920b7c165229602840b785170ff505be0b7843f8c6a3baa0b7c05d1f2e452c0b2854702de0174256914b02ca151c050856f0a0a560c16492ae82df12b47cb90550fba1fa405091050ade1414ac18ec70592215c89c939b1125059623e914b00ba059426b914c82cb41448a4914d193645148a5805d095a05cc2618eeb228e14ec0b28d35129a4d1c7cb88951e1a5a34940843f266505968a5805d0986451c29d81731dd645440488c9b228a12b42c7914f02ca06cc0b781918a9600fc8a3899d00ce028407e81f122ae4bf489d87db0cc2203c44e91eb0616450c07983e5041e064484b4165a296152c02e84c3228e14ec64d914502e63bac01f8447095a02846a987db111205942b74d539dd6020482a8f0d2d1a4ccc7cb4c9ba2960174266914c887f07346a9405da29a01740b7c16f21a5017621f80a1229a05cc77580fd00ba451401f91291266057482881f1229650448a395c700fa2dac3ed858f101e22248a796af0a0a0304a2c9763041e168484b9209227e06dc8a485171f2d10fe8a5914d014205cc77580fd1e16425c64d843f0fb6222493085690ae229cc8a785492292451c28296fa887f01748a2914d02e63bac01f843f00f9326e02e9145229a05cc775803f0366326a785c05d228a45340b98eeb007e06cc0e68c9b9f2e326c05187eb0fbe10fc82a4c9b8142141428395ef22ba27bc8a4443f80ba0284ae38c9b229501768a68eaf228e11e48a585112292112c2918f970a42147c282815d20a205cc775859f193e01747018f0b229e163c5b584b322a21dac3c881490366073c21f90969e17452c050926091233bac2918f970a22452469a84b322a214ec2258891280e1262448ceeb01ee00e4282805d11221fa405181b3036e3c2c84b4eaf80ba4ea2744c0a10a8e15ba702c54b0add37761688ede9aa757dc84b4d35ae5e415263dd06b228d05ae0b590d296e305e48a6496f89b245324a4c62722991b9e37391528c6b05cc8a6453192e6425a23ec15d22990b9e3ef9054814302848a5427d83764c04b8f40a582ce4142050c0f51c06044c0848111021a44e47cb90d31dd6022c01c80650a62454c050815900fa496488284ad18f645a4b4180a5228e571c23e827d0fd244dc31a830d229214ec3fa40a58a62454c0899139021a3bac0848f97014249648b4803901ea01f425691a0814314c48a9810d1dd6044486981091f2e044c89c80f50fb61f743ef88890fd225242568c7b014240344b7914f014a41ac8a284b522a219d417394d308864524283853d09dd02962568eeb00ca00e404595c7224601745b89187228644dc05291051d8e4f5428281b3036e4a4caa89096814b11e4282937d059202924b7ceeb229a00e430b8d35228e571c259805d22a225bc2828ec7014a441416482cd26fa44da69ad14d095a3a248a291a1096a454263dcc67229925268a6853122a60434775811121a604247cb8113227203d463380a1201a25242618d35229231ec8a786170182292269ac0f5022644e40848f970222434c0868eeb0a62454c63380a1201a258c4a44c7b8222434c298915318ce03d4089913902123e5c0868eeb014240343f0882d0fb6019406d811506220c348a1913718f608840d981b7212e048caa74c7b82260cfc89c40a18fc220b43ee87e90fb6019470081bb1d6a088c11080a1067644dc367930f022a4522633c1f503e6453c8f591429293451c3f0882d0a62454c0868eeb00ca044486981091f2e044c89c80f5129214ec89191490c2e47ac2139143212e106ca2549498fb6022c5b8914323d6453c495c1c302ba4142298c10d1dd604247cb803901ea319c49595c700fa24ac8a385430a62453c089913906260434775806502123e5c045811121a603d43ed8949113a07bc84b492ba29a14c48a78c67228a044c89c8313021a3bac03281091f2e00e408890d301be036c26192850cda49e422185a1229214fc283892b09da425c45289490fe249641a1947c8a63044486981f502123e5c0868eeb0a8a03d4089913906264534633914500ca3b3c3ef948122a2135c69a95c718f614c493c914928f60b249704d35a0aa3baa4a4c7dd0fd21f6c6339145022644e4189810d1dd601940848f970072022c08890d301ea34d45b8889d228607c482881291aa6141c8a485bb129206c40d980a11b630f1c89b4d53814a028c16681b32aa244da69ac0db01ba035c2a1853f228e4524af885bb0aba4a2a633d14d20d6451c2a1811322720c4c371810d1dd601940848f970116044486980f5099a)) (q (ReplayFast.packedGroup 6 0x14f40fa80911c06493c775806501fa0abc84b820b056245448a6906b0052451c2d0844b208206c404a85b3050e182c2eb93250932196c35f876b13f215a204ac09501420c2c079854d22a60c7c18c8db1228500a68359147249e0abc84b8217005200348a4816b249e3bac07e8065095a06e4011853d03ea02442d987f50c16227c89f85050ad100a6094820b012a0114050830b01e615348a98313063e0c6489c9143226e51341e3955107ba00a49c842b1896631ea157ceeb01fa01148068065037200348a480230a7a07d404885a327da252c40a880f01aa209c185822103bb10640ebc33d289a44e20b5c1b9229a075c84b809502d6082c0ee81ef82ce3baa0eec00d2292008c29e81f5008a40340508065007603f403e87db0fc2223c4448115105a0c2c11180f30a92451c225894d0357175c279416b80460114806905102d63bac01d80fd00fa1f6c0e18c7a82d7075c8a684cd042e00348a481ab1f2e148c0b58b6a83af4534011800d22920114806811b0b4625cc4a58eeb1026201c0b39051108631ea0dcc045201a06cc0dd906d1f2d064628384b880474534011914e814b03e407e8bd91f2d008e050914b0a96008c2b886172295008e01184cd2295008e256800d2292008c8a3853b00d60244022900d014245148a5854b09b2135c775915101fa44ec97e899d0cc21f6c633889d061603cc1078213212e41440da819080470284011914a80bb1a3c2ff40238aaa185c9c7400da29a452c4b1805d1f2e00348698045201a06ec8a581ef228a01248a680230a0a029477595c71a69017602e8517229501768a5800d21a645344b18022801b4534050800d1f2e452c2a3851703ad00360f7914d02f2003425692792b8d0036022914d03de40340069097037205e47759145009234d428281dc801b022c8a68045201a058c8288119001a453c0ff914b03b60c2c15791472246163c98880f700b90abe4b1914c83e3210c2c7880d113250ba0f7d14b229a07c42a384cd03dd09f630e856e840b01148068205041614c486941fbae5e01f20f8c4bd24f107be28880231cca434a0eec0a1229645342a381d78c4e15ba0d5c045201a41440f880670356141440085ef0fce182c4449527227e49248a341aba0a2019c0f88045201a085c0b591450a0e17bc8a6860b09b204fa0b5d051008a41ac0c191471262299209fc0a1281a5abc54d406783e20114806811900ce06ec07c804101220284700971f04fa201440392810c161fa43ff882b100204fc2828507228a014c268847b2d5e110c8a782af0f99029628284e90a22145c0ee91451f2e1fac3f687e9011603e4403882d014a425c925816a814b0114806811b1eba1e8ca4495f7014905ae0b5820f0b7619b20c9d71f20a105ae8a3806b008a4034050914f224607d409587f52d960c2c828820b13dd008e2a380a100463bac26c856c8047008c8a38045201a028403a80fd02d61f6c3f0882d032606cc0dd8f97118a41b471485bb2b8e453c0e19051041651b44f782c107ae4c820c9c547014215bc3058617044607d48a7416b81fa0114806803b0a8e028403e84ad0ad9008e8a38217008a403484b811b036a07bc0118eeb007603f40b5882b10521f7c408807d032606acae3416b842e451c0118eeb01fa0114806803b212e07bc0da854709d20284111860b0ad612b4266807d12e645143ed87df2912223c40181d72bee50bc82882132245008e84b8547008a028426c89310ad6453c310816b1f2e013401180ba83bb011480685050a2e20047cb41d7814227bc2a38045201a204c9f281d72272224c1928cd083af0114806811b03de204c0c985a1014227bc0eb915302de450c195914d03ba451c22a84c32a461904a2841dd83de0234035854302c1075e1938333227205bc8a141ab8b4249320b7c101277905ae022900d0082022c2a0806b0c16046c0fd81b9229a189c86980f91eba3b8ca01882905920c2c408819327ca16841d582b110f229fc89b41658a5611e2095c58f023f02948a6405d82f23baa02ad26b1eb901168a6811f00aa01147579144808b05ac050805d02e63bac0b28f97007203dc0458065023e182c701914b0c4e185c2a490d3229e07d40b791490a7a111c28381d7212e02540ee8a97008a228445287df0fe204ac3fe40458832452402284ed0b4206ac106914308364bfc89c41dd81ee00e40eb9097012a141c0fa80650142380c4158829104e1f7c3f4955902574bf492c909506160ce48a880f3025644e20ebc1b708b505be08f805524f105ae8a582c90142017402281731dd605947cb8039023e182c70186270c42185c31285490986434c8a7837b03ea3b8ca6c81b7212e49e4a08812308ae249a0b2c0a100ba01140b98eeb1c064fe43fd86e102ca441401e914b0c4e185c28b85eb21a6453c8a482f705da03f40fa853d012244e489b830d17bd059602e80a1008a1fec9fc86e11c060bec2f5914a823f452c02a914700ba01140b986270c2e434c8a7811f228a05742cd90510b1e224492d411f80ba189c8698617229e05cc77580fd228e12c401f807d12561f6a02ac59900b901168a58055228a01147cb81d721a6073484b81ef03ba01740d9860b0142380c31a8eeb007e03f4111882b0fbe01f425695c7229a15242b685270bd501560228f9703ae434c0e6909703de) (q (ReplayFast.packedGroup 6 0x3ba487e4319807200fc7ec42fda1fa43d42588eda85f70d244d342f79eee176c83d42ed8b9e3cca173d6d527a10ac65ee877a84bb04ec12e42af88d22daa13ecbc718020fa45e9426f8cc2282a112cbc5175e2ff41368c64844302a46f8421f89122fdc10e8b2884171e4439283ca84131e2439283d0840b28ec2c641fb8e765bb208dc1e7108a042408d41f18b7a488a0f7c21f0c25077609d8b1a83af15e427841c3802a1d8a0dcc5d307be02dc5db8388832703fca85803d272905ae0588304827f173c83940fd970e30ec9898d18818b04ac07e80c50e220292095cb2902560d241a380a51df62cb2095c12b01fa0294062811f2852279a095c0a5018a1d1c551411f967e09bc5dd40fd9666029473b80c5802a029605280c5018f3a3459a40c59baa02a40528dcf1ece1dec91995a90142221c4288865055a35f4a9a846305ba0ddc1b383e303760f2c1ec80b9a1322c7a052cf67121202943ea8bfb1e722eb2052c0a91ece242450280a10faa48845e140a196c630649898cc0812b0e9c332408188261eba03ec5f30ee60ccc6d5404d8f723a02022d009202e0a94748402d8f1a1dfc515904680534084a9c8fcd230a465c8758ed8804745ac3319206801b4534011800d0986452a011d14b0052008c86980a1273e4532014c00d0a92452a006c02321a600340b1914c801b008c8698b7120a2451c0069149008a4034775803b005a00a4026894c80530114806802920a204640069149228e112c29d84ad229601f48a788431d32201203ec02324c6434a016c07d1dd600a482891470046434c2c7914f229a00b42569263229500b68a591470046434c00691490bca00b42d08523227e3e5c17388a080fb01148068eeb007600a48288119001a45248a3844b0a76008c86991452b8e07c48a78209229a18648a585e528b2168489f88a1264a1f7c4469067010211cc34e915109ae0302016c02321a618640508e04805301148069051023200348a491470a76008c86980a10a0a452c0149145005a571c0f8914f0a9609f2033c0151759013644a889925021f9406296ca805b008c5b890d28053452c282802321a6453426694568047452c01181f5001a4524022900d00524514024802d229a013425684d909863bac8a380fd00fa1f7c143404da29a00b40149145004607d40069149008a403402680671f2e03e4283880103721fac3f385d7100e0454b8f806503de4142033d14d005a00a401181f5001a4524022900d00ce451c0528287012a201c08f406780ce02e48a64095805a01148068029228a012401181f5001a45240528287264a1f7c04a404d80ce01348a6802d001a45240149145088e01148068049004614f40fa812b1f2e02e48a380a5050e031c99287df113e13b4234809580fa253404a8eea817300340508e03017104ae22385071002595c27640b9a822115c00f80310a92046ca9f85250c2a1e0c0e9892729b202e208dc52706f653f2063c02d001a4524011853d03ea024403580a50fe9019e026914d001a45240149145088e008c022900d212e168c4a588131032201c45288750a0a141c2348f9712e63bac0b388f9210e4144a1f813f2bed0136022900d005245140248023001a45240269097023606d42d18067028101368a68029228a008c0fa800d229201148068e030256182c0dc8f9702d603f40808eeb2272013475185eb05ee031a0b5c12b229a05ac8288167032506e628385ee83274534310860b005a01148068029228a01240069149004614f40fa85d501223bac03285b3265206cc3ef904100fa16fcae3857d282105ae8a6812b0c421894305802d008a40340149145009200348a480230a7a07d404880a11c0604648cd8191262206cc7cb858f228e5044018801f08ae249c05d8f33017104ae8a6802d001a45240149145088e01148068049004614f40fa8091014215a42b885050a92451c03580a52652201c4468471023f571c0b3812b0325031e0e987d080cf186c4a5402d8142019c0168eeb12de025499e9146812b04ac011402d818e01148068029228a01240069149004614f401684ad00fa1f6c0b591472276070c8a6905109ae025408f9151227226740648660805b01d40149145001a028401684b52b8e45442a484a90cea00149a6402d805201d41858045228a008c10b80a10372451c2a49411005a03cc08f817e8373031c185800d229214f489d865b0dce030437f411f801a45241058a6f0409019e0638045201a00a48a28049001a45240339051023e3bac0dc81d7228e571c0fd41d7861602842a4941109522dac01684b527d645448a18675063e454a0dcc045201a00a48a28049001a4524011853d095a01f43ed888f285e451c0b5c4c32299047e033811e812b0284188830d0626450c89b9153012e4cda033c00d229200a48a28045201a008cb8f80951dd6019c7cb8e9d008a403408c800d229214f425684c703e2451a04ad2810fc2201c41580c7061601148068029228a012401181f5014201d403e807b2b8e12b42a485710c1607741124029804607d4022900d037200a482880952e3e201c940882b0fc205ac18580c7044210649278eeb03ae01ea0b5c0230052414404a8045201a04640b584ad001a452429e81f501224c443f780fd22725d9c77540958b1e31ea014c16b095a06e400691490046) (ReplayFast.packedGroup 6 0x4c4c03140598ae6016417b87510b76001c32087930c1617fc36e83ab0bbe3d5c1a2860d07d21b8c46d84b72a421b4c7cc88c9250a583466d8993196a0e94405851323b90bde51485e91a7e0bdc68e45e98e722c0c0fd8d1680b315cc39f85bb0dba06cc1d587930c16172c27e85e91a421cb43978727299e292493080588bd313f42e5873f0dba1904003875120521cc402c8571279633aa2b9c5bb145215cc47885e926561b8c1a245e98bbe537c2b988c92e32264c6a045e58c9a06d443e45e38d6e19ea2ddc5df0c1a236c42e971919fe30ca2d9c3df0f16499a0b0c1f50a8a05820dfc3490e15027604e821b037d165613695a88adb09eca8b8b048abf1cf433f95a90ef60cdc13488712dce0c0202ec4fd00ba533a298c3df2a0114ae95489ea883f338c20f45218bce4a6217eced105f903a639180e883270a940c9416f83e605ba0b5c3df02d513c6228847e89a311a4a70445b8e4e116a007c109001d123e322848e897b23fc2b244b987be4062070c02f01c1126e106916e800f1bcc00344998dbe3afa238c78d0f61116e3908d0c87f7191c24d43398c821b0a11fc29f106d08d609d8579031a4b1c2f1977e82371b84062406388b62cec0318b4b16d61cf4238833916d215dc060827716ee31fc9298b670ba6046c5ab83dd154d046e3a583e92669018e238833907b2126403185d12d3a18dc4dc82350a96046a031c49916d631fc238833908620e9c0318b670aca17fc1fd823f06aa46521fdc47109322ddc5b5874b18fe018c5b380b707f61a02031cb3b09322ddc5b58c7f0e961cf423884b916da018c1f1933489730ce41d3849916d631fc2d085ff094f14142b491dc893311c419c966312b511c6238873d167511c622d8b6f08e22d5c566821d01822dac63f92b888e30ce4238859b16d603045b78acd16762da409d8c7f257a4b32238d2c90671116eb31833887f72cec39e826904f64cd4ad483e3208a2d2a19cc0c116ee2dd45648f2a84ef09dc67c8cd91766598c5b581fb19e1046e08d81a103324eaa073c0e718b61ce448440e781ce0d620a9c15311e9039e1ab80e70672437c4588c5115d211c463083fb00fa063422d8c5d0dca4d3c623445b81ce585435b845a88e3039c1ab89d906f70e94838433998b630c41ab88d50dbe0ce4221837b1845110e3ea88ad11aa422423586390cb90dee07383a51e9a03f45d58c5c81cf039c1accc5f0e6e237c489835881cf110c60a80e718ba0dec62d971910fd116e22d8c5a8887110c55d8c1501fa1cec95f8b4288870f840738c5d0c820d5c3cb83d71ba60adc16093f518c21b8c2388ef718be1cfc3a88367262a18f4b64443392be41121f0cb4307c21aac62d43e1982a0f8477e8c5f16860d2422143e198c211c41f086e3182a2d0c1a4928f1202220a1f0c0e718ba190460a83570b1a06143f9807d055a31441f0886910fe4a3c5a143e1982a0d5c1dc8d13031606343878ae907be4b9c52040e78866039c6308c1507c211c61ab83e3208a2aea073c0e718b5110e07e873b25224ffc92340e78e7249ec2218c2301ce54ca221c095131a317a21fc28100f90d5e1ab843f18ba31845df8b430dda316a1abc471182a0d5c5df843f18ba110c62f8b430d46577c73d8c5a88e311c4611844318be11f62ce92c888e312b421f8443183e317a21fc43f06ae110c62f835517ee09eca8b847088e717fc627911888e30d5c62d8b4306aa2fdc13d87d2887f110c62f83a50886317c3de87510eea3d3462d8bf70d2e10fc611445b9846113667080fc88871d6c22180c486b300541ac875c8887317c00a8443131a3172221c0152b6e3cac630443f988e303407e43e19d4a2d0a1bdc6f11d365c5c5a143598e8e311a19cc6ab168509563bd8871241e5b6ca7685e904aa39c218cc7830f020d62175c73d1249093e1a1834716c908fe3e38b56839f45b49af8113289a224c99041338aee3c92093d01f0ee240e2073c46d01f901f66468c0726262d3a02ac13b01f900a601485f30f6e0e1a014c029047e166c1754029847e5c1c17585f30b3200a481d8f890c1d00a63ab823f2e0e569c073807d01e60424086855d0be61edc3d788bf039e2bbc5f080c90b920bac2cc84a7024e182c88a89170d9e0dec164939d05fe1e2439985bd018204cc35c847925d201540b48029230a093c8a840559612331482483191d863a1c7988eb700aa3b6a18cc31906723b8c0018faf1f4620cc7e041cfa65e2f84ad38127047e5c1c2e480e70b2a0ccc079977b0189039e2f985c90a8e15340734127847e5c1c5f0854d047e0bac2cd843f17c2073c11f97070c1e20242e485f30b2a049c17587b70b32528c92d8d712076044c5e489170d9e1ae409989110d8a0bfc72083e0887f2f840e7823f2e0e183c40485c90b2a0bacad387b70bfa03249ed859b01890dee2ca80c4839f0dec394871f0e9e37340e785950f6e1724a8080c486f708fc175970702e617242f995a700fa1dcc1bd85bf1b9a17d40e7855f0aba534c28086c527ce41cc09986b926ee0304209cd7b071339342588e4086f708fcb8387730be61edc3d785952b4e1c8c1c481cf041a0734b1380c90d8e4e741bd43898e461dcc2f985c90b2a170c36293e707be0deeb3180c4847f4cbc5f085f30f6e44542fc95a70b9208d4679823e867b03dca9493de8673)))) (q (q (ReplayFast.packedGroup 6 0x195c2378a610a42298a14ec5ad0f6a018c17485150efe02ac05882c90e7e030c06580cd019e02240468a2115522a7439c829d1516095403e8199040a22ac2908a78853b2884046808f2d1e06842de849d18ee01f412d86e30e823c12031c5ad0f6a1dfc0448063025f02ac05880b7150e06640ce82c1085e081431b833918f1018e04485ad0f6a14543bf81c7039a02c405b8063025e1ed4539877f07f6140422781b11fee1db487b40638b5a29cc3bf81c7039a02ac05883df29f60a7401980310c8e140422a92db036216e436786251d3a0c8c35e87c900c518967fc876b2dd516e69af835c853b02242d687b50a2a1dfc05880b7025f04bc1ae829d093a45b4281429d815602dc31293e9033613fc2b39256825f071c0ea80b107be1cfc15f86d1006a48bc0974063853a018a2d6c1d50e7e14c2268c9b30f21129e53e8a4f13122982181cfa11fea19a47f042db8f2a26f41a38a3085af022c0479231297d0b56747815190da2134a5f40d181a20544104c59b259105460a889bb0116023c4f18a6d15620b5442782da82a305444b880d10f7e022c04783db0dbe29b416a886f0872282416082d70d4a08246c289e3034e5dcc09d8da085af25c4046809101162a54a4f88d1104a093216ac15112e202340458823049b53544f1415181a20224046808f02a209344f1968b0e420b54a658a0885ab4fd4169c6df05823de2126c9a513762ac404782d513c505464f180d1049a28240a8968b0e4a28fa0a8c24d141203440a8833704761efc04680910116023c4dd89a504da0b4c18188470e360d7c95493c111660c8454a945f2bae16b2126c08f011a3edc4d28271156108a6a4f8a6c81a3022411482d701a2134450483d5049a08a416b80d115862a1416b822901a2129c048808d152a29b4a4f88c911b62344412841901860334045874b2062582c8f889e329aa3d52268c091011a08a416b80d1152a29b4a4f88d110e210e2253c22905ae034454a85d7150910e674789e2855f53a474740d1a59202241d4859d13660abc4e98a75147a298c2bb80d1140e27f4747886b116e48dc54740d1a592298c2ce8a3d14ea0ea43de873f0116023c54c85ff09a2177c8ce8a5110de24ec747934b13fa0f8c1ea923f08722b944b3813b01a24052157d2c9136616741d487bd0e7e0224046809101160fac468882510e2197474785b9140e17fc2538a611fc65354157923f12c9129e04483a90f7a4b242ce83eb11a221c474785b9140e0f5446488db011a129c5388f372c9d129e2eb857b07521ef4964859d07d623444388e8f0b72209446588b7011a022ca6a873f0cda25644fc84a7146919b691b958512d627e452b465d87d6232c45b89d1138e27342bd923713b516e61f588cb116e27dc4f88579246e280a1f5c08d0122527c90f8a6085af08a45528a8b14f215ec04680910b56039c46888711d1e10c403e422984520b5c1f542af855e293a16bc4310f7a1cfc16b89f7137e02340458eff13663c9c4a942d78f7a1cfc25e82d701cd12f6046808f29950b5e4f482d713a23c9c02c895087d7278c1f589710b7212f452d94b1115e0baa2dccab113c62824747933913d50fae4f18a6d011a022c77f4229811a022c32e866d13c60fac5048e8f10de208c114897129aa29b2114c9e307d62824747886d115a2134045808f0b9a2ac416d89bb045252c452d43eb8f720f541fe85b9150a1a3c4b881a12d0a0fac1e786cf0f591a3e4f1808d011629b409d90c129a919b633687b90e9e0ea4ae089cd0d2e1cec75046758cee48aa336c73d0e9e1ee41d495c10d2e3a82332d2cd13f519760448aa50cba0dec4db465d81ce19944b4865d011a022c07e813b29aa40d440f46658e7e1ee41ee86619366589a32ec26d13291916078902487ff0ffc52540e3812e026407180e52ea118e69c183088c6f00cc312c6df0c920afc3124635806a22e4b1746258daa4bc436c46218b16371a30dc77b256a21941b0837716a609b45e346198c761a7466e46159b4a1e42287c50f25290c5612b83148c1f49e4a08852e8bfb03749c245f584e21a746ef45f384e209b45f3459380d241fa08fc593023e31222c9c2710b2517be34995d28bd71d145d745e98686331a2ddc7571b55164e1368bec8ae71d5c1eb9449081a50ac88a820f1e121eb2279c6a711e111de33a941922ed0fbe709924684370a9488f4219864e45620fbd6591e2d03863bd8cfd10ca5cda04ed34900f901662ef930f00b214141a286eb0dd2182c3c980e10bfe3b242d0809d043608641f78607041e084c6e881f71b810fbe2a885551c9e390c048806b0896325204ec7930c1603842ff85a100b21414764870d068a1bac374874b0bbe18446f188db11ba23649ec881d1152230c91385510aaa52c43cd8e4f1c860fbc035844b09e6228445288070ffa0274983859281c3016428283450dd61ba4372860b0bbe39742b484ad01c2379c3088c1b11b615242a388c91c9239544c9844b2762419a070c60b0ad212b410d821901c215242a38e491caa112c048932681c315a4256856f2abe04340848e1f1aee364c03290550fbe3b3a02cca290b7606cc2b980590bd62a0407085e908fa32fa070c6dd0f26182c2e584fd14be348422f84770e5a0ce4a6780e11522437ca898ca88bd715cc2f180598bbe0164b8c94de85ef) (ReplayFast.packedGroup 6 0x1cfc3678e9b042a42fc899400b80121d3c000873f00161b3c8bb8e9b0dfa44ca005c009002e109c3a7873f0116023c84e9177041a1ad47d283790d961cca004c7b500021cfc004800b003a00040468091011e429419580711366099a038c091011a023c8528001003a4a741328e9721361bc485990c511561ed43a7873f011a024456e8771217a198c863401d800200243da873f011a02440478e9b003a429485b8e97058e1b1c366909b04b207644bf9093211a42a414c841b130d00760008009002f1ed439f800b83a6075426840098e9e1cfc048808b011e3eac5bc8009213a3a6c4a286c70d9a5472004c7b50e9e022c048808f1f562de439f929d2266099437e8fe92b5e3f1c56e83811fb60d547b2858f1f722f2c4c740018e7e0244045808f0002005c0a380d9003a3eac5bc8009213a45dcb68849b02621e92004c071000200745bc808b0122023c7d5814700123f44b5884288013024400e808b000200247f68017028e03640c28fe8801300040458091003a051c5bc8ab51fa201c400b81b11eca03647f480c30b1e3f6c004808b0122023c7568faa8013022c048800b00120334067865b0d123e74147883925024cea065c45513d501c600b81470002007406c86ef011602440788b7903623d947f4908b1fa201c42ab81e91fb501c6048808b1fd206147f6401d828e005c39f801d01e203bca8c8553082e032c038951b0d6a1b44979401d81b2051c00b80010e7e007480980cb032e1d3c86a909d0936458a0cbc3df2026065c045808f156a3e9c10195c926be079a101c08f0116404c0d88f611f5a49547d481e98b1e030a0f3d2db0062048c9ae94b50a05065e193939c8197000480980d9028e0f7c8bb80cb26da4e72065c08b0002023c7d880d922ee3eb40a38017030a3e9a00ec75301b2051c00b86cf22ee1cfc00e8d8100e2546c35a91fc80e303648bb8147002e0004046808b1f023e140c28f74803b03640a386cf22ee00041ef808d011600742e996ef00e23e047c281e91eea1e5409a80ca80e30f7c25b93e9000202241018197078600d402d8070803b03648bb8147002e000439f92550a06458c01881e703625b4412a82970576007451042bb894e4d0a14bc0c3011606147f2858f1ed509560458fd51f9e3d8c2c78a791512176c53a41e781b245dc0a38017000202340458f811f0a06147ba83791ee506163ca80c31552175c54c40d9802e0004046808b011e0364107821516f23dbc3678e9b0bfd036600b81470002584c93b873f16f24b6ca8d8945005e1ccc300808b012203c42ac85550c820364455414785820004045808f074e3e9206cd471052e3e7200bca87002d032e50682af13d1005e00b80010196066c0cf86e107be0224048808b011e13f4760844920063eac19689c101920afc2b183091ef63f72065c4fd16f1005e1ef873f002e1ed433040178b9a00041ef801703ce2de4046808b09fe306c7be401d95520fa403e4017803a292406f80dd033e000404480cb2d36140436f85cd07be1cfc4778147093a18e415f93e924ae005c18340cb87be00042e680890122022c04785bd1f560afc50b814711dd030e50c8a8907d227ea00ec3df0002066c36f910d0112030c00e80cb0e5a1cc42de86d30ace0e545d840cb811200042e680c3003e1b7c0cd83df028e032c06c81850da60aec27f88ee81b31b7c1ef808b011e190445580d9060e0c1474a8fa91f6255b43348f9481b31904455873f0b9a14c41ef809101160aec36888ef0b7e3fb42aa8fdb0cbe3fac3b68fc681971b7c048808b011e159c0658fab0d9a0362065c6df09fe1b3c92b830481871b7c0cf819b07be0ce406180350c720afc9f496d50ace31f2061c6df033e0ce40cd8033148a42e200bc751141d00061ef873f002e1ed433080010186023404780cb04aa27f4a6589d284ab0234048852b293d032e046808f13ee532c4e640c3800202340488a03151e276c747886f119e527c53340639d1e27a200bc0b70592030c06580cd019e0234048808f002e018c00082e314422a2c03e94ed04aa21bc3868dca85c70234048808b011e129c453850b0a422842031caa905d22972000c0012a3d005e00080b70b9a005c1ef873f011a024404790c3214e0bbc17186cf2c4e42ac8668701216a1db4865401794e62154b6c40018b5a1dfc3da80630002066c0cf80ab01620ce436986d9057e005c24e400180c616b43da81c7039a02dc16481b3011a0244045808f07f606c400084a7114e142c5088a5d0a4327cc52892ad29d9129e046808f2672115450d8a9929da27f222ad33925520234048808f0b5216aca528a0c8003030c00080cb019a033c046809114422aa4545807d04aa1cec6f08dbf233636b21fdc0630b5a1ed43bf80b1033a0e7e19c82b685d30234048808b15322a2428594bd26e10a76438908480c7018c2d687b50a2a02c439f829d0b7a12743a9825a853b0a742d687b500c6071c0e680ab016202dc048808b07f60ba452e8ab70647142c39c839e85d302341748a2514062a3c53e83e92c9d0ba60d8925505d229cc3bf873f064622ac3a8864120165b144f086f30dea1154b7586b71fed11563da876f0ed64fdc1f9817e864709a43a4808d011e129c19185df14224d8c4f943fb815602c40448199033a08143af940120890c8e048808b0c76)) (q (ReplayFast.packedGroup 6 0x51c03840cf80020f5c06780ef028f254c011896510e22bd2077c08d011e52b440d88252672238ca76869f13f5033e00080d1011a022c067895480e31b7c005873f00020344046808b00e2255451087bb0b925364067c9ed019b270c747886f1046030ea6a8a1480e31b7c005807107ae255c0618a53153a1ce4048808b121222b4286846f01f9030e2e4907280e3002c038966300f901c6000808d0116023ca76886f104601c4044896929aa03f2044d663001501c6046808f29da21c449e9691115621b445689d10e9652c4782904d1391008e00080d1011a023c4a994ed12a900762e489b320e5005e24189c280170344516808b011e002c4dd94bf109a0072005c0170122022c0058821103622b499c84391412255c2858a5a801700044b8808d0116002a00bca9514da00044b8808d01160934046809110364aa4114400b849a29b2000c0010122023400b88472552002c1148a94803b296453640178002005c4dd80d129d628b200bc017150e000400e8a5b0122022c54a8023119a22b4558850d08de29b200ec017000206cc9a0801d01a228b405b8ab100e22a5401188cb119a23843ea868104d2269475596411eb622aa038c0b7011206849518a4316f2404c11584f51ed9005e00080171411008e000808d012208a200ec00113c62a940058a950e7a48ec04693711509002e000800b1376005c5438a08802f000425e89e2801700044f1800101a228b4004c73d05ad00060689663002e002439f875306ce0074061800122ce033a000c01d001201c41e389b3001600041ec873f0122022c0118fc71fa203347c681cb0f221dbc7f340cd8122022c0664023803a002403883c71366008c161800b00020f6439f809103aa071c3c88319074e46dc873841b231d01c6046809100e2030c39f800906ce1d4c8b38017003a033e368975681870024000808d0122022c00d819d074e42cc7b980d92169008e004801700460e9c06140cd88360d547dc40c3811a024404590b31f8e06640c74023801200741b38753002e1cfc8b386d1262a04942c0401d8012000400b83a706ce1d4c39f80910116023c8be8fa522ce0074059887922fd0076047809122fa022c7d280d922fd005e004873f0ea60e9c00b400b80121cfc3a983a7002e002c50d401786ce0f64044808d0122022c2e688b30342102c20490b31ee60f4427f87cf058a1b444228a1e8017270c0468091142a527c46782ea8013007400580090002005c1d3808d0122023c859917d212246dc1f48022802f1d4c005800900020244045808f135e005c1f180c3074e3f1c8be81c71d2e439c1cc841b04ca5b4c8c740c3811a02440478b79214a4dfc4df898104da424a00bc08d0122005c038c3a72165005e048808f002e4db484891790682260200bc091074e46da005c00900161754000801d002e030a00ec9ed011a023c00e401780e20234047801700fa53b4434848b1329005e0388001002e3a5c004800b0aa2033c43f8935019a56ec4bb898e819b2604066954c819f022c0478849297d01c600080171d2e00240058551146226f45068071019b0f8c4c1976880e3023404783b910d221fcaa689aa802f00240058515011a023c038400b811e005c00580cb874e460a061c08d011e26c44d789bd26c61d2c4da400b8012000406180cb001626dc2ef89b48017000400480c30196002c03e85df13f5002e00480010016000400480c30196176c046808f077221b445680cd143613f4a588a10819b023404783b910da213404594be81970234045808f146226f40658a0c8187002400080c3019a177c00540cd937a2834046808f13d25a7c4d540cb82a20ee2011c08b011e28c44de8a0d05aa27a200bc01700021b3c74b86d10046032c06680cf030a22ac7789164819f4da445594d322c903360e986c90e7e07543c886cf0da21dac3b680ee8197008c065808b1fdd032e01186d10d921b3c00b854714e6022c7fa80011d2e032c6748fbf0e023fcc0678569019a15c2067c08b030a131418188aa80471b4400086cf1d2e005c0048023019e051c0c180cb80020024005819b2796061445586e51532032c55b41858ea23e3a0c1c5470da21b3c74b873f0d6a060c3a8868d0d6e24148b941838da2424436781830fe606c40c28ef104a9060e35a86d10e7e2b043a983c8828f033c0118001002e0d5400080092122022c7dd82db1fa5033e3648001002e1cfc0e981d514e6033c3c840ef838e07348568183210e1fcc0d840cf8d921b44367897f1d2e033c3b5876f0ece1674341927904de22aa067cc270eda476a011c023002d033606e87f320ed008e04580010012002c36780231b2e03342ef89b50c7e2862066ca310c7e26f2011c0010d921b3c74b873f03a607545398791242e1dac3b392190d0622ac7788022802f005c367801700020334067832106a5036628b94fc819f033c539808d01163e147c187011ee1033e046808b14e63dfc046808b0ee23dca066c0170da21b24000808d01163df4866897f21561c04865808d21921dc485a4017811a023c8098a73214d002e046808b011e2884554807d136e0544a764009801254640058017213a45dc79086cf082a0224079808d011e404c85087cf0206041c1c0837f11e5005e005800900020234047801700e30e9c850401da996270a00bd5190e9e) (q (ReplayFast.packedGroup 6 0x25f41218bbc812b02540604143abb256ac5e6411d823a350a0a0c2630521047662c93131745034e10e963c80f701ec16782d11c1901ee6f682cd1bdd01068878921059e4442008c1bb008221ec03d87dd0fd21ffc4008011028214f45b9811d059e034a0a0c001002212b40c2816103ea06ec07c807b0fc220b4111860b0fba1fa440085050ffe21ec020937908321f6c164827506160cec0c7814d0b2605042b4815081a701ec3ee87e903ea06ec07c87e1105a088c400887b00824de400887ff0fb621cc03280d30bc214f42ec8b7327da050ca65819707ea063a008c16103ea06ec03d87dd0ffe21ec02093790022050c39d863e802307d40dd80f900f61f844168223030606140b087dd0fd220043ff888b0fb621cc43d804126f210643ef80650e7a24244568197031e05340ca8011059e0c5cbd295a90bc20fd2008c73d135248cc1358010832b0b24284811506160c6c0a0c141032a05a41a99216832b0d4c83e4141a0c60e148a040118282004409c8474828300040ca8140832f000439e8909115a239495280f903760104168833b023a0dc408a813906c614240cac4650f8506160fa81bb10f601049bc8347030904760a08143023a57120c2c1f5037603e403d87e1105a088c30587dd0fd22004282818502a2060c2568568830b01040dd81f526f221ec03d87dd0ffe063c20c81950309053603d814d0fb506160cb81f5037603e403d87e1105a088c30587dd0fd2200428287db100601049bc87df042e06140d585410bba14f4b8f81b1207e05a484741b1836238748d29061235649542de837d1de106c60b4905f20b6130c2b441ab8002200c03285932f4a44d4216838520ad065e00081f5037603e403d87e1105a088c3ed880f00824de49f2894b07ca17644fa418580f603e43ed8065030a0c6c2308115032e05a436791aa832f1b3c82e418583ea06ec07c807b0fc220b4111860b0fba1fa440087db100601049bc842d032e061428286cf070a417c82e850720b213342b44197a27a0e14830418582d22f8a0a6c8030299058600081f5037601ec3ee87ff00824de43ef80650a8a058413a831f031d060e0a881f5037603e403d87e1105a088c43d804126f21064164818306160cec0c2831f06a60fba0c7c41d110e19fc00b8142830b0b2403d833b030a034c3ed888901f201040c78e132332491c18d8317001a45d436783d3231e463441f844b0355063e185841905920d4a0c2c4191c5e464c9239131063e479a0c1c00102a207d40dd80f900f61f8441682230fb601049bc841910f60b24032809b13ea04542a285410bba060c8ec91e722621b3cb7041838306389c31f418389862daa0a8c00103ea06ec07c887b00824de4715815113ea151431f41519c560cec923831f0c7d04fe8418b4681df1d4cac740d1981e4c4c65340cf819630e2066c0c31871032e5c280c3a6263452048c54b1db9023e6ab80291a910236ad492d52b2a23f4153870681170ff41ee87b91dae0b047428a4701560f3c10786f881131a748934071aebe1c6c5494023acaa1c1a00ec1350371005e39d877a80170d0c6874009986a2bb404f8bc280032f24004802301a20024000881f116e270c50a8f9f1431002600b800912f2000400b8009011226dca568823110a18b2004c001002e002c045808f297e213c41194ad0012598c1ab4001802e0004068894f12aa258439d82d6802f022400b800101a20234048808b003a274c4e1895101ce27342bc821d146d007603880890016007400b80d100c6030c09d90d1055e27f2061ca6301fa28541f588c7295901c600e80890016005c000808d0122259c4b0949f11a221c4747895300c71ed42b9402380020344046808b12aa030c4e1401d802e000404680910116007454c897514e2527c468882501dd007600e80890046005c07e8a8b011a0244045949f11a22094a6a80e68047000400e8969002e00044b38063119e008a031c08d01223acc4b240238002002c36f801712ce0234048886f00460f5c09f895d12c24aac4b5401d802e002c000808d0122023c305801d12ea259c06785a90bb62344438802306ce26cc1608a3f1466032a00ec0d1002e0234048808b003a2a64518821d146e15ec544401d802e034400e94ad1036208c44284a7043a107a00ec01701a20234048808b1386286c2d488d1104a030a00bc017003a27a400e800b0002034401489511386039ca56821d10462214a5c80cc803b005c03880d11462054400e8aa9295a207c53888b702764b34544401d80c6005c50683d7003a002a038c063005210fc0a8806301a201c44f689f7295a04ec40f88b70cc901c64d9800b0f6a1cfc1eb807082a3018c00b800b0e7e00044ba89530f6a0f5c4d98071a9b251242d8911480c7000403184bd12a1018e038808d0116018c01480e702a203f2031c017011a022c538806310de208c077d4d513d1018e00b806280e3005c038800b011a023ca56881b26723a3c1dc83e313d20336a56882511c642742ea970480e30004068808d011603344aa40178002034403880ef12aa005c4ab89ed00b2286200bc0ef01a22844a5888ad002d05467698e8e81df0234047807101de52b440d933929da208445688250122022c285814714ae255c50141478e721dea077c0010122022c077895712ba0c8c4b540ef8002) (ReplayFast.packedGroup 6 0x5d40bd837f002a0e8c6d18d9b1b4e106c050418184ea052a0b6c69104e9056e33188f08297043c0a584c5098639a20a5c10f095a036c3c387890efa1e1413b814b09ca05d42d7815b02d2371a0adc58b02f637a20a5c10f095a1cfc26b86bb02b6052c32d827b2b12036c00c87890f0a05b40c0820704ae242c19487a11c8e125c73342078296060408887210e3e1c9434a854d040d05b673c827b2b1200643c387210e3e1c943c4877d0f0a50d4a478d7102da1a5431c82592b921534084856f29461d841d0415b8e7e036c35d865b04f60b2473c958900321e1c390871f0f121df43c2828d286a523c6b8815b02da1a546dc863904b257246dd8db50a9a08fc084856f2946106c3b08dbc851b1cfc06d86bb0cb6043c256828d1b52366401f80191b460e141178d9e851b1cfc06d86bb0cb6043c26b84ad1b8a00ee01d8019070a38241178e1c84ef043c6bd84d71ae9043e0609735021e15247bd928484d7113c288848081b7036c712825d80be00643c4878504f63dec13f84810a4618e206dc2690e7e09ec6b480db1c661b0426b8e30845f0a7c187828d0421036e00c8e1505921cfc15594811b9e1f743f48015175a2e2c23793d716fe23b456b80b71b11006600c80da845b39a40be8e3284431b04730410b80ea042c1c44113807e00f46f940a5814a4ed4087c4130217042c1f88d6e821712bc2598d6c814b36546c684b31ab5006600c802b8e7e2b2200cc0a50032025c01580931daa55ea052c0a50d2e036e19b873529fd029625680a5052e08b4085810f0226041c27384e301b608bc39f827b015208846b18dd702ea05a4135422f8e7e1c7c3c48785059209740dd9317091e58344eb8ed483771e1c3c4877d0f0a35ec6f48d951c6624340ba81bb0b5d036e08980df01b61cfc1a88277015237da116c22f055e08bc14b80a50f0e1cfc3919317240608b42a686fb0aa6156458085bf0fee397a116c22f045a0a5e25687870f121df43c280151c660a5c0be817b053908be39087852daa0d6a052c7210f0a5b5415d935f1206029400a8e60814b1c843c296d505764d7c8b680f32f62240c2568107021e1e1412e80a51de209a416f96971cc21cfc6e78785066e1e1c3c4877d0e6a02841178d7d04160f8c923422f8e7e4d241178865028e355a052c73f014a1c7c3c487850d020c1c15682bf1cc24c5c6e78d7d0d0638b438f877d2e220dfc1c287ad058635ac6ed8dbd0b163af2161c73f19f64c4c59c42bb85761e1438f873f055e4c5c2a7822d8f121df41d1822106a20d3c1ff822d08750aee00a82af874638ca14ec17502d237a46bd86210b5d02e639f80b884bb1e1c3c285330e7e02941648e611b9e3a0c14e8d731ca2363c283825d12190a7639f9482852f00547344277ab120d3c13d42218e7e09ec11042758e7e4c5a135cdb70b163672060c4072cc609dc33380c104ea09ac615429189d21b8ca3f427584d609d460e428f8bb64c3a0a8c13502a109d60fd8b6a84df11e40ca85692d2509ae17b827684cf02ac058904506ce257ca7393f5033a2202132c2d30c824fd212ac0fb05a20d32127cbc91a3e598c5e48d1f0f6a1d5c12780c10b3a58ea127cb8901fa2f2468f87b507ee1d5c3598ea0849b0db4a96423981ce505403e40dd87be55fc14085f9005203742fb42378ba214c2115cbf519722c641a389408453175c1448b7d2eb1010688780411f223eca056c3dd046e4a8405695e50785088e38e842a842b05f4275409d813a039a0e1cd2f18964c4c5ca4089811232a42f18c0f16b2325c35981c281a303445ac41c394ee329a044cca7181e022465581c325aa244a044c215195a303c04486e31d3610346368361091a2d6210ac6e501131a6438188fd11d2303c0448b588027182c009859d194e325c3a787b501fa40f43548ea082df4ad438d8b8e81ab07cc188816f105a0352000c00128c9083e000883c841b00044fa420380024c0a0f4c00113b9079e00087ee83b300043e141cd80021ff206ac00101a9072e00087f48393000444e41c78002214a0e2c5590f520bc20dcc24f17aa0d2459b408d8e7a02320d8d6a111e106ae35d847d0d79065e1e39390832b243c2358c2c831f0a74a0a418584da17a2067c34329fd03363c980c3819e33840a6406380c6063c0c280c301990616031811d031e09ec526814d0d521ed439f84ad194a304c1aa814308da444c0c2847913f206520c7cb5d170a030e0a6811d0e9e071435480c32a0e063c8218bf080c7018c5ae811d13220dea031c0630185063e08e874f029a0714a838d24818704743a7814d1872304c0e2950701cd018e0a6811d018611b40c7966300c606564968c6e831f04743a7814d038a541c1d483db151a24a20c2cf4515ed060e1a48b4082c3027c81341539a2a457c58b414d9792053206ec0dd01be08e2045c3fd01161e5c0a9414d823a02540a68ba1262635020a8c1b910ce0efa0a6c0951842315c5a086b1029a30bc62b8c39112e314a0a6c14d18ae2d040a88ae702c2060c9128c448307315c61c80c5122623a45a086b1016e0f7c5348c530e2e194a0b0c14d07c21edc62b8b4102a22b9c2b0900482a3304c1a4815107c212543db95a5123a221c21182171ff5054610e894328ed05365a08c570d621d8c48d88d712321f544ea87571cfa07243718359092a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6427940158076003c6fc807f002a38fc32782ab0e7e019a00ac015095a003c03f803b0976024400f8d7500560174729402b803238746fc87890f0a113cb928511005657b41848d911792012a02ec015001e35d400c8e1d007637e401e84bb1c8e01fc777865b012d012e34b871f0e7e064c168814f17fe58346d0402b8f0e1e24227826b2bda54ac0ed81ea803f1a5c390871f0662036a00ac02b00fd003e03f873f159201fc34b803b00321c8438f87250f121e1439184c3099a012c02e80ff012e196c00783012c221b3c4cd80150b32007a007c4c30122003c74b873f00f70214062401f8e7e440a00ac0191af2392c7108eef1cad003e261809101fe0cc42a6807f133a00ec3c387890f0a042ca19801500f604240078a7301b203cc313801f108a066c694401580fe005439f80c700fd042e07f854d00ba130c03f899d0076006438f877d0e7e2f243d78861018a02a420c89991bde358c6fa8dd71bda37ec07a8109061a019415581f50a82071c03dc01900f6361c6c182cb1b0903fe261807f0d2e03ee390871f01b71cfc345931680bb185c261807f0d2e025cb08854b0f0e1c8c764805d0bfd025e13a807e812301fc34b87210e3e05b203fc097095a01fc26b8d7b0076133402580191c4637f405287db111e0a9407f84c31c9a024406d861723d643647378b2b1c160cbc3d08435021206ec1688d9481b7130c26b8e4d099a390422284ad1cda1504248858f1b8e05a4719407f812e00ec39f8e691bf2131403f86ba814b0a942c840978e7e036c0608091007600643c3873f0f0a025c03286c11c4637f415280ff014a042c720810511ee0e3480381590cb6152400c8e230fb61f7498287e92e563b1c7058d95065e1a2408491011cde03cc72c831303da5262052c0191c460a9423c85230a0a37746ca40978e7e1b046bd4091814a02446bd84d72e69024605280970cb60064390871f01f6043c25684c3099a135c3488e4d240639047118331088a0a9407f945d0fb61f8c44788590926419c2a08e591cda02643d080911bd1043e07d80a52e6a38cc00c8e231c720c443c4877d0e7e05ec21e8de90256106c1648b5081f7029401d873f179e37f2052c03b1bf203ec052809700ff12b432d80191cd235d470e8e47099e00f415280ff1c7e01fc22287db111e4c1424985431cd619dc70482492c0d03ee39f80db8d8239a2052ce690e7e13143604097812e044c71c80a51cd215843c387850c4e3a9c6f48d7b007637f401e80fa814b00ec3be8097022635ec6fe803d1c7200647118789014a189c21e8de90836036c07dce4d021e057a06dc0d10c06130c72080c108d2328465140a5822639a204bc77d0e3e025c3d7803b014a15a456084ad0dfe044c0ba40a58efa1c7c04b87af007600643c48785014a0c2453980da814b14143be871f012e1ebc01d87870f121cfc3c280a501f6082c756814b095a1aec0bac0191af6388c6fe8e391cda39bc07f82a5007a0c44100854503d1052e04b803b00321cfc2b886b901ea04246bd8e231bfa38e47368d951cde019401e831104020b4478340fb814a1df438f80970f5e1c8439f87851d62339428880fb01821ae4252841281f71c843be871f012e1ebc05287851d6229cc282803b003212b40898d7b1c4637f46ca82a50f3e3b1a052c505012e00ec00c873f0a7215242ad80c10d7202946bd8e231bfa38e4736803901f60b440328311040224ba04bc7210f0a052c04b80990db1052e2a585d5007600640a5804b022639046bd8e231bfa38e407f82a5062205d408892630c3a15bc256850500fe1f6c3ee87df111e22243f48ec71b2a29cc72c8e6909863934143887720ce44fc0fe81f90e9a47c20bac0190226388c6bd803b1bfa0a9407f8e390296012c3c4877d0e7e37a421e815f02ea1f8c42c939703030b24062417580fe12b4a1040918032388c71c841b06221c943c48e19272e095470882c91b2a0ca474b810901220f320afc1f30032388c18882a501fe3934085807f03d21f8c2a1853b10b239bc72c8e190d9e3842089c73f0d75012e0898d6d0096358a0a5c73f0c06052c26786b8829700ec00c8d7b1c4637f471c8e4d01fe0a9401e810f24c61e8430e84ad158201fc28285230fba36543f48ec6821f35ec01e80191c460a9418887870f121df43c28de903e6043c29d8e592e4a113c2888d952bda057c2d7410f9af6006471180ff041900ee12e803a81b71c843c290d70da500ee103818107c605d40a58697021e12b406d87210e3e1cfc98b869109861cfc98b865b0e3e1c941d0803b1ae9081e0ba813502961a5c08780db00321e1c3c4873f0f0a095c9e6827b062a373c4858329002a3a0c09d80b915b623bc0bd854909c906060ba81350296043c25680db00321cfc0c0837f279a09ec18a8e171ad600dc1648d8b05560cf400a813e830305d40a5810f01b61cfc0c08207262e05a4256865b0075081e1c08d6a83031c7c39283a102ea04d40a5899d0d2e043c390871f03021a4434684c3153d05d60a5873f262e052c08780db003205d42618e1d01b6043c0a58175098635d406d810f095a052c0ba84c3040e08fc32d82ab22e21f6c98282771f36383a13bd12b1c1108fe32d80191aba368c6d48d9f007e08ba103c0190d1250d46d987011b4505d634b80190e421c7c39f84e50d22) (ReplayFast.packedGroup 6 0x20c033811c810708744a086130692236c42e8b4d2e262e1203fc055007632cc073807d1a72030c6a28b9a80ab01545688ae726262c5a031c34915a101560008055023a00ec5e4836700c601fc50e8bcd208a0f8c20594e71a66488c65a801b00625c644e789351e7632da03fcbc900c6020c5f890450002020c5e4805500c62fc4546807f0e7a04741b383e30816539c6999223003600c44e78d3b0e92334a041c07f17920154031808317e64c4c5974083800240041eb821d023a0d9c82294e705821b7c1f1840b084243b48789223028e006c01889cf1a7d01fe5e4806300760d9c0738bbd18260b0436f8c530842051a031c03b00c6039c60980d30e7630e2031c03b0e7a018c65c80d31a79018e39e806301a601c407e4063807601c404440558f2605342068bc900c634f40738b151d361b8c5cd86b300aa0a045f8405584da01542f740639792018c206803b00ce087403f9045045501fe206803b213a175430888e3110e108c140814280cf033458b40638f260534206803b16ba1acc01d8c130e7a41140678bcc80970004176403b8076012c629403b8076594c015405d84e2192a025c03b02a600aa01dc3a52c2a10c434b966300762b9c60280e7188a017402c811c80771cf4b31847d0182585434b8431083200ec68a804b162a01f41ba8d248097598cb0a8697074a0174025811c80bb1954acb8e7d080649bc2ea86e3086e0cdc384404b88fa0304b3184190862585434b873d0076345402588db162e22d442e813b2e264b34643404bacc61e4c23e80c10832585434b873d00761ab4306403b80c6237c601844d11b6342c306402b9a82315c9898ba080331d5c5094015993a018a007c649005e0b141b6824d0546436a000c73f00321b0400c8015001e0004390871f0e7e137426586bb0d2a0e147184019801e006401d804b005639aa025c00109b239840078001099203ea01dc0150002059c39f805c802b1cfc00a803b009601765648e6880975cd401dc0150002020c00a800f1cd60064015ce1d0e0239a200ac015001e000439f803b0096480c015804f821a185ca27404b80021374b9a403b802a000438f8725099250840be817300760e441ce403b802a003c000871f0c860fcc74e8066802b005400780190efa00ec000878702fa05dc0258e6b1c3a37147338de50c62046418985452492079c2c78e46802b003c027803b00021cfc00a84d9098e01fc7344015802a013e000803b021a136c934800100321e1c3c487851d3a021c184804f00ce05f40bb804b1bf2364402e8de480cf1e1400c8789061200043c3877d1c6237c430a8d8902f2376402ec1eb2e6500ee000873f00ba396c01d8067001e000439f84c91c9a01fe901931680bb003c242805d240601fc7358dc51cce39a42c7865f038501fe000817d1c59019e00087870efa1cfc2cf81790c650176000873f1cb600ee26e86c0801f000401d806702fa020c007822d0001003e000803b00ba019c0be83f317921a5c00784c700fd003e34b80010076017413d817102ee019c5e4873f001e4c5c7418dcf012e0244a5a80b90276012a04bc05d0002014413f82590f0a078a048c03b000201740bb87850f1209ec028827f02e21e1c00c863911f2079403383f30e3e1c8434884c10e4605f40818f7b084e137cb5d856680bb00ec000817d00ba019c0008e690107136c72d405d979200ec00080190e7e1a5c0418e1d1bf201fc153837f02ee0e8c02e8b628107019c00084c71cb501fe7048e690e421c7c39f8e470d22056a025c04b0001019e00080190f121e1403f862b00cd01feb98800080cf000401d817d1bf22f2439f80a880bb006471b8e1d08363792025c17d1b5e05c4000403d821a04da01dce2d000200ec26c8e3080771cfc27040158e7e5392007c7870efa4f1a000c001001e006439f805d0cb600ec02580151ace38346ff941322564c143ed8083095a2b1c3608e22802b1cfc025803b00ba196c000800f00321e243c2803d04f6242c12380152826381cb9493050fb6020c2568ac70441012e000800f00ce012a01dc00f0032386c01d8001001e019e00a829f1c0d00ee033937f001e096413f805f006e0174000803b1ae61e143c385370cb6381c71e8105095a08ba033c00f0032386c01ec00f1ae600040078e0700ba1cfc000806700fe00f432d972b260a1f6c1088ac7012101fe0078df680cf019c03f8d63053e37aa03fc2a5030d019e00c8d671bde0a6c6ff405d801e1cfc02e4001801e1cfc000805d8d7600ae98b8e608003003c6b9802b00fe024402e804b001e019c0004091801e1cfc256822080cf019c39f80c5083209ec32d8e631c8a37dc18982a5007a02943ed87e3111e216483382551ca25c946c740018e7e01fc025802b0cb6003c73086770d8212b40008e4480ff00ac007867d1cc101760078d73001e3914015800f00ba019e33b8e6080bb012c32d800f0e421c7c39f868b0d8212b402e80018032504c7318e3d06260004716837f070a38d40fe8dc280bb00643c48785271a0c24b928df71ca200f457d80a48097003c01dc0191c3500ae00c802b001e386a015c6970cb6003c00a87011cc61a2472284b30182138c9c682ab0032504c3c4873f0f0a37dc01e948b1ca25c946c7830905a23cf405440159ae6003e0078d75001e006400a8e1c803f)) (q (ReplayFast.packedGroup 6 0x1edc631808b198200a4009818f1922347c7b3975f06be1034afe86e3147e18fc5fd404b837e1e4c06e8c90806b00d43db804b021e1d5c5fd808b19823d9ca9a95bd040d012e01a802900261edc0458b1f031e324402580c4806b023c01a8b1f18c6347c09d81e512ae34c430f8c90811f023c0df8013011635246318b1f1a96347c09d8d3109a633da047c0130116318c648808f163e352c0de8d1e811f3244009808b18c633040f2806704d24d2442d8863255222ec0eb8d1e811b1ee42e983dd02d1022e0f3808d1566022a046c7b90f2632440468d49011e082c0098b1f031f318c68f8757046902366488f6718c61d5c5d6808d03031b8c885906e828b06046ab413984d2019a01ac145031e324401a8cc1033e0f9c0478d3118c63d9c0d98d1f0c3e249409a88d703de268c09c40c7818e09fa0cfc5cd006a33047b38c63028a063c6488361248e56a40f4877b27124ce44328217076a2a0c16583df17f5063ea378d56828b00d40c08cc0806b067c01a81e51aad00d6105819f07461e4c01a8f9318c615946488d49156613f448a857f0f96511412f82ad1a6240a4808818e806b067c1ee85cd1566080464881a119ce09341198145108a00d2108c2011921067e6318f6704221734491877b267221941108d57175a08cc1ee85cd1566023482986e30dca04d447884bf14aa3ef49f4819f0931088611983dd0f721d5c5d6808d2b7a2a0a108ca871921082e20c82039982015466081e797f6318c0428c910b2a2eb206ecd571a3e182c0478f6701ba33044728925116e233c00995970baa08ec1ee85d11e8503766ab87b71ece106410180dd03cd081e5fd8f670c7d037606e8d568407318c66085d10366080c9a083c084073304a9a8bfa8403318c77295a883fb58ac00941f9833a0b041cf82b70dae05ac3208e7483d31cf449141e797f633043ab83e31ece1eb4371863e83cb2fec6318f6703c62c7c0df8c9106c2239495294751759078e68f8c6302763d9c47288b719ed06065d681811ece10640628ce3257d06060c084191f6a4a3a0c0c887002e347a09ccc630c3e04f409c85770b9a33041b08f67155a06045fd9341296a12fc683818b261e0f04ae29189299617741f2824b08ca080a0dfc1bf28de004a0dfc28117f602146608d3107b23d9c0df87810f6e35243bd89250bae221c45d88cf2836118c0c5821703ca04d467b41bf9ece021466085831a620f647b38923255206fc0af81e30baa514ca0d41e39b561cac23841bf9ece34c40c48d48808f237c47e89232672249445795a92996414c3268047055a0c5c4c2877f2d2e23c40f188310d4606fa0f1c2ad059e18fc28586e325a5076e1eb9321076103fe37085cf01fd071e8e291bf0b4642ba0ddd053164906c61a495f5251d066e6088cb126262d6a00ed34910fa09a400e41938052004a000c001046d061e0008530825b000409641838002273a0bec0012a0105ee0008f2682eb000475d41718002459a0b6c0010cf105a600093f282bf00049f3415b8002226a0a9c001075905460009424829b00044fc414b80023cca0a1c001084904de000891e8257000431e41258002598208ec0012469044e0009132821f0004921410b80020492081c00129b103fe000928681f7000496b40db8002116206cc0012a1d033600094088197000499f40c78002096a061c0010f2102f600087328173039c5768c0b13263132056c6df2002411416084330ec2333204ac4a30a925322044c5cb002501b6078825280ab0004b45402b8b1e473200acc290181004e00980150466004c0158015074a1ef41ee8441066e0054015805518a61cf4b0a869729fd015600080130056025400a96150d2e0e943de840108620f74060805500da02242208acb04de300c0654089802a08cc009406d8ba617c202ac27b149a015400a802b074a004c3de8401086202240368a23020e02f2044c02b002a0e9404a8569224101560158015074a10c400987bd08020f742e980ad134208cc016401580aa32d402a802b002a598c6594015812a03040158055195e00540444095805602e42cb92c900aa02545ae802b0b2e4b2402a967b196e12b40a680130dda3fc45e640b9812a12b40a68055005611f41d38caf196620bc5ae85df126e32da04ac055005611f465a4055812a0154629409580aa2d0404a96412e3223f204ac02b2cc60154066811d0dca31543718b410d560d2420c870b120e221c9b28c050b1a0d5413d8a4d08e5015602a802b012a1a5c354867b01810256015805500264c4c05c8337068e28141348b85165e300c13c80c116f619ec35b809481730154b8c88fd0e15029635080c0812f099c34040959aca2e7a048c3e90abd0156048802b00262fcc02a90d5012a340c6938f87049d015608e8b9d069202445f9873d248e0bec02a4091812e04740098b9d04da3a4c64583d906ce024204bcb9d0f260d1c0a682c9083209b435983550ada00aa048c26d06821cf45e840838fd2072a015cbc9005501fe37186e50361019e0a883ba80272f2401596630025018e23680c080ab338c645403b84e635fa009c07f00aa00ec0318c1315ee31bc033811d179232e4009813b0c3e32ba033c07f00c600ec02a8c6f15ee0164657406380fe018c57381831281018e02a807f01062bc40338b0f00c6305a033c05500fe) (q (ReplayFast.packedGroup 6 0x58643f84630429040e05282150416039c10e80b991be21fc0d240a584160b24079801f053602e414e88e511be23ac43f810302c2248c99c82e70f6e064c1c3818d06461d5c2fb85bb0f560f8c371928f076e0ee415a87190e2a19ac24f80a48207007c10580f3053602e414e89232552175408180e703260634a0d82d482c3058407340b98172237c46d801f2b2e064c6e480e684871bdc1ba836b107502e600f82e7048603cc49192a901710206079829b003e082c49192a90102054c0448297031a5d74a9b40818102082c46f887f01ce0a740b0c21d02c1020600f80f30536082c17385cf0f6e064c07f829d05aa15ec7a385d50eae16ec2fc808107c6157441a40c18962030203bc077018101e603c80c0872b12cc0604391895e03021c6c4b501810e2635980c0870b16842c041ad8b4206b21c0c5a125b506be2d081ae80271704009437f8b86004a1bec5c500250dee2e3801286f313f4009437589fe004a1b8c5b700250db627c801286d717ec00941a7834e004a0d0c1a100250c6e2be8012856f17340094265aeaa099214cc6b708ed099e07c939880db1b740364097a002025a049c09304cd0816baa8204851f1b74322403d89b600f2124c2992e5505ee1ec8248825b0dac0964175ae9228ba0b0d477040d040e10e92b881e70a0400fcf6712120a3c01486df003e0304354844305860db4aca401f803e040c10586df1ece0934147816101e60a6c10382fb053a0f6c0ba817a803f09347b380290646007c7a94161820609347b388df126a0a3c173895702c22ee47af8a17299e17540c1900f0645040e7b3828f02060db46e7959482070b0c36f8f67049a2424456802902061b8c372832328fe13a4183850882070a3c543829b049a3d9c08182b6851f0dc4009824d1ece248c95486df051e1b94191831b28fd0dc6371828f802609347b3828e86db093437186e526560c8a081c05501ce09341a282d481e73d6c1eb824d1ece1b7c07988df02ea24d414e82d502061e621abc5e705a90c6e27485a505a90ade14e82fb040d0a3e3ec82d482f705ec07341a5a6ce081a0cfc19f064600a430c8206833f0b243208cef0d2e3d9c10380a9001504ae491922702560a3c009412b82560c8c81982d482574cac371812a82f7016416a404d8de21d54026412ba3460b52081c3e307d2411414d40f387ae1b7c1608103085e1a045ed8107150e04ac0bd8f410df2103c4cf80f282f710440cf412b82061a0436f83d717b62a1c21782c102564fd40d2817a82570d5c19b802905821b7c3978641147e0c8c00f83e313be13fc36b86e30e0a23f447d921b244e3cec12a410385022a1c18d86df01c609a401482c106ae0f5c6e982b70dc6140432c8eed0182040c557939d014e333c08488f9117204ac339868509c50c6e13480290e5e190451f832307c6239c18d41038dbe038c16082b727ea06943e081030b6a547a1b1c26d05190d6e09d90fe86af0b0c1ab802886b304ec1634357845a0abc13893d7058d0d4e35480c08123024411f434f8e5a3c0a1a6d0e50ee243ea17ec2fd01810cf62bb82d485df5714126424986de24fa0e0cf6707c60d9c1e8877b248e062c412824905de070218dc24d063608bc18c8f4504a9022e5e4808a86732f2468d4035979200d2197cbc91d1500a65e4802881732f2405c407f979201fa196cbc923dd00265e4800886572f24647413f979204fa194cbc90c3509f65e4827c829f2f240a740a197920282191cbc911e102a65e480a886432f2459c431b9792356218ccbc920590c365e4909886172f24840430797925cf2182cbc91a990c0e5e48e8286032f246be42f79792427a178cbc926810bbe5e4977685db2f24b5942eb97924b02174cbc9276d0b9e5e489e485c72f2456242df9792344216dcbc919110b5e5e48d2c85ab2f2462642cf979231c2166cbc919790b1e5e48d00858b2f245f442c3979230d215dcbc915ad0abe5e48b0a854f2f2458e42a397922b8a14ecbc918310a6e5e48c0a852f2f24620428d97922ea2143cbc9176909e65e48bea84ef2f245fc427597922f4a137cbc9180109ae5e48cc284bf2f24684425d9792324a12dcbc91a6d09665e48d5084ab2f24691425397923202128cbc9178d093e5e48c84849b2f24635424997922be211fcbc915e508de5e48b52845f2f24591422d97922dfa115cbc917dd08865e48b96842b2f245e1421197922cd2105cbc915d9081e5e48b4684072f245b1420197922c4a0f7cbc9171507a65e48b0c83cf239449192a5267200720f2c3c72121078e1f98214837f5a3c00940bd86ce02f206ac10101a906f64cb8b10834b0f5c1a8834f07f2067e0d283ce831f02f49fa82b72d920f5c15b82c1025505ee36f830105ce0c1a06cc0d90305058615f87c4821f1f04087414582f6004a06ec5bf0025023e19f825081175ce4576404b88d2030201acc8520a63102014c029009600d4101404b83c62c7a014cd491a62347c01481fb1aad011e20c80c4806b0514014c0291a92022c6318cc11a3e00d40478b1e806b00d40df8c90806b022c01480351a0e347c6318cc114b21f547b38d4900960f7c3ab9053026a0374023818b134612fa06ec78b0f0226142af404b80962c7c0df8210811f188c698404b98c600d468380291a92022c6608bfb27de0582014c04b163e) (ReplayFast.packedGroup 6 0x32449c85711e023b3407a84ef03ea228444f81cb264a0c4446982611e1d00c68ef83951e2d009605f901a80370e241a985ea801f00841b394e7001e1a04012812300b6006a012c00f27b60b041eb93210d0209a4822836729ce438436f8029004200941c1916d2ea207c405e8641262e28140794025801e4f6c16083d72642357c079802526ba05fa012c00f0d0209a49ed836729ce0f5c16090e1208a1b7c014802102520e4c8aa801b00be073c0b5818f0c824c5c502400f85820f5c82286df0042026c00780b5014e2abc19b81c0801f0084007836729ce0b041eb93210dbe038c00d81310252036422d8c7c80370d9ca7382c107ae4c8487086df01c622041cf8c7d03e20362007c36729ce0b041eb93210dbe038c010800f003600c40d380570176037c01240578dbe038c007803106ce539c098801b0306069c822818b07c60b041eb932121c20084057895f015a13dc36b854d0aae015c2e782eb00fe169c46588cf116e24ec53d809f84aa096c04f92cc80af1b7c071818302fa4dcc23f87c10c5e18a40bb86bb1d71003e160802107ae015c00784fb19d9015e1b382c1208a0e0c36f818f1102015c0ed416b81120de4296412b858e04ec15740a9a36603048da400b82d603141268739001604ac073400b8076190439c82150152081c6e7800a82d708541d5819e8287064c14b82d50286007c06241438aee01cc5c74139852e494c014412f9b920a9a070c23f0276093a05bc2eb20e902762e88f67013a02dc98782cc816f0adc2e88f67013a03840978289013202dc1908139261e01f209cc3e9075e040c17740b78ef6221c3c7878b016e107412e824d050e0d042af826e825f3d9c04e8099056e093c068825507d202da070c5d11ece1dec44389090faa1e043ab80e101a203f40f78985251d03862e882b71ece248c954809d0f164ff42749309261e0b3414683051e5102de99a8d611246489c99a8713016d027607087810baa1d5c3d783e31ece174415b878b01321e3c04e812f0bae0b3403e855f01cd04be3c580990f1e0b5416d855f033502763bd886512464ce409785d7059a08e404e82770596491a097c2d5033608ac1a3867e81c3174403f82b6816f1e2c91e82910f3902ae12680e721e60b5204cc02100f500960129750812711bc07040138ba61b8415e82b92e8e0f640d083cd148621041b781a30506004a010c28107b2026402a85d10042547c0d0819d208a07941e286df03f202ac204809327b64d7456d888118fa1d6406c8171070902ae36f8021025e1a02009c1bf00260c6c31a409981560adc0d083d905823e2c0c383cf01320dd416987c08157547c05b828d0156062c05b802900fe0b5c49b934f1eb60c8a087d313051902de014852b031602ac2d484e90dbe02140fc40ab8156043c1ec86df0582539c1e7835f07c6099417780f304d609a48ad867e815702dc087819903420b0432086df040a4fd436c80ab004a3dec340410f805202dc191863b05c61a6c08788fd11d20c64328410f858205ec36f87030e161b8c19b816b0ebd02de16086df016e174c0a695c90f82050c0ba4097831a475a033c029262e019c18186ab051a0884adb81fb050d019e062813906020c0c6e7802902de04ec1868067065e11bc0708269012d019e0628067021d04e606283031b9e00a41b080a1036e5d7cad481390619019e06283031b9e061418080a1036e019c13495a8836f00a439c832f2b5223942378271116e4a5411041858f2e4c5a01dc18501fe00ea0c2c029262e00ec0db832300e617d40c241b7864618ec039822d036e064c0f785790bd906de39c83231ea60a1a01dc323007601cc01483230c764c5c0548aab036e23a447e8d7f2ba608520dbc02904224c8c103403b805201cc3718e7d0dca00ec126418580aa053e7b380a4827f472406091d4807700ec13740bf9d22030480e409f849a04ec1174073813e1efc1208ffb0b3201cc05f81b703d204d41d18f4f2b6a2bf4a3688f908cd02fe3df82411e9e027c3df82411ff616640c2813f074609040db81352b6a02fca368ffc827f06dc04f8073027e06140a7820b0b2a08fa0c2c73b013e01cc0db80a5030a1cec472418582764a9404f8073036e09043df81850117022c0144185a6923d3c11f409f836e08247b3823b013e061407f83590149061610481b7027e053c1c48f67019d027e11d81b7041204fc12087bf04b2053c04f8185052e0b54025850e830b04ec0c2884b254a3d3cb5a824e84b308247b381b707b604fc1c494ff066e280211dc1b7041207a4100857704760964157423b841206dc105813f01fe3d4411d41d983b21f9a12cc04b231108ee11f8595029d04fe09f82ba836f04d4a3c87bf0ba208ec1ee83a30059069614b827904da07ba016c4410186041c17c802c831b47742d190b481c31ce40704103805209c400f80a88173152ca2d407f85d209642eb825a8013029410a9535014a08541a3807f0012040c16c82ad0586082c1f180b9042e16ec12683e905360d9c1e587830f1e18c414b85990096573a05cc0a50172085203fc103014a08540c680a5042a0d1c0d2820b049a1dec443863f0dba01fc15682d9036e118a0d2c103014a08540d281930c7e093437186e506460de400241a5852e029410a8103031a09341ab8288831b1edc3ab95770c7d)))) (q (q (ReplayFast.packedGroup 6 0x3048e7400981da4b2a000c00f052e3d9c00482d50aee23940058001116e01cc2c38aff01b100060078001049a0b5414b81fb01cd002e00b800f1ece237c47e8215040e0d0c1c4870a8003005c00782971ece002400087b900160a6c1ea809905aa082c01180e704520082005c00b0051005e007801f001e002400081531ece174c040400f801e005c0534021811205a200bc0850011003e39e8361002e1dec4328373001e00240398338802f005c39e800f124a22ec1b08035004207ecbaf8200806b003c04f402183d2016416f40178e7a442cacb8008801f002401d8017001e040cad4400f806a04d4004800f00aa008403e825d049e0b6c1958233296a094c30688db116a03c200bc00f001201540f7828d002e0a1a01ac00f004205bc01a400f8132003c023826f050e165412e4047801201cc05f81ef051a005e0fd8220801f3d9c1944009814203140238009002e003c36f808d045e0bc40484047802e023400480010a0a1e4c023873d0ef6221c02682a3068e54d4231807b0e7a1dec432934900cd0136140808d002e002439e877b10ca022c026408d801201c4023c047011a09a404980010fae0692049c08d008e003c0d2408d8126011c004801703d21cf40468255001e09e43bd867f01a63b2c443885107da088c211408d8e7a0a0413c877b0856221c428904f0845011e00b800903d2093c0238255011a024e1a481ee811b1cf433f928d07c603f42dd80b70325002614b801704160a7439d80170012175404d808d05aa15dc0499291002e1cec0528160811b1cec052821500121754948887f011a118c0da82890285026ebac82d48127087407381b52ba2064a047c0630191011e068801703d23d9c1588296802f011c000808f04aa097c00b826f013209741268595050d005e17b800f04ba0934829813504d60f7c04e8017110e108c10b81eb01360a2c014408f8142024c04c804700023d9c05580ad04a209e410a827d06c2005c33f9389256a56a44438871067e04f4b749415011e099c14540ad8132011c00080ad014e007a056c0470002027400f83df01420fa41e040ab8142024c04c8047000202741618253058a0fa41ef81870f8202ac10b8fd710fe4a3c11640ab87d21e9cb0f818b026a50fa049c09901260a7405d82ce812702640558047068e19fc1f482ed04a600a419680928157026414d8297160e221c00b408f84ea023c68982fb1061011e06280471ece02ac0f3801e815700a404c80ac808f026402380ae814f029c014406783e62424426842b24660b7409e831701f2028c1fa88730fcd011e08d80ab053a011c1ef815f1ece081c0338f2881573d9c0f380c4811b039c7b3820b043a02aa03dc26d057501369a480e106ed00ee04680008047013401d400181de03d407981e9000201ec7b3892326722394952875700461ee498784870baa1ebc1f185e481e703cc07a80f71ece239445b80f081ef0b1c095975881eb0d9401140f385aa02fc1104023804603bc11680bfa62600a2011c02300023d9c05f818905bd02fe079807b1ece00040778361256a24243ea8757005256fc05f877f0f161e3436f898507820c2a079c0d100f63d9c47292a501de4d2401480bf04e61b7c13a40239ece239445b802301a2066c078c2f50051008e03d80ef06c23d9c3bd888712464ce447292a501e6008ca0a80f1256a4d2404795351296092c9d1881681e33d9c9c4802381e200047b3802281e701ec077800101e23d9c49193390c9a008e24383e30002182c7b3892511ae24243ea8757043a106c097802281e300047b3892511ae372404e800100f603bc1b08f6712464ce448487d5115a1d5c95a813501e2062c32683e30f661b8c383841b090d03c61bf84e90a16026c4d181e081df0b0c14b833d02710366183802881930d4c51c40018002039c08780288003032436f87b7032600043aa86f102421904aed9309069e33d409240018f6e0324000814f00f60d84191819301b2123401440d986c208843a6857b2b7200a2064c0c501de036406440ef81ce0366adb803a808f011c14e40c984ee0d8cad4807a81771654101407b817601ec05d82530536094411b826d00520c0493e846f049d02fe23789892b964c3419140bb850202be01480ad8536029e9898236812b242c12b835c80ff49e402f852c80d711e41d3966326b6327c2e980890a3e146429486e10d024c240d7823d012d015e8e890b10b46472a018c031249e0042018c4790a221a5c1fb9617000900461d396632c2a004478e805723a6030401891c70ad21414291941f232e01ac9ad912480d73f3478e82a505a215d202bd6430f021dfc1d3966300be477a008c3a7002200c478b96430f021dfc1d3838d2382473493c84792dae14ca008d6430f021dfcb3183a7252e58549e5945900ae017c78991d1002203c42a691d5289a1c048c640118ad20e348de8511239614f42918fc501ee00e4282902f26c243948c681f5055608340088edf067643e4068405f812a15a202bd6630ad214141d39297279651644ce80ef07220e547888f1b0a46144473f8f1500ae01ac0e1805f0b1e44fc75488a502ba058c3f88e9110023b32035c65f0cc63c7c00683310dfd017e0e185e71541015e2b485111e2a3c6c3a986410cb6112c2a0806b090a15a428293cb0d221a2c14282950a9a) (q (ReplayFast.packedGroup 6 0x34034800523b64d6c7bd827b23824a1416491cd002a11140b381731d3a05e40289069203e3f24874827f0232012475a824703b100e6834816321d1006e002801b00020fcc008867d00574d6c00a401b80020fcc35e8010800b000489091db0b3600145fb801b00562cfc5c98273165900ae715910b000238ac8ee85df00261d3c3da92970f561a5cb0b401b802e4484002801b1e2e0a949d7401b8002005c8ed859b02ce05cc74e817920d2407c8748119043e011c00d84d50072047c020842724f200ac8ee4041a3823f248eb8a27032217ccb07401ba7c20f0c0298c9f2ec21e344609002800b44848ed82c9009a46440028fc90036010478b401b854a0152002ce9d1e2e056415287db00724c1402b865b00360014124800c800b19dc33e801529f6001200dc00123b6166c94b801b23bd015e35e86af23bd013600b804d1f923a74083805703ee4d640064057802e00048ed859b27a208640048325064e46e4009404d80020b2489091db009a3c5c02a82a903ee477c006876b0d7a19f433b801508f201ac37080c305c25b1202ac0390a0a3b7a026d1db0083059c0b9817920d2521c80f403599be000200ec00105fa1a5c3b8834d17ca03048714013971a2e6400b8b49002604ec5b28f9f0c3e04cc45e8b5504d2221c1b38f2d0449004e5cc8ad90aee00045d78b8f2312494c09a845f00c62e042ce802d002e2d945a4873d0ef621c447292a5124a233c45d801d07be272c0eb8bd712f62d541f18013264100b600b827b044a06e41aa9116805300a4000801701a2598c07e821d0c264b5446d4029802e00040688b3d2cc603f410e9477110e051c61e4019acc6000200bc001074a005c0d58028802f00047a68019006a1cf400b802d0082023c5c696ed170501060008017008208245c8975901f900b601a802d002e2b545c4813b2eb22e4a00bc0011e9a00640168085002e015402b8059164201340339121000200d439e87bd04f60f6c55f406780e600d40ee80fc80b34c4c01a4057800201547a68085002e0004ae1802d2242408c093405580023d34042801704d2015400095c31e9a00b49648127126605cc71d81f7002a19f40064055806a09c40428019005a01cc590804d00aa04ec07e805919050156016803504e201cc026801916421cf4b768b1a809b06f401a404180e600b45358034802f0004964804102f2005c31381110ae215a42a6828e802f000496480410c4e044401692630ae215a49e585490a8e17c428f8089035a005a020c001041200042b4804d0a3e148c9e596150be201549b08437005a327cbb081a9253a010202ac001005a15a4026851f0be201b2020c69708be00b464f97612ee22af47fe804115c228e456f404d80020134b0a810d0ae215a400386bc809b00042b48055199631d41ed86e1009a268202ac001003200b401a87bd131610dc13d83e300aa00ec1128bf709123d5c08f807117050156823912d00bd01369e58569005a144c044912d035a0d2c00b404b802e0dfa01dd11f223a030477040198002006494b869700021d3c01a873d00750066000802d0096598c01a80fd003201f402a804d1636018c496404b8002015401a9663003201f41b080fd02765c4c43188bb0b0a15dc0258f4d00ae12340e140578002598c695404b8002598c00c807d0002598c07e874f006a1ef411a833508be018c0258d050dba05ac1bc80890043090c01040558002598c00c807d006a00b407e8ad302765c4c43188bb0b0a15dc5c8402d846600b201cc479020a4702016c07b009a00e42b4802d00730824000402d80020f743de844100f600b4179804d24be06cc964841900ae3c5c8748fc90072251c02a906880af000402683dd0f7a1104016925f1e2e01dc03c806500f60bcc7e490e908760c940d98057002a470493c8029144e475cb0091a10146111c00691e10fce0c7429f88890392045427681ed23ba1554a2d405780f6013423c405582ba10c49c8402d8002021c026807b010201542b483dd0f7a11041a884b908760c9404582f9016200b402b81d503be05fc046815500020e2cb0a8015003e019a046c47b08a611440a8408b8002021c026807b01020f743de84410876022c04682e52146074423c800107ba1ef4220808105ca015c043804d00f601542b48351097210ec19280152c2a019c8d0949c811b02041ee942c811707ac0f0817f032e16ca043c00107ba1ef4220808106a2013421d92c902e63a74043804703d6217c1e385b2810300043de83dd0876110419292dd0002013403d847907ba1ef42208c7308764bbc01a8015238249e40828a270be64482033c01500ce534c04b407b91620002033d421086a005202bc0010f7a0512023ce9d2d4900d6000847d000208241d4803508f2011c2b491c0808f00d40ca9212806b0004458804d07ee019c023805707ee2f045a28035019d015e0238c4918ca03fc07380571eae3d2c1a240678002598c1d492970d2e039c3a7803a80af312457580591811011e000847d008d013623e8000808f000439c83a90412039c1a9808f186e011c94b95c3188628a461f4047800230dc96487692dda310c01dc1812b2900d61a98389168900a6b0a8000804727140004021a9a215a200bc017038d007e000875101b60e140b6401799ae030402b400f8c0e0372005cf192386) (ReplayFast.packedGroup 6 0x2d4292802d0096052c7734001805e002c03b807b0022002400d800f0ce219f400089331c7600b400a805b014e00ec035805c8003002c03b807b002200bc007867d02fe0004012800526b6029c022400f801601dc002800f001a0a7c05385690ae258840848f7b26b6183c02a400f801a0a7c056962126b6462c06080050a924632000c00b00ee01e40078539015a0014017800b00ee01ec008867d0cee0e3c0aa815700f20194026856916be1414000813f008207cc18f81cd039622943f4880100e201bc18a802a801f00bc005807700f6004433e8677071e055c0328607000a15a42b885050212000409f804100e23cfc0f9831f01062002004c07b001601dc008804d001200142b485fd2796053402c40098016003c004815d005e01dc03d80110366006c04e84050cfa0474897801f003a0054020803b2796029ca2c8031006a228c8c6401f8016003c004815d00ee01ec008802f013a19dc71d84b708f1003e017800b00ee01ec008801b02c6089c118800f013a1014b7a812d0cfa0a540438089002a498c2b489ef0ba603741c0804a801f019c113800b00ee01ec008804d029a017c02c4009801601dc03d8011005e006c0bf815500120e2c007804f0ad2005400f813703fa02fa027c00f00f605fc004838f00160e2cabe815502ae00bc03b8011009a52d40a6827b00b202fc030833301d2056a007c00b005e01dc044400980f605fc0aa8157001601dc008804d001207840079703193211e428d84f106fa0534291804e801f002c03b807b000a15a45398b5f0ba602cc29380570095002603d817f02aa055c017800b00ee0044026801b00fe07540e980c302ca003c2b4801524f219f433789ad29ba0e0406e800914921fe4302400f801601dc017807b002201fc0ea804d03a6030c0b2817f2afa05540ab9647029a149c28e836907020054250831b001d01fe03d802f001601dc03f80898002001203fc067001605fcabe815502ae01dc008804d0ba652d41e1814d04f61e341c080610a6a0db41b4407b801601dc0178005021a15a4003857080eb026c05083250139010e00d800b1ef6078a001d0170006010c804405d80ba00ea038cfc301823f12037c50500ea03047e191010a4a149c8df804b018644fc0e99154809f08f4027406d803627fc7398397017a044a035c0c1054a463202ecf11054a462a027c04f28da0e042e980dc805f002c03b802f0022002c03b86bc805f002c03b801b02ce05e474e817308b601741b38609010e0e741cd92c329de55ccb6195e1005e00cc1c281fd00ce3ffc086917b007e07c41e84067801601dc00b405d8016059c03b805d014a017e2fe800480bb002c03b808d017e01742b8800b00ee3a74bb285890d7a031202ec00b00ee023405f856b0009013e04b837a807b013c01e808a804315a404480710dba0de40104057a75201fa02ad18d0182462a029c6bd0101014610e835a80732cfc5a28577007101060548f0e806b03048c591c50a820352018cea91e363c04789841b0b1e0102016c10b0291002e01a800a8057086c8c640178ad20012005c091005601ac03d805300ae1dfc3c08783005a464c00293cb0ad23cbc02f94590016478c29180310026005c9ad830880635a0c9c68ef4805b00ac03d8057014e0012015c02b23c6476c0488a4900125d2ca2c843504260292015c02b005a070c04880550baa00c407380671a8e353c02e96bd10fe4a3a018c5df18d24c4c6aa402d812200ac0e180550132333c8c9802d00a2003415080312d06479426d800480ab004c2ef8ba680a305049154031ad064f2497c402b8062479401580910132464c02a802d012a02bc036805100de005e05d85df002d01be006809105920ad48c08ead0a9a0012028c09101c6015404c968325f2014422e827f018e09ec440806e815f01b404880e300aa026400980af2d064be4028845d110209fc063806f857e3354a6e402d8baa02443bf878b0dbe1b14029802d01761ca42f380dc80ab0244ab986750662006c13181170efe014a015d1e700aa01bc372802b0efe0252015c0910056025600d805280571e0cab9802d005655b404a4055a3ce00c48f285d50122006c029877f0f06033c255805500663decb61802b237600b2067c54923b5015604884a90956132c7bd96ad0dca004a018c6970036015200bc0171661000601880008023004400040c9802e087a062cab9000102fe00b8ef88177005c87740b785320002058c017048902be00b81b8815b005c8b640aba2120002053c017283d02963438000814730940004027804e0002050c0171abd027e00b8b28813b5da4000409b802e3bca04cc0171ce9024ead7800081234994000408d802e5ac2045d1770001021e98a8000810b42740004081a52e000203ece9b000101ee936800080ef167400040738b360002038c7b5000101b63b2800080d71d440004067802e32ea031c01716c1016600b841680af1adc00040558ef20002029c777000101363b58000805300a45674047874e0002020c017033500fe3c692b28073018c8c4402b802e3b1200dc7530001001600080050b3a476a002c00500564732002c0170002006c00680050082037c29c85552792477478b8011254e470401f8039041e45b48c84039a3b607fc0fa80388057001402080df2792121401540418036))) (q (ReplayFast.packedGroup 4 0xc0118004800700cc00080810d2e000c17f82b3077a24ca009c0130002006400e80150046004400f838f0e85007e0008019002a15a420683e301021a5c00f8025007600845fb809f01d6085c1f7817f026a06c45939635037500860008019004215a2012c00104f600863709308803f000420a80150a8e0064049945b004100760008011081a002c0408019007a059c74e80750026010c00e803f0e861b6c1598e96803b006400b401380a60002008c00b0002020400d807d23420044009801502ce027420280fb0155004e000808500324f2c05c802080230004007c6f100f9002600080812096116a000c00100e6002a000c00b001201dc00080130052023c01c8b9315aa018c0288ba48003002c03b8009000202c40024001805e002c03b807b00220004766800f0cfa00749ad8005219e029c15290dc8003002c03b807b00220134004801b0002007c006845d00d20014053856927965164b108f010a0a3c6c7bd827b26b635c4080830f03ea50441648f111d223c4c0248541125e39fc29280cc803f001403d800b00ee004401786771e3e19f47898543225e19c41498009014e15a49e594591e02141478d8101062607d40e587e9003e3b8418a827b04fe39fc1648037125d007e282800b00ee0044026801b01923b1c73f852314e6) (q (ReplayFast.packedGroup 3 0x3c000800300a6001400d9761000e00241c580cb250a1d0a004c001010219d41c7807c800f000cbb080010102001c03e8675072d001e00080530126000c002800b2926000400c840d082a0024029801b038a516c0928371004d001600184790002001c02940038032000c06b80e50ae20012001c0110002004c0518081016e128474f92790032000c8bd80168007000400880810026028c05b84a108ae19bc0a88e9f001a000c09a91a1011649e400c817f24c614bc00b400d82120012001c0010026028c04080b7002219f422b866f02a249e4001806d0765000e00080130146020405b80111ef60fdc33e800d0032) (ReplayFast.packedGroup 0 0x8e002c03b800100a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36131 : (runProg 6 (evenMask 217) (s36131,get4 s36131 0) p36131).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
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
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h44 h46 h54 h56 h61 h64 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36131 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3415,Z7061,(R u1 Z4 1)⟩,⟨(R u7 Z725 7),(R Z4398 u114 114),Z7817,(R u7 Z725 7)⟩,⟨(R u91 Z1585 91),Z5312,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2449 u107 107),(R Z6409 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R Z165 u12 12),Z3616,(R Z7289 u44 44),(R Z165 u12 12)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4603 u107 107),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5540,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2652,Z6725,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3829,(R Z7483 u44 44),(R u7 Z342 7)⟩,⟨Z1124,Z4994,Z1124,Z1124⟩,⟨(R u117 Z1914 117),(R Z5715 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 Z2885 56),(R Z6829 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4135 u84 84),(R (R Z7648 u28 28) u44 44),(R u76 Z594 76)⟩,⟨(R u91 Z1373 91),(R Z5147 u84 84),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6038,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3202 126),Z6929,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7135 u28 28),(R u65 Z24 65)⟩,⟨(R Z779 u12 12),Z4443,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5355 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2491,Z6522,Z2491,Z2491⟩⟩,⟨⟨Z268,Z3665,(R Z7333 u28 28),Z268⟩,⟨Z977,Z4655,Z977,Z977⟩,⟨Z1803,(R Z5598 u106 106),Z1803,Z1803⟩,⟨(R u56 Z2672 56),Z6749,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u1 Z402 1),Z3868,(R (R Z7526 u28 28) u40 40),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R Z5046 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1962,(R (R Z5778 u106 106) u114 114),Z1962,Z1962⟩,⟨(R u121 Z2951 121),Z6850,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z635,(R Z4171 u84 84),Z7709,Z635⟩,⟨(R u91 Z1393 91),(R Z5170 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2295,Z6122,Z2295,Z2295⟩,⟨Z3246,Z6968,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,Z7181,(R u1 Z40 1)⟩,⟨(R u76 Z803 76),(R Z4490 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1658,(R (R Z5380 u90 90) u106 106),Z1658,Z1658⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6622,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z298,Z3718,(R Z7379 u44 44),Z298⟩,⟨(R u117 Z1058 117),Z4730,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1848,(R Z5641 u114 114),Z1848,Z1848⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6775 u44 44),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z462 u12 12),(R Z3903 u84 84),Z7587,(R Z462 u12 12)⟩,⟨Z1193,(R (R Z5080 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u7 Z1995 7),(R Z5826 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4262 u90 90),(R (R Z7743 u28 28) u40 40),(R (R Z677 u30 30) u46 46)⟩,⟨Z1479,(R (R Z5202 u90 90) u114 114),Z1479,Z1479⟩,⟨(R Z2344 u125 125),(R Z6213 u40 40),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R Z3315 u120 120),Z6990,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨Z87,Z3568,(R Z7244 u44 44),Z87⟩,⟨(R u65 Z851 65),(R (R Z4555 u106 106) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1713,(R Z5402 u90 90),Z1713,Z1713⟩,⟨Z2620,(R Z6682 u40 40),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z324 71),Z3763,(R Z7440 u44 44),(R u71 Z324 71)⟩,⟨Z1104,(R Z4931 u114 114),Z1104,Z1104⟩,⟨Z1866,(R Z5673 u107 107),Z1866,Z1866⟩,⟨(R u126 Z2818 126),(R Z6796 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z578 76),(R Z4083 u106 106),(R Z7613 u40 40),(R u76 Z578 76)⟩,⟨(R u57 Z1242 57),(R (R Z5121 u84 84) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2067,Z5970,Z2067,Z2067⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6905,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z699,(R Z4306 u90 90),(R (R Z7762 u28 28) u40 40),Z699⟩,⟨(R Z1547 u90 90),(R Z5252 u114 114),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2409,Z6325,Z2409,Z2409⟩,⟨Z3355,Z7019,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3427,(R Z7085 u28 28),(R u1 Z12 1)⟩,⟨(R u71 Z740 71),Z4415,(R Z7827 u44 44),(R u71 Z740 71)⟩,⟨(R u91 Z1590 91),(R (R Z5334 u90 90) u114 114),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2453 u107 107),(R Z6434 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨Z194,Z3620,Z7299,Z194⟩,⟨Z940,(R Z4619 u107 107),Z940,Z940⟩,⟨Z1771,(R Z5557 u107 107),Z1771,Z1771⟩,⟨Z2658,Z6731,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z364 71),Z3833,(R Z7496 u40 40),(R u71 Z364 71)⟩,⟨Z1128,Z5000,Z1128,Z1128⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5752,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),Z6833,(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4142 u84 84),(R Z7668 u40 40),(R u76 Z598 76)⟩,⟨(R u91 Z1378 91),(R (R (R Z5151 u84 84) u106 106) u114 114),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z6062 u28 28),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3206 126),Z6938,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3470,(R Z7148 u44 44),(R u65 Z28 65)⟩,⟨Z787,Z4451,Z787,Z787⟩,⟨Z1641,(R Z5361 u90 90),Z1641,Z1641⟩,⟨Z2499,(R Z6542 u28 28),Z2499,Z2499⟩⟩,⟨⟨Z286,Z3672,Z7347,Z286⟩,⟨Z986,Z4671,Z986,Z986⟩,⟨(R Z1816 u107 107),(R Z5612 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2678 56),(R Z6754 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R Z7547 u40 40),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5060 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1968,(R Z5794 u107 107),Z1968,Z1968⟩,⟨(R u121 Z2956 121),Z6860,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z646,(R Z4186 u84 84),Z7717,Z646⟩,⟨(R u76 Z1439 76),(R Z5176 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6138,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3257,Z6975,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,Z7200,(R u1 Z44 1)⟩,⟨(R u1 Z814 1),Z4508,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1669 1),(R (R (R Z5384 u90 90) u107 107) u114 114),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6641,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3735,(R (R Z7388 u40 40) u44 44),(R u7 Z306 7)⟩,⟨Z1076,(R (R Z4905 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1853,Z5655,Z1853,Z1853⟩,⟨(R u117 Z2755 117),Z6781,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z3939 u107 107),(R Z7591 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R u56 Z1200 56),(R (R Z5087 u84 84) u90 90),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u71 Z2010 71),(R Z5841 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3029 57),Z6889,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z681,(R Z4271 u90 90),(R Z7747 u28 28),Z681⟩,⟨Z1490,Z5235,Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z6246,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,(R (R Z6996 u28 28) u40 40),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3591,(R (R Z7252 u28 28) u40 40),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R Z4571 u106 106),Z864,Z864⟩,⟨Z1723,(R Z5411 u90 90),Z1723,Z1723⟩,⟨Z2632,(R Z6694 u44 44),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z3776,(R (R Z7448 u28 28) u40 40),(R u71 Z328 71)⟩,⟨Z1108,(R Z4945 u90 90),Z1108,Z1108⟩,⟨Z1871,Z5680,Z1871,Z1871⟩,⟨(R u56 Z2833 56),Z6807,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u76 Z582 76),Z4095,(R Z7625 u40 40),(R u76 Z582 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5128 u84 84) u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2077 u120 120),(R Z5990 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3105,Z6915,Z3105,Z3105⟩⟩,⟨⟨Z703,(R Z4311 u90 90),(R Z7768 u28 28),Z703⟩,⟨Z1557,Z5266,Z1557,Z1557⟩,⟨Z2415,Z6342,Z2415,Z2415⟩,⟨Z3373,Z7024,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R Z7102 u40 40),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),Z4427,(R Z7837 u44 44),(R u71 Z748 71)⟩,⟨Z1595,(R (R Z5343 u90 90) u107 107),Z1595,Z1595⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6486,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3644,Z7313,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u91 Z954 91),Z4631,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1787,(R Z5575 u114 114),Z1787,Z1787⟩,⟨Z2663,(R Z6738 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z369 71),Z3858,(R Z7512 u28 28),(R u71 Z369 71)⟩,⟨(R u7 Z1137 7),(R (R Z5023 u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1951,(R (R Z5759 u106 106) u107 107),Z1951,Z1951⟩,⟨(R u57 Z2939 57),(R Z6840 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z620,(R Z4160 u84 84),(R (R Z7692 u28 28) u40 40),Z620⟩,⟨(R u91 Z1385 91),(R (R Z5158 u84 84) u107 107),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2210 u44 44),(R Z6086 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6949 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7154 u44 44),(R u65 Z32 65)⟩,⟨(R u76 Z795 76),Z4467,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1649,(R Z5366 u90 90),Z1649,Z1649⟩,⟨Z2503,(R (R Z6554 u28 28) u44 44),Z2503,Z2503⟩⟩,⟨⟨Z290,Z3679,(R Z7355 u28 28),Z290⟩,⟨Z1025,(R Z4687 u114 114),Z1025,Z1025⟩,⟨Z1822,(R (R Z5619 u107 107) u114 114),Z1822,Z1822⟩,⟨(R u56 Z2684 56),(R Z6759 u40 40),(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R Z7559 u40 40),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R Z5066 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1973,(R (R Z5805 u107 107) u114 114),Z1973,Z1973⟩,⟨(R u121 Z2963 121),Z6867,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z651,Z4203,Z7732,Z651⟩,⟨Z1461,(R Z5185 u84 84),Z1461,Z1461⟩,⟨Z2325,Z6162,Z2325,Z2325⟩,⟨(R Z3261 u125 125),Z6981,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3534,(R Z7217 u28 28),(R u65 Z64 65)⟩,⟨(R u1 Z825 1),Z4523,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R Z5390 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2581 u54 54),(R Z6654 u40 40),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u7 Z315 7),Z3741,Z7404,(R u7 Z315 7)⟩,⟨Z1088,(R Z4913 u84 84),Z1088,Z1088⟩,⟨Z1857,Z5662,Z1857,Z1857⟩,⟨(R u117 Z2764 117),Z6785,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R Z4059 u90 90),(R Z7595 u28 28),(R (R Z518 u12 12) u27 27)⟩,⟨Z1222,(R (R Z5109 u84 84) u114 114),Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z5852,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z6893,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z685,(R (R Z4279 u90 90) u107 107),(R Z7751 u28 28),Z685⟩,⟨(R Z1498 u125 125),(R Z5241 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2390 126),(R Z6273 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3326,Z7003,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,Z7270,(R u71 (R u65 Z126 65) 71)⟩,⟨Z879,(R Z4587 u106 106),Z879,Z879⟩,⟨Z1734,Z5519,Z1734,Z1734⟩,⟨Z2643,Z6713,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z332 71),Z3783,(R Z7463 u40 40),(R u71 Z332 71)⟩,⟨Z1113,Z4971,Z1113,Z1113⟩,⟨(R Z1895 u53 53),(R Z5687 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2862 117),Z6811,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u76 Z586 76),Z4115,Z7630,(R u76 Z586 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5132 u84 84) u114 114),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2081 u120 120),Z6006,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3117,Z6921,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z710 7),Z4375,(R (R Z7787 u40 40) u44 44),(R u7 Z710 7)⟩,⟨(R Z1574 u27 27),Z5285,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2429,(R Z6362 u28 28),Z2429,Z2429⟩,⟨Z3380,(R Z7031 u44 44),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3449,Z7121,(R u65 Z20 65)⟩,⟨Z762,(R Z4435 u107 107),(R Z7848 u40 40),Z762⟩,⟨Z1606,(R Z5350 u90 90),Z1606,Z1606⟩,⟨Z2487,Z6502,Z2487,Z2487⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3651,Z7325,(R u71 (R u65 Z233 65) 71)⟩,⟨Z971,Z4647,Z971,Z971⟩,⟨Z1791,(R Z5589 u107 107),Z1791,Z1791⟩,⟨(R u56 Z2667 56),(R Z6744 u44 44),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u1 Z389 1),Z3862,Z7519,(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z5034,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,(R (R Z5768 u106 106) u114 114),Z1955,Z1955⟩,⟨(R u57 Z2946 57),(R (R Z6844 u28 28) u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z628,(R (R Z4166 u84 84) u114 114),(R Z7696 u28 28),Z628⟩,⟨(R u91 Z1389 91),(R (R Z5164 u84 84) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u76 Z2286 76),Z6102,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6963,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,(R (R Z7163 u40 40) u44 44),(R u1 Z36 1)⟩,⟨Z799,(R Z4474 u106 106),Z799,Z799⟩,⟨Z1654,(R (R Z5374 u90 90) u106 106),Z1654,Z1654⟩,⟨Z2507,Z6594,Z2507,Z2507⟩⟩,⟨⟨Z294,Z3712,Z7370,Z294⟩,⟨Z1051,Z4702,Z1051,Z1051⟩,⟨(R (R Z1843 u40 40) u44 44),Z5630,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6764,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z450,Z3884,(R Z7578 u28 28),Z450⟩,⟨Z1183,(R (R Z5075 u84 84) u90 90),Z1183,Z1183⟩,⟨Z1977,(R Z5817 u114 114),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6878 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z657,Z4235,(R (R Z7736 u28 28) u40 40),Z657⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5196 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2334,Z6182,Z2334,Z2334⟩,⟨(R u126 Z3294 126),Z6986,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3550,Z7240,(R u65 Z68 65)⟩,⟨(R u65 Z843 65),Z4535,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5396 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2586 u54 54),Z6666,(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨(R u71 Z319 71),Z3758,Z7420,(R u71 Z319 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4920 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1862,(R (R Z5666 u106 106) u114 114),Z1862,Z1862⟩,⟨(R (R u117 Z2770 117) u125 125),Z6790,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u91 Z531 91),Z4075,(R Z7607 u40 40),(R u91 Z531 91)⟩,⟨(R Z1232 u120 120),(R (R Z5117 u84 84) u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2023 71),Z5868,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6897 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z692,(R Z4288 u90 90),(R (R Z7755 u28 28) u44 44),Z692⟩,⟨(R u126 Z1536 126),(R Z5248 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2403,(R Z6310 u28 28),Z2403,Z2403⟩,⟨Z3341,Z7014,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z160,Z3611,(R (R Z7283 u40 40) u44 44),Z160⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4595 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5524,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2647,Z6718,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z336 7),Z3824,(R Z7469 u40 40),(R u7 Z336 7)⟩,⟨Z1118,Z4989,Z1118,Z1118⟩,⟨Z1902,(R Z5696 u114 114),Z1902,Z1902⟩,⟨(R u117 Z2866 117),Z6816,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4123 u84 84),Z7637,(R u76 Z590 76)⟩,⟨(R u91 Z1368 91),(R (R Z5138 u84 84) u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2089 57),Z6018,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3121,Z6925,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z719 7),(R Z4386 u107 107),(R (R Z7808 u40 40) u44 44),(R u7 Z719 7)⟩,⟨Z1581,Z5296,Z1581,Z1581⟩,⟨Z2437,(R Z6386 u44 44),Z2437,Z2437⟩,⟨Z3386,Z7046,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,(R Z7072 u28 28),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),(R Z4399 u114 114),(R (R Z7823 u40 40) u44 44),(R u71 Z733 71)⟩,⟨(R u91 Z1586 91),(R Z5328 u90 90),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2450 u107 107),(R Z6410 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R Z166 u12 12),Z3617,Z7290,(R Z166 u12 12)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4614 u107 107),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1764 u106 106) u114 114),(R (R Z5545 u106 106) u114 114),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2655,(R Z6727 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z361 71),Z3830,Z7490,(R u71 Z361 71)⟩,⟨Z1125,Z4995,Z1125,Z1125⟩,⟨Z1919,(R Z5726 u114 114),Z1919,Z1919⟩,⟨(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),Z6830,(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4136 u84 84),(R Z7649 u28 28),(R u76 Z595 76)⟩,⟨(R u91 Z1374 91),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6046,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3203 126),Z6930,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3456,Z7138,(R u65 Z25 65)⟩,⟨(R Z780 u12 12),(R Z4446 u114 114),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5356 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2495,Z6526,Z2495,Z2495⟩⟩,⟨⟨Z269,Z3666,Z7336,Z269⟩,⟨Z980,Z4666,Z980,Z980⟩,⟨(R Z1813 u107 107),(R Z5602 u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2673 56),Z6750,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z418 65),Z3873,(R (R Z7527 u28 28) u44 44),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),Z5056,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,(R Z5788 u106 106),Z1963,Z1963⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z638,(R Z4182 u84 84),(R Z7713 u40 40),Z638⟩,⟨(R u91 (R u76 Z1426 76) 91),(R Z5171 u84 84),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2310,Z6126,Z2310,Z2310⟩,⟨Z3254,Z6969,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R Z7184 u44 44),(R u1 Z41 1)⟩,⟨Z804,(R Z4492 u114 114),Z804,Z804⟩,⟨Z1659,(R (R Z5381 u90 90) u106 106),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6633 u40 40),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3719,(R Z7383 u40 40),(R u7 Z302 7)⟩,⟨(R u117 Z1064 117),Z4731,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1849,Z5652,Z1849,Z1849⟩,⟨(R u117 Z2746 117),Z6777,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z466 u12 12),Z3927,(R Z7588 u28 28),(R Z466 u12 12)⟩,⟨(R u56 Z1195 56),(R (R Z5081 u84 84) u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u7 Z1996 7),(R Z5827 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3019 57),Z6886,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4263 u90 90),(R (R Z7744 u28 28) u44 44),(R (R Z678 u30 30) u46 46)⟩,⟨Z1481,(R Z5206 u90 90),Z1481,Z1481⟩,⟨(R Z2345 u125 125),(R Z6214 u40 40),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3317,(R Z6993 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3569,Z7247,Z88⟩,⟨(R u65 Z853 65),(R Z4559 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1714,(R (R Z5406 u90 90) u114 114),Z1714,Z1714⟩,⟨Z2623,(R Z6686 u40 40),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z325 71),Z3764,(R Z7445 u28 28),(R u71 Z325 71)⟩,⟨Z1105,Z4935,Z1105,Z1105⟩,⟨Z1867,(R (R Z5674 u107 107) u114 114),Z1867,Z1867⟩,⟨Z2825,Z6800,Z2825,Z2825⟩⟩,⟨⟨(R u76 Z579 76),(R Z4086 u107 107),(R Z7614 u44 44),(R u76 Z579 76)⟩,⟨(R u57 Z1244 57),(R Z5125 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2069,Z5974,Z2069,Z2069⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6908,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z700,(R Z4307 u90 90),(R (R Z7763 u28 28) u44 44),Z700⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨Z2411,(R Z6329 u40 40),Z2411,Z2411⟩,⟨Z3357,Z7020,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3428,(R Z7090 u40 40),(R u1 Z13 1)⟩,⟨(R u71 Z742 71),Z4418,(R Z7829 u44 44),(R u71 Z742 71)⟩,⟨(R u91 Z1591 91),(R Z5338 u90 90),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2454,Z6442,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3633,Z7300,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z941 u27 27),Z4623,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1773,(R Z5560 u114 114),Z1773,Z1773⟩,⟨Z2660,Z6732,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z366 71),Z3835,(R Z7497 u44 44),(R u71 Z366 71)⟩,⟨Z1129,Z5010,Z1129,Z1129⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5753 u106 106) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R Z6835 u44 44),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4150 u84 84) u106 106),(R Z7689 u28 28),Z599⟩,⟨(R u91 Z1379 91),(R (R Z5155 u84 84) u106 106),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2202,Z6066,Z2202,Z2202⟩,⟨(R u126 Z3207 126),Z6939,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3471,Z7149,(R u65 Z29 65)⟩,⟨Z788,Z4462,Z788,Z788⟩,⟨Z1643,(R Z5362 u90 90),Z1643,Z1643⟩,⟨Z2500,(R (R Z6549 u28 28) u40 40),Z2500,Z2500⟩⟩,⟨⟨Z287,Z3674,(R Z7348 u40 40),Z287⟩,⟨Z989,(R Z4675 u114 114),Z989,Z989⟩,⟨(R Z1817 u107 107),(R Z5615 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2679 56),Z6756,(R u56 Z2679 56),(R u56 Z2679 56)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R Z7548 u44 44),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5061 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,(R (R Z5796 u107 107) u114 114),Z1969,Z1969⟩,⟨(R u121 Z2957 121),Z6861,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z647,(R Z4187 u84 84),(R Z7719 u44 44),Z647⟩,⟨Z1447,(R (R Z5178 u84 84) u114 114),Z1447,Z1447⟩,⟨(R (R Z2320 u46 46) u61 61),Z6142,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R Z3258 u125 125),Z6976,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3530,(R Z7211 u44 44),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z4510,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),(R (R Z5385 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2563,Z6642,Z2563,Z2563⟩⟩,⟨⟨(R u7 Z307 7),Z3737,(R Z7390 u40 40),(R u7 Z307 7)⟩,⟨Z1077,(R Z4907 u84 84),Z1077,Z1077⟩,⟨Z1854,(R Z5657 u114 114),Z1854,Z1854⟩,⟨(R u117 Z2757 117),Z6782,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z493,Z3955,(R (R Z7592 u28 28) u40 40),Z493⟩,⟨(R u56 Z1202 56),(R Z5103 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2012 71),(R Z5842 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3030 57),Z6890,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z682,(R (R Z4274 u90 90) u106 106),(R Z7748 u28 28),Z682⟩,⟨(R Z1495 u125 125),(R Z5238 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2382 126),(R Z6254 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3322,(R (R Z6997 u28 28) u44 44),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3593,(R (R Z7253 u28 28) u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨Z869,(R Z4582 u106 106),Z869,Z869⟩,⟨Z1724,(R Z5417 u90 90),Z1724,Z1724⟩,⟨Z2635,(R Z6698 u44 44),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z329 71),Z3778,(R Z7451 u28 28),(R u71 Z329 71)⟩,⟨Z1109,(R (R Z4946 u90 90) u114 114),Z1109,Z1109⟩,⟨Z1873,(R Z5681 u114 114),Z1873,Z1873⟩,⟨(R u56 Z2834 56),(R Z6808 u28 28),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4099 u114 114),(R Z7626 u40 40),(R u76 Z583 76)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5129 u84 84) u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2078,Z5994,Z2078,Z2078⟩,⟨Z3114,Z6916,Z3114,Z3114⟩⟩,⟨⟨Z704,Z4370,Z7773,Z704⟩,⟨Z1562,(R Z5275 u106 106),Z1562,Z1562⟩,⟨Z2423,Z6350,Z2423,Z2423⟩,⟨Z3375,Z7025,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3445,Z7104,(R u1 Z17 1)⟩,⟨(R u71 Z749 71),(R Z4430 u106 106),(R (R Z7843 u40 40) u44 44),(R u71 Z749 71)⟩,⟨(R u91 Z1597 91),(R Z5344 u90 90),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z6493 u28 28),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3645,Z7314,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u91 Z958 91),Z4642,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1788,Z5586,Z1788,Z1788⟩,⟨Z2664,Z6740,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z370 71),Z3859,Z7514,(R u71 Z370 71)⟩,⟨(R u7 Z1139 7),(R Z5027 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1952,(R Z5761 u106 106),Z1952,Z1952⟩,⟨(R u57 Z2940 57),(R Z6841 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,(R Z4162 u84 84),(R (R Z7693 u28 28) u44 44),Z621⟩,⟨(R u91 Z1386 91),(R (R (R Z5159 u84 84) u107 107) u114 114),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2212 u44 44),Z6089,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3211,(R Z6955 u44 44),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,Z7155,(R u65 Z33 65)⟩,⟨(R u76 Z796 76),Z4470,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1650,(R (R Z5367 u90 90) u114 114),Z1650,Z1650⟩,⟨Z2504,(R Z6562 u28 28),Z2504,Z2504⟩⟩,⟨⟨Z291,Z3707,(R Z7356 u28 28),Z291⟩,⟨Z1044,(R Z4688 u114 114),Z1044,Z1044⟩,⟨Z1828,Z5625,Z1828,Z1828⟩,⟨(R u56 Z2685 56),(R Z6760 u44 44),(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨Z436,Z3881,(R Z7561 u44 44),Z436⟩,⟨(R u71 Z1175 71),(R (R Z5067 u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1974,(R (R Z5806 u107 107) u114 114),Z1974,Z1974⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6870 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z652,Z4211,(R Z7733 u28 28),Z652⟩,⟨Z1464,(R Z5186 u84 84),Z1464,Z1464⟩,⟨Z2328,Z6166,Z2328,Z2328⟩,⟨(R Z3263 u125 125),(R Z6982 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3545,(R Z7223 u44 44),(R u65 Z65 65)⟩,⟨(R u1 Z827 1),Z4527,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),(R (R Z5391 u90 90) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2582 u54 54),(R Z6658 u44 44),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u7 Z316 7),Z3754,(R Z7413 u28 28),(R u7 Z316 7)⟩,⟨(R Z1097 u30 30),(R Z4914 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1858,(R (R Z5663 u106 106) u107 107),Z1858,Z1858⟩,⟨(R (R u117 Z2766 117) u125 125),Z6786,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z519 u27 27),Z4067,(R Z7596 u28 28),(R Z519 u27 27)⟩,⟨(R Z1229 u84 84),(R Z5113 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5855 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6894,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z686,(R Z4283 u90 90),(R Z7752 u28 28),Z686⟩,⟨(R Z1499 u125 125),Z5245,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2394 126),(R Z6278 u44 44),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3333,(R Z7004 u40 40),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3606,(R Z7273 u40 40),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,(R Z4590 u107 107),Z882,Z882⟩,⟨Z1735,Z5521,Z1735,Z1735⟩,⟨Z2644,Z6714,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z333 71),Z3787,(R Z7464 u44 44),(R u71 Z333 71)⟩,⟨Z1114,Z4977,Z1114,Z1114⟩,⟨(R Z1897 u53 53),Z5688,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),Z6812,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z587 76),Z4118,Z7631,(R u76 Z587 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5133 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2082 u120 120),(R Z6010 u40 40),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3118,(R Z6922 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u7 Z713 7),Z4379,(R Z7798 u40 40),(R u7 Z713 7)⟩,⟨(R Z1578 u27 27),(R Z5286 u114 114),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2430,Z6370,Z2430,Z2430⟩,⟨Z3382,Z7034,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7129 u28 28),(R u65 Z21 65)⟩,⟨Z773,Z4439,Z7852,Z773⟩,⟨Z1614,(R Z5352 u90 90),Z1614,Z1614⟩,⟨Z2488,(R Z6514 u40 40),Z2488,Z2488⟩⟩,⟨⟨Z247,Z3656,Z7326,Z247⟩,⟨Z973,(R Z4650 u114 114),Z973,Z973⟩,⟨Z1792,Z5590,Z1792,Z1792⟩,⟨Z2668,Z6745,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z392 1),Z3863,Z7520,(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5036 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R Z5772 u106 106),Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6845 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z629,(R (R Z4167 u84 84) u114 114),Z7698,Z629⟩,⟨(R u91 Z1390 91),(R Z5165 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u76 Z2287 76),Z6110,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6964,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,(R Z7167 u44 44),(R u1 Z37 1)⟩,⟨Z800,(R Z4478 u107 107),Z800,Z800⟩,⟨Z1655,(R (R Z5375 u90 90) u106 106),Z1655,Z1655⟩,⟨(R u57 Z2509 57),Z6602,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z295,Z3713,Z7375,Z295⟩,⟨(R u117 Z1053 117),Z4703,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1845,Z5633,Z1845,Z1845⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6767,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z459,Z3885,Z7581,Z459⟩,⟨Z1184,(R (R Z5076 u84 84) u90 90),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z5818,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6879 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z663,Z4247,(R (R Z7737 u28 28) u44 44),Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5199 u90 90) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2336,Z6190,Z2336,Z2336⟩,⟨(R u126 Z3302 126),(R Z6987 u40 40),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,Z7241,(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z4547,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R (R Z5397 u90 90) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z6674 u40 40) u44 44),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z320 71),Z3759,Z7427,(R u71 Z320 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4921 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1863,(R Z5667 u106 106),Z1863,Z1863⟩,⟨(R (R u117 Z2771 117) u125 125),Z6791,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z575 76),Z4076,(R Z7608 u44 44),(R u76 Z575 76)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5118 u84 84) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2057,Z5954,Z2057,Z2057⟩,⟨Z3071,Z6898,Z3071,Z3071⟩⟩,⟨⟨Z693,(R (R Z4291 u90 90) u114 114),(R (R (R Z7759 u28 28) u40 40) u44 44),Z693⟩,⟨(R u126 Z1541 126),(R Z5249 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2404,Z6314,Z2404,Z2404⟩,⟨Z3351,Z7016,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,(R Z7285 u40 40),(R Z162 u12 12)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z4598 u107 107) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R Z1760 u106 106),(R Z5526 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,Z6719,Z2648,Z2648⟩⟩,⟨⟨(R u7 Z337 7),Z3826,(R Z7470 u44 44),(R u7 Z337 7)⟩,⟨Z1119,Z4991,Z1119,Z1119⟩,⟨(R u117 Z1903 117),(R Z5697 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2868,Z6818,Z2868,Z2868⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4126 u84 84) u90 90),(R Z7639 u44 44),(R u76 Z591 76)⟩,⟨(R u91 Z1369 91),(R Z5140 u84 84),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2095 57),Z6022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6926,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4387 u107 107),(R Z7810 u40 40),(R u7 Z720 7)⟩,⟨Z1582,(R Z5301 u114 114),Z1582,Z1582⟩,⟨Z2441,Z6390,Z2441,Z2441⟩,⟨Z3388,(R Z7049 u44 44),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3424,Z7074,(R u1 Z6 1)⟩,⟨(R u71 Z736 71),Z4403,(R Z7825 u40 40),(R u71 Z736 71)⟩,⟨Z1588,(R Z5332 u90 90),Z1588,Z1588⟩,⟨Z2451,Z6422,Z2451,Z2451⟩⟩,⟨⟨(R u76 Z178 76),Z3618,Z7295,(R u76 Z178 76)⟩,⟨Z917,(R Z4615 u107 107),Z917,Z917⟩,⟨Z1765,(R Z5549 u106 106),Z1765,Z1765⟩,⟨Z2656,Z6728,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z362 71),Z3831,(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨Z1126,(R Z4996 u114 114),Z1126,Z1126⟩,⟨Z1924,(R Z5732 u114 114),Z1924,Z1924⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z6831,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4138 u84 84),(R Z7650 u28 28),(R u76 Z596 76)⟩,⟨(R u91 Z1375 91),(R (R Z5149 u84 84) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6054,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),Z6931,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3458,Z7145,(R u65 Z26 65)⟩,⟨(R Z783 u12 12),(R Z4447 u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1634,(R (R Z5357 u90 90) u114 114),Z1634,Z1634⟩,⟨Z2497,(R Z6538 u28 28),Z2497,Z2497⟩⟩,⟨⟨Z270,Z3670,Z7337,Z270⟩,⟨Z982,Z4667,Z982,Z982⟩,⟨Z1814,(R Z5609 u106 106),Z1814,Z1814⟩,⟨Z2675,Z6751,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z421 65),Z3874,(R Z7529 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),(R (R Z5057 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1965,(R Z5789 u107 107),Z1965,Z1965⟩,⟨(R u121 Z2953 121),(R Z6858 u40 40),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z641,(R Z4183 u84 84),(R Z7714 u44 44),Z641⟩,⟨(R u91 Z1427 91),(R (R Z5172 u84 84) u114 114),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3255,(R Z6972 u28 28),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7195,(R u1 Z42 1)⟩,⟨Z808,Z4494,Z808,Z808⟩,⟨(R u1 Z1663 1),(R (R Z5382 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6634 u40 40),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3722,(R Z7384 u44 44),(R u7 Z304 7)⟩,⟨(R u117 Z1067 117),Z4732,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1850,(R Z5653 u106 106),Z1850,Z1850⟩,⟨(R u117 Z2748 117),Z6779,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u76 Z467 76),Z3931,(R Z7589 u28 28),(R u76 Z467 76)⟩,⟨Z1196,(R (R (R Z5082 u84 84) u90 90) u114 114),Z1196,Z1196⟩,⟨(R u7 Z1997 7),Z5837,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z679,(R Z4266 u90 90),(R Z7745 u28 28),Z679⟩,⟨Z1485,(R Z5207 u90 90),Z1485,Z1485⟩,⟨(R Z2346 u125 125),(R Z6218 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3318,(R Z6994 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R Z7249 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4566 u106 106) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1717,(R (R Z5407 u90 90) u114 114),Z1717,Z1717⟩,⟨Z2629,(R Z6689 u44 44),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z326 71),Z3773,(R Z7446 u28 28),(R u71 Z326 71)⟩,⟨Z1106,(R Z4940 u90 90),Z1106,Z1106⟩,⟨Z1868,(R Z5675 u107 107),Z1868,Z1868⟩,⟨(R u56 Z2830 56),(R Z6801 u40 40),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4087 u107 107),Z7615,(R u76 Z580 76)⟩,⟨(R u57 Z1245 57),(R Z5126 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2071,Z5978,Z2071,Z2071⟩,⟨Z3102,Z6911,Z3102,Z3102⟩⟩,⟨⟨Z701,(R Z4308 u90 90),(R (R Z7764 u28 28) u44 44),Z701⟩,⟨Z1555,Z5256,Z1555,Z1555⟩,⟨Z2412,(R Z6334 u44 44),Z2412,Z2412⟩,⟨Z3359,Z7021,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3430,(R Z7097 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),Z4419,Z7830,(R u71 Z745 71)⟩,⟨(R u91 Z1592 91),(R Z5340 u90 90),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6450,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3635,Z7301,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u27 27),Z4624,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1779,(R Z5566 u114 114),Z1779,Z1779⟩,⟨Z2661,Z6733,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z367 71),Z3840,Z7499,(R u71 Z367 71)⟩,⟨(R u7 Z1132 7),(R Z5019 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5754 u106 106) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2936 57),Z6837,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z609,(R (R Z4154 u84 84) u107 107),(R Z7690 u28 28),Z609⟩,⟨(R u91 Z1381 91),(R (R Z5156 u84 84) u106 106),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2204,Z6074,Z2204,Z2204⟩,⟨(R u126 Z3208 126),Z6940,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3472,Z7150,(R u65 Z30 65)⟩,⟨(R u76 Z790 76),Z4463,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1644,(R (R Z5363 u90 90) u106 106),Z1644,Z1644⟩,⟨Z2501,(R (R Z6550 u28 28) u40 40),Z2501,Z2501⟩⟩,⟨⟨Z288,Z3675,(R Z7349 u44 44),Z288⟩,⟨Z1023,(R Z4685 u114 114),Z1023,Z1023⟩,⟨Z1818,(R Z5616 u106 106),Z1818,Z1818⟩,⟨Z2681,Z6757,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z428 65),Z3878,Z7550,(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),(R (R Z5064 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1971,(R Z5800 u107 107),Z1971,Z1971⟩,⟨(R u121 Z2961 121),(R Z6864 u40 40),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z649,(R Z4191 u90 90),(R (R Z7723 u40 40) u44 44),Z649⟩,⟨Z1458,(R (R Z5181 u84 84) u114 114),Z1458,Z1458⟩,⟨(R Z2321 u61 61),Z6145,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R Z3259 u125 125),Z6979,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3531,Z7213,(R u65 Z62 65)⟩,⟨(R u1 Z821 1),(R Z4514 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1689 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,Z6646,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z308 7),Z3738,(R Z7391 u40 40),(R u7 Z308 7)⟩,⟨Z1079,(R Z4909 u84 84),Z1079,Z1079⟩,⟨Z1855,Z5658,Z1855,Z1855⟩,⟨(R u117 Z2758 117),(R Z6783 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z3967,(R (R Z7593 u28 28) u44 44),(R (R Z514 u12 12) u27 27)⟩,⟨Z1203,(R Z5107 u84 84),Z1203,Z1203⟩,⟨(R u71 Z2013 71),Z5845,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),(R Z6891 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z683,(R (R Z4275 u90 90) u106 106),(R (R Z7749 u28 28) u40 40),Z683⟩,⟨(R Z1496 u125 125),Z5239,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),Z6266,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,(R Z6999 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3594,(R Z7267 u40 40),(R u71 (R u65 Z115 65) 71)⟩,⟨Z875,(R Z4583 u106 106),Z875,Z875⟩,⟨Z1726,(R Z5511 u106 106),Z1726,Z1726⟩,⟨Z2640,Z6702,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z330 71),Z3780,Z7454,(R u71 Z330 71)⟩,⟨Z1110,(R Z4950 u90 90),Z1110,Z1110⟩,⟨Z1893,Z5682,Z1893,Z1893⟩,⟨Z2842,Z6809,Z2842,Z2842⟩⟩,⟨⟨(R u76 Z584 76),Z4103,(R Z7627 u44 44),(R u76 Z584 76)⟩,⟨(R u121 Z1279 121),(R Z5130 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2079 u120 120),Z5998,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3115,Z6918,Z3115,Z3115⟩⟩,⟨⟨Z705,Z4371,Z7774,Z705⟩,⟨Z1563,(R (R Z5279 u107 107) u114 114),Z1563,Z1563⟩,⟨Z2425,Z6354,Z2425,Z2425⟩,⟨Z3376,Z7026,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3446,Z7115,(R u1 Z18 1)⟩,⟨(R u71 Z751 71),(R Z4431 u106 106),(R (R Z7844 u40 40) u44 44),(R u71 Z751 71)⟩,⟨(R u91 Z1598 91),(R Z5345 u90 90),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2482,(R Z6494 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3647,Z7320,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 Z961 91),Z4643,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1789,Z5587,Z1789,Z1789⟩,⟨Z2665,Z6741,Z2665,Z2665⟩⟩,⟨⟨Z386,Z3860,Z7515,Z386⟩,⟨(R u7 Z1141 7),Z5029,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1953,(R (R Z5762 u106 106) u114 114),Z1953,Z1953⟩,⟨(R u57 Z2941 57),(R Z6842 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z625,(R Z4163 u84 84),(R Z7694 u28 28),Z625⟩,⟨(R u91 Z1387 91),(R (R Z5160 u84 84) u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2213 u44 44),Z6094,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3231,Z6959,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7156,(R u65 Z34 65)⟩,⟨(R u76 Z797 76),Z4471,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1652,(R Z5371 u90 90),Z1652,Z1652⟩,⟨Z2505,(R Z6582 u40 40),Z2505,Z2505⟩⟩,⟨⟨Z292,Z3708,(R (R Z7357 u28 28) u40 40),Z292⟩,⟨(R Z1046 u53 53),(R Z4690 u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1834,(R Z5626 u114 114),Z1834,Z1834⟩,⟨Z2686,Z6761,Z2686,Z2686⟩⟩,⟨⟨Z440,Z3882,Z7567,Z440⟩,⟨Z1177,(R Z5071 u84 84),Z1177,Z1177⟩,⟨Z1975,(R Z5809 u107 107),Z1975,Z1975⟩,⟨Z2965,(R (R Z6874 u40 40) u44 44),Z2965,Z2965⟩⟩,⟨⟨Z653,(R Z4219 u107 107),(R Z7734 u28 28),Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5192 u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2330,Z6174,Z2330,Z2330⟩,⟨(R u126 Z3291 126),Z6984,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3546,Z7224,(R u65 Z66 65)⟩,⟨(R u1 Z828 1),(R Z4530 u114 114),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),(R Z5392 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,Z6661,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z317 7),Z3756,Z7416,(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4915 u84 84) u114 114),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1859,(R Z5664 u106 106),Z1859,Z1859⟩,⟨(R (R u117 Z2767 117) u125 125),Z6787,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4071,(R Z7601 u44 44),(R u91 (R u76 Z522 76) 91)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5114 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2021 71),(R Z5856 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3055 121),Z6895,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z687,(R Z4284 u90 90),(R Z7753 u28 28),Z687⟩,⟨(R u126 Z1530 126),Z5246,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2401,Z6286,Z2401,Z2401⟩,⟨Z3335,Z7006,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3609,(R Z7274 u44 44),Z141⟩,⟨Z885,(R Z4591 u107 107),Z885,Z885⟩,⟨Z1736,(R Z5522 u106 106),Z1736,Z1736⟩,⟨Z2645,Z6715,Z2645,Z2645⟩⟩,⟨⟨Z334,Z3822,Z7466,Z334⟩,⟨Z1115,Z4979,Z1115,Z1115⟩,⟨Z1899,Z5691,Z1899,Z1899⟩,⟨(R u117 Z2864 117),(R Z6813 u40 40),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z588 76),Z4119,(R Z7633 u28 28),(R u76 Z588 76)⟩,⟨(R Z1312 u28 28),(R Z5136 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2083,(R Z6014 u44 44),Z2083,Z2083⟩,⟨Z3119,Z6923,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z714 7),(R Z4382 u106 106),Z7801,(R u7 Z714 7)⟩,⟨(R Z1579 u27 27),Z5290,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2431,Z6374,Z2431,Z2431⟩,⟨Z3384,Z7035,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7130 u28 28),(R u65 Z22 65)⟩,⟨Z774,Z4440,Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5353 u90 90) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z6518 u44 44),Z2489,Z2489⟩⟩,⟨⟨Z262,Z3661,(R Z7328 u44 44),Z262⟩,⟨Z974,(R Z4651 u114 114),Z974,Z974⟩,⟨Z1794,(R Z5592 u114 114),Z1794,Z1794⟩,⟨Z2670,Z6746,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z395 1),Z3864,(R Z7523 u28 28),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),Z5040,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1960,(R (R Z5774 u106 106) u114 114),Z1960,Z1960⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6846 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z631,(R (R Z4168 u84 84) u114 114),(R Z7707 u40 40),Z631⟩,⟨(R u91 Z1391 91),(R (R Z5166 u84 84) u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u76 Z2288 76),Z6114,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6965,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,Z7176,(R u1 Z38 1)⟩,⟨(R u76 Z801 76),Z4483,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1656,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1656,Z1656⟩,⟨(R u57 Z2515 57),(R Z6610 u40 40),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z296,Z3715,Z7377,Z296⟩,⟨Z1054,Z4706,Z1054,Z1054⟩,⟨Z1846,Z5636,Z1846,Z1846⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6769 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z460,Z3886,(R Z7584 u44 44),Z460⟩,⟨Z1187,(R (R (R Z5078 u84 84) u90 90) u106 106),Z1187,Z1187⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6881,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4251,(R Z7741 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,(R Z5200 u90 90),Z1475,Z1475⟩,⟨Z2339,Z6198,Z2339,Z2339⟩,⟨(R u126 Z3303 126),(R Z6988 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7242,(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4551,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5398 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2616,(R Z6677 u40 40),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z321 71),Z3760,(R Z7434 u28 28),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4925,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1864,(R Z5670 u106 106),Z1864,Z1864⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6793,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4079,Z7609,(R u76 Z576 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5119 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2058,Z5958,Z2058,Z2058⟩,⟨(R (R Z3092 u44 44) u64 64),Z6899,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z695,(R Z4294 u90 90),(R (R Z7760 u28 28) u40 40),Z695⟩,⟨(R u126 Z1542 126),Z5250,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2406,Z6321,Z2406,Z2406⟩,⟨Z3352,(R Z7017 u40 40),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3614,(R Z7286 u40 40),(R Z163 u12 12)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R Z4599 u107 107) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1761 u114 114),Z5527,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2649,Z6720,Z2649,Z2649⟩⟩,⟨⟨(R u7 Z339 7),Z3827,Z7472,(R u7 Z339 7)⟩,⟨Z1121,(R Z4992 u106 106),Z1121,Z1121⟩,⟨(R u117 Z1905 117),Z5700,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2869,(R Z6819 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4127 u84 84) u90 90),(R Z7646 u28 28),(R u76 Z592 76)⟩,⟨(R u91 Z1370 91),(R (R Z5142 u84 84) u114 114),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u121 Z2126 121),Z6029,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R Z6927 u40 40),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4391,(R Z7812 u44 44),(R u7 Z722 7)⟩,⟨Z1583,(R Z5302 u114 114),Z1583,Z1583⟩,⟨Z2443,Z6394,Z2443,Z2443⟩,⟨Z3390,(R Z7058 u28 28),Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3425,Z7075,(R u1 Z7 1)⟩,⟨(R u71 Z739 71),Z4414,(R Z7826 u40 40),(R u71 Z739 71)⟩,⟨Z1589,(R Z5333 u90 90),Z1589,Z1589⟩,⟨(R Z2452 u107 107),(R Z6430 u40 40),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R Z190 u84 84),Z3619,(R Z7297 u28 28),(R Z190 u84 84)⟩,⟨(R Z938 u27 27),(R Z4618 u107 107),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1770,(R Z5551 u107 107),Z1770,Z1770⟩,⟨Z2657,Z6729,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z363 71),Z3832,Z7494,(R u71 Z363 71)⟩,⟨Z1127,Z4997,Z1127,Z1127⟩,⟨Z1931,(R Z5741 u114 114),Z1931,Z1931⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z6832,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4139 u84 84),Z7665,(R u76 Z597 76)⟩,⟨(R u91 Z1376 91),(R (R Z5150 u84 84) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2161 u46 46),Z6058,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3205 126),(R Z6936 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3469,(R Z7147 u40 40),(R u65 Z27 65)⟩,⟨(R u76 Z785 76),Z4450,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1637,(R Z5358 u90 90),Z1637,Z1637⟩,⟨Z2498,(R Z6541 u28 28),Z2498,Z2498⟩⟩,⟨⟨Z285,Z3671,(R Z7338 u40 40),Z285⟩,⟨Z983,Z4670,Z983,Z983⟩,⟨(R Z1815 u107 107),(R (R Z5611 u106 106) u114 114),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 Z2677 56),Z6753,(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u65 Z422 65),Z3875,(R Z7541 u40 40),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),(R Z5059 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1966,(R (R Z5790 u107 107) u114 114),Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R Z6859 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z644,(R Z4184 u84 84),Z7716,Z644⟩,⟨(R u91 (R u76 Z1430 76) 91),(R Z5173 u84 84),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6134,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3256,Z6973,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,(R Z7198 u44 44),(R u1 Z43 1)⟩,⟨Z811,Z4506,Z811,Z811⟩,⟨(R u1 Z1666 1),(R (R Z5383 u90 90) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6638 u44 44),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3733,Z7386,(R u7 Z305 7)⟩,⟨Z1070,(R Z4904 u84 84),Z1070,Z1070⟩,⟨Z1851,(R Z5654 u107 107),Z1851,Z1851⟩,⟨(R u117 Z2749 117),Z6780,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u76 Z477 76),(R Z3935 u106 106),(R Z7590 u28 28),(R u76 Z477 76)⟩,⟨(R u56 Z1197 56),(R (R Z5086 u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),(R Z5838 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z680,(R Z4267 u90 90),(R Z7746 u28 28),Z680⟩,⟨Z1487,Z5233,Z1487,Z1487⟩,⟨(R Z2347 u125 125),Z6226,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,(R Z6995 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3589,(R Z7250 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),(R (R Z4567 u106 106) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1718,(R Z5410 u90 90),Z1718,Z1718⟩,⟨Z2630,(R Z6690 u44 44),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z327 71),Z3775,(R Z7447 u28 28),(R u71 Z327 71)⟩,⟨Z1107,(R Z4944 u90 90),Z1107,Z1107⟩,⟨Z1869,(R Z5678 u107 107),Z1869,Z1869⟩,⟨(R u56 Z2832 56),Z6804,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u76 Z581 76),Z4091,(R (R Z7623 u40 40) u44 44),(R u76 Z581 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5127 u84 84),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2074,Z5986,Z2074,Z2074⟩,⟨Z3103,(R Z6913 u44 44),Z3103,Z3103⟩⟩,⟨⟨Z702,(R Z4310 u90 90),(R (R Z7765 u28 28) u44 44),Z702⟩,⟨Z1556,(R Z5262 u114 114),Z1556,Z1556⟩,⟨Z2413,Z6337,Z2413,Z2413⟩,⟨Z3372,(R Z7023 u44 44),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3441,Z7100,(R u1 Z15 1)⟩,⟨(R u71 Z746 71),Z4422,Z7831,(R u71 Z746 71)⟩,⟨Z1594,(R (R Z5342 u90 90) u106 106),Z1594,Z1594⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6478 u44 44),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3642,(R Z7303 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z943 u27 27),(R Z4627 u114 114),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1782,Z5570,Z1782,Z1782⟩,⟨Z2662,Z6735,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z368 71),Z3854,(R Z7502 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1135 7),(R Z5021 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z5755 u106 106) u107 107) u114 114),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z2937 57),(R Z6839 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z615,(R (R Z4155 u84 84) u107 107),(R Z7691 u28 28),Z615⟩,⟨(R u91 Z1384 91),(R (R Z5157 u84 84) u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2207,(R Z6082 u40 40),Z2207,Z2207⟩,⟨(R u126 Z3209 126),(R Z6942 u44 44),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,(R Z7153 u40 40),(R u65 Z31 65)⟩,⟨(R u76 Z791 76),Z4466,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1646,(R Z5365 u90 90),Z1646,Z1646⟩,⟨Z2502,(R (R Z6553 u28 28) u44 44),Z2502,Z2502⟩⟩,⟨⟨Z289,Z3677,(R Z7354 u28 28),Z289⟩,⟨Z1024,(R Z4686 u114 114),Z1024,Z1024⟩,⟨Z1821,(R Z5617 u107 107),Z1821,Z1821⟩,⟨(R u56 Z2683 56),Z6758,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R (R Z7557 u40 40) u44 44),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5065 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1972,(R (R Z5802 u107 107) u114 114),Z1972,Z1972⟩,⟨(R u121 Z2962 121),(R Z6865 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z650,Z4199,(R Z7727 u44 44),Z650⟩,⟨Z1459,(R (R Z5182 u84 84) u114 114),Z1459,Z1459⟩,⟨Z2323,(R Z6154 u44 44),Z2323,Z2323⟩,⟨(R Z3260 u125 125),Z6980,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3533,Z7216,(R u65 Z63 65)⟩,⟨(R u1 Z823 1),(R Z4519 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R (R Z5389 u90 90) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6653 u40 40),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z309 7),Z3739,(R Z7401 u28 28),(R u7 Z309 7)⟩,⟨Z1082,(R (R Z4911 u84 84) u106 106),Z1082,Z1082⟩,⟨Z1856,Z5661,Z1856,Z1856⟩,⟨(R u117 Z2761 117),Z6784,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z515 u12 12),Z4055,(R Z7594 u28 28),(R Z515 u12 12)⟩,⟨Z1210,(R Z5108 u84 84),Z1210,Z1210⟩,⟨(R u71 Z2016 71),Z5846,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z6892,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z684,(R (R Z4278 u90 90) u107 107),(R (R Z7750 u28 28) u44 44),Z684⟩,⟨(R Z1497 u125 125),Z5240,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2388 126),Z6269,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3325,Z7002,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3595,(R Z7268 u44 44),(R u71 (R u65 Z125 65) 71)⟩,⟨Z877,(R Z4586 u106 106),Z877,Z877⟩,⟨Z1729,Z5513,Z1729,Z1729⟩,⟨Z2642,Z6710,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z331 71),Z3782,Z7461,(R u71 Z331 71)⟩,⟨Z1112,Z4967,Z1112,Z1112⟩,⟨(R Z1894 u53 53),Z5685,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2851 u53 53),Z6810,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u76 Z585 76),Z4114,(R Z7629 u44 44),(R u76 Z585 76)⟩,⟨(R u121 Z1280 121),(R Z5131 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2080 u120 120),Z6002,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3116,Z6920,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z707 7),Z4374,(R Z7778 u44 44),(R u7 Z707 7)⟩,⟨Z1569,(R Z5283 u107 107),Z1569,Z1569⟩,⟨Z2426,Z6358,Z2426,Z2426⟩,⟨Z3378,(R Z7028 u40 40),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3447,(R Z7118 u28 28),(R u65 Z19 65)⟩,⟨Z758,(R Z4434 u107 107),(R (R Z7845 u40 40) u44 44),Z758⟩,⟨Z1603,(R (R Z5346 u90 90) u114 114),Z1603,Z1603⟩,⟨Z2485,Z6498,Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3649,(R Z7322 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),Z4646,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1790,(R Z5588 u106 106),Z1790,Z1790⟩,⟨Z2666,(R Z6743 u40 40),Z2666,Z2666⟩⟩,⟨⟨Z387,Z3861,(R Z7518 u44 44),Z387⟩,⟨(R u7 Z1143 7),(R Z5030 u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1954,(R Z5763 u106 106),Z1954,Z1954⟩,⟨(R u57 Z2945 57),(R (R Z6843 u28 28) u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z626,(R (R Z4165 u84 84) u114 114),(R Z7695 u28 28),Z626⟩,⟨(R u91 Z1388 91),(R (R Z5163 u84 84) u107 107),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2285,Z6097,Z2285,Z2285⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3501,(R Z7158 u40 40),Z35⟩,⟨Z798,Z4472,Z798,Z798⟩,⟨Z1653,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1653,Z1653⟩,⟨Z2506,(R Z6586 u44 44),Z2506,Z2506⟩⟩,⟨⟨Z293,Z3710,Z7364,Z293⟩,⟨(R Z1049 u53 53),(R Z4691 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5627,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2700,Z6762,Z2700,Z2700⟩⟩,⟨⟨Z446,Z3883,(R Z7568 u28 28),Z446⟩,⟨Z1182,(R Z5072 u84 84),Z1182,Z1182⟩,⟨Z1976,(R Z5816 u107 107),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6876 u40 40),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,Z4227,(R Z7735 u28 28),Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5195 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z6178,Z2332,Z2332⟩,⟨(R u126 Z3293 126),Z6985,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3547,Z7227,(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4531 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5395 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2585 u54 54),Z6662,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z318 71),Z3757,(R Z7419 u44 44),(R u71 Z318 71)⟩,⟨(R Z1099 u54 54),(R Z4919 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1861,(R Z5665 u106 106),Z1861,Z1861⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6789 u44 44),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4074,Z7602,(R u91 (R u76 Z525 76) 91)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5115 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),(R Z5862 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6896 u40 40),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z689,(R Z4286 u90 90),(R (R Z7754 u28 28) u40 40),Z689⟩,⟨(R u126 Z1535 126),Z5247,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z6294,Z2402,Z2402⟩,⟨Z3337,Z7009,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z157,Z3610,Z7275,Z157⟩,⟨Z887,(R Z4594 u107 107),Z887,Z887⟩,⟨Z1751,(R Z5523 u107 107),Z1751,Z1751⟩,⟨Z2646,Z6716,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z335 7),Z3823,Z7468,(R u7 Z335 7)⟩,⟨Z1116,Z4983,Z1116,Z1116⟩,⟨(R u117 Z1900 117),(R Z5693 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2865 117),(R Z6814 u44 44),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4122 u84 84),Z7636,(R u76 Z589 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5137 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2086 57),Z6017,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3120,Z6924,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z716 7),(R Z4383 u106 106),Z7806,(R u7 Z716 7)⟩,⟨(R u91 Z1580 91),(R Z5292 u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2435,(R Z6382 u40 40),Z2435,Z2435⟩,⟨Z3385,Z7045,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R (R Z7132 u28 28) u40 40),(R u65 Z23 65)⟩,⟨Z778,Z4442,Z778,Z778⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5354 u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2490,Z6521,Z2490,Z2490⟩⟩,⟨⟨Z267,Z3663,Z7332,Z267⟩,⟨Z976,Z4654,Z976,Z976⟩,⟨Z1797,Z5596,Z1797,Z1797⟩,⟨(R u56 Z2671 56),Z6748,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R Z7524 u28 28),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5045 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1961,(R (R Z5777 u106 106) u114 114),Z1961,Z1961⟩,⟨(R u121 Z2949 121),(R Z6847 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z632,(R Z4170 u84 84),(R Z7708 u44 44),Z632⟩,⟨(R u91 Z1392 91),(R Z5167 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6118,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3245,(R Z6967 u44 44),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,Z7177,(R u1 Z39 1)⟩,⟨(R u76 Z802 76),Z4486,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1657,(R (R Z5377 u90 90) u106 106),Z1657,Z1657⟩,⟨(R Z2530 u53 53),(R Z6614 u44 44),(R Z2530 u53 53),(R Z2530 u53 53)⟩⟩,⟨⟨Z297,Z3716,(R Z7378 u40 40),Z297⟩,⟨(R u117 Z1056 117),Z4707,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1847,(R Z5638 u114 114),Z1847,Z1847⟩,⟨(R (R Z2717 u84 84) u120 120),Z6773,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z461 u12 12),Z3899,Z7586,(R Z461 u12 12)⟩,⟨(R u56 Z1191 56),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1993 7),(R Z5823 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6884,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4259 u90 90),(R Z7742 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,(R Z5201 u90 90),Z1476,Z1476⟩,⟨(R Z2342 u125 125),Z6209,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3306 126),Z6989,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R Z7243 u40 40),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),(R (R Z4554 u106 106) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5401 u90 90),Z1712,Z1712⟩,⟨Z2619,(R Z6678 u40 40),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z322 71),Z3762,Z7437,(R u71 Z322 71)⟩,⟨Z1103,(R Z4927 u106 106),Z1103,Z1103⟩,⟨Z1865,(R Z5672 u107 107),Z1865,Z1865⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6795,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4082 u106 106),Z7610,(R u76 Z577 76)⟩,⟨Z1235,(R Z5120 u84 84),Z1235,Z1235⟩,⟨Z2061,Z5962,Z2061,Z2061⟩,⟨(R (R Z3093 u28 28) u64 64),Z6900,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z696,(R Z4295 u90 90),(R (R Z7761 u28 28) u40 40),Z696⟩,⟨(R u126 Z1546 126),Z5251,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2407,Z6322,Z2407,Z2407⟩,⟨Z3353,(R Z7018 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z164,Z3615,(R Z7287 u44 44),Z164⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4602 u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5530,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2651,(R Z6721 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z340 7),Z3828,(R (R Z7479 u40 40) u44 44),(R u7 Z340 7)⟩,⟨Z1123,(R Z4993 u107 107),Z1123,Z1123⟩,⟨(R u117 Z1911 117),(R (R Z5711 u106 106) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2876 u120 120),Z6823,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4134 u84 84),(R (R Z7647 u28 28) u40 40),(R u76 Z593 76)⟩,⟨(R u91 Z1372 91),(R Z5146 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u121 Z2128 121),Z6030,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z6928 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4394,Z7815,(R u7 Z723 7)⟩,⟨(R u91 Z1584 91),Z5305,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2448 u107 107),Z6406,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3413,Z7060,Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36131 ok36131)
