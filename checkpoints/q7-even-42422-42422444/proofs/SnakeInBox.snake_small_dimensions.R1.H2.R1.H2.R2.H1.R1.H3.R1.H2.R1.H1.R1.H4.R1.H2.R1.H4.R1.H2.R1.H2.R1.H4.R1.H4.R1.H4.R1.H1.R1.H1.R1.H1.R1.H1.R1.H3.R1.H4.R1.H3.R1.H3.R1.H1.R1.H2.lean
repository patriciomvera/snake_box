import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s38143 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 891803991053746214) (lf 90117)) (node (lf 819750800901554310) (lf 12885426216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263053914246) (lf 8043681238323460374586) (lf 113263053914246) (lf 113263053914246)) (node (lf 1099005867797004452) (lf 5682263784414951669772) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 7969885260326791331908) (lf 9887652990688889487364)) (node (lf 12819243183) (lf 14227914836) (lf 12819243183) (lf 12819243183)) (node (lf 7449731143) (lf 1117002666804559944) (lf 7449731143) (lf 7449731143)) (node (lf 1949872) (lf 7453178241490100633620) (lf 1949872) (lf 1949872))) (node (node (lf 1243039678052057092) (lf 9060401192) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 9076653869361651925142) (lf 1053958868151468072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 1103503963892465676) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510730462) (lf 1044936278686892054) (lf 16510730462) (lf 16510730462))) (node (node (lf 14966579351) (lf 105562176667712) (lf 14966579351) (lf 14966579351)) (node (lf 106115691421873) (lf 1008900881376870444) (lf 106115691421873) (lf 106115691421873)) (node (lf 105784551419033653416149022) (lf 1103509463061299236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244331) (lf 8560289137286418513952) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1204359) (lf 3539291) (lf 8560181056392919564330) (lf 1204359)) (node (lf 129205167038635) (lf 119858310889516) (lf 129205167038635) (lf 129205167038635)) (node (lf 5973352521) (lf 9150593969139103825978) (lf 5973352521) (lf 5973352521)) (node (lf 57731273498697) (lf 6124994649384040972300) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187975) (lf 11543830572) (lf 999917870841004112) (lf 1187975)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1053958868151615572) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 7453250299084138692628) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 837764092583575563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559979) (lf 136347495743528) (lf 105016045559979) (lf 105016045559979)) (node (lf 136903762026697) (lf 1103503964429336596) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 828753601236353050) (lf 3547567) (lf 3547567))) (node (node (lf 1008911880453079184) (lf 1117002667811340360) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 6644342851) (lf 9150422830154240180278) (lf 6644342851) (lf 6644342851)) (node (lf 53332555800657) (lf 134702523826218) (lf 53332555800657) (lf 53332555800657)) (node (lf 3424565) (lf 7010555471708161441828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 8560181059691454447664) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 136351656640566) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12175256455500754599946) (lf 981890277923536960) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 109412288176133265261609034) (lf 8560027917512914272268) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 2214731789) (lf 14228217940) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 1116987273641295912) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 8634085152666482901082) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 909808493958610964) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 1008906381149601846) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 837764095536480300) (lf 12953559213) (lf 12953559213)) (node (lf 104576584825608357357895706) (lf 1103503964563554326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260687) (lf 7305649331493499338784) (lf 3260687) (lf 3260687))) (node (node (lf 8338730055520019054755) (lf 1117009265149542484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 954863182332723254) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (node (lf 3326271) (lf 882795692287361060) (lf 3326271) (lf 3326271)))) (node (node (node (lf 145140366835716) (lf 3391859) (lf 1071965575314260038) (lf 145140366835716)) (node (lf 846773498580123788) (lf 125357211287616) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832672909) (lf 8412670170690432434248) (lf 14832672909) (lf 14832672909)) (node (lf 1957999) (lf 8560081960708442816524) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 15704342539) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 900825483422728232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002018649834406036) (lf 134700107522068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1121530463204868280) (lf 6272631657866327261206) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 4228128799) (lf 981886979388424203) (lf 4228128799) (lf 4228128799)) (node (lf 12953575583) (lf 8043735273822407524396) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 1103500666699710496) (lf 1810525) (lf 1810525)) (node (lf 3326235) (lf 891813892027105312) (lf 3326235) (lf 3326235))) (node (node (lf 1026915284114751620) (lf 1026943869403299936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295801989) (lf 8412724203990356328502) (lf 14295801989) (lf 14295801989)) (node (lf 57731139264549) (lf 134703328395332) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342663) (lf 8560081975002093977638) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 155659) (lf 3539285) (lf 7969903258232626429990) (lf 155659)) (node (lf 7046766631) (lf 14630469672) (lf 7046766631) (lf 7046766631)) (node (lf 57729259987013) (lf 954865381355978810) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029942616135) (lf 6272559594774731063308) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11610988677) (lf 3506557) (lf 8560262135479863541828) (lf 11610988677)) (node (lf 16040452267) (lf 15033172054) (lf 16040452267) (lf 16040452267)) (node (lf 16040714443) (lf 116555078352980) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 6125057704176870785044) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 123154362794024) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 6845808680) (lf 12953526455) (lf 12953526455)) (node (lf 66526426882133) (lf 1103466581033435156) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162371) (lf 972859988790345750) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293663) (lf 954873081225707592) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557171377) (lf 9150611975841031946284) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195679) (lf 134702523793446) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375405) (lf 7305658340891777351716) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3375457) (lf 8560262121186212380714) (lf 1335435)) (node (lf 6862972516324592599178) (lf 128654404042796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119310502125765) (lf 9150639005135377612858) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731273269289) (lf 6125012663782550487052) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302667) (lf 12214255627) (lf 8560289168072744091736) (lf 1302667)) (node (lf 12953460909) (lf 136354743648356) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 119853613269078) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 101165002522644) (lf 2023603) (lf 2023603))) (node (node (lf 12416458903) (lf 1008900883591462956) (lf 12416458903) (lf 12416458903)) (node (lf 103916399583387) (lf 7379517379178834346028) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272265) (lf 1103469879702585366) (lf 15101272265) (lf 15101272265)) (node (lf 3260681) (lf 6494019610548032061466) (lf 3260681) (lf 3260681))) (node (node (lf 2886000675) (lf 116557561380948) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 8043645207327418089526) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738600517712) (lf 134701583564842) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 7969786163542802956324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630814725) (lf 3539303) (lf 891817192172601406) (lf 4630814725)) (node (lf 97318390292645) (lf 12482953274) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 1053947873035206720) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176132714901618730) (lf 7010510422517748121612) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 401425) (lf 14630469643) (lf 401425) (lf 401425)) (node (lf 3422855189) (lf 100061329932328) (lf 3422855189) (lf 3422855189)) (node (lf 48933972254741) (lf 9150612001129799385178) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130743) (lf 1071938082557263892) (lf 16712130743) (lf 16712130743))) (node (node (lf 85232590957989897410068490) (lf 100064618659894) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211759) (lf 8043645201829859950636) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610379350219) (lf 134702523695130) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 6494001599448057430048) (lf 3227925) (lf 3227925))) (node (node (lf 3020234789) (lf 125353386082390) (lf 3020234789) (lf 3020234789)) (node (lf 13490495683) (lf 954863183406465078) (lf 13490495683) (lf 13490495683)) (node (lf 7181492323) (lf 16443179088) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 8560181053094384680996) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3539315) (lf 127555697705040) (lf 1138699)) (node (lf 3288719403) (lf 116561655005256) (lf 3288719403) (lf 3288719403)) (node (lf 14765605004) (lf 1008916274136924232) (lf 14765605004) (lf 14765605004)) (node (lf 1648378493627121710) (lf 891789697402585100) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 10403094675) (lf 16644137080) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1008911876090232872) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587159) (lf 1103464381473275916) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007725) (lf 6272640665065582018582) (lf 1007725) (lf 1007725))) (node (node (lf 6375596059) (lf 1026922978682372154) (lf 6375596059) (lf 6375596059)) (node (lf 12819325103) (lf 9150539918246993887276) (lf 12819325103) (lf 12819325103)) (node (lf 15101305051) (lf 1103473179177041956) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 1044936279357980704) (lf 3277089) (lf 3277089))) (node (node (lf 56628003282983) (lf 1053965465221333003) (lf 56628003282983) (lf 56628003282983)) (node (lf 1630279) (lf 1026920777444524086) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 134703462613062) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162443) (lf 909828290939273254) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 1044926379995037734) (lf 548883)) (node (lf 10920940892388331929636) (lf 15704342568) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436416071) (lf 1026922976333447226) (lf 5436416071) (lf 5436416071)) (node (lf 61029808136231) (lf 7231790286609372577804) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385041) (lf 9060024331) (lf 999907975236288582) (lf 385041)) (node (lf 1450033) (lf 16643981398) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 8634058127770183745620) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007699) (lf 7969732111551181389844) (lf 1007699) (lf 1007699))) (node (node (lf 1252047977422446610) (lf 125353654517800) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 136352328261814) (lf 119853613269032) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287332425) (lf 1103475377126588436) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 828750302701420570) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225552) (lf 1008916276754251848) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 869299194305118368) (lf 7379535399074901999670) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 14967070879) (lf 891803993939427366) (lf 14967070879) (lf 14967070879)) (node (lf 3522861) (lf 8560036937906308562980) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3514795) (lf 1044936280431722544) (lf 1597603)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258756) (lf 900825485436059712) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66527500509225) (lf 6051252709085342334988) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433735) (lf 12483387450) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 819749693805658152) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 123152148201558) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 7305793440084505690132) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14563942549) (lf 837769590141796363) (lf 14563942549) (lf 14563942549)) (node (lf 102816351084699) (lf 8264961094718503436332) (lf 102816351084699) (lf 102816351084699)) (node (lf 1794139) (lf 1103478675795738646) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 909828290133966874) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 1008922874092453972) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 9150449851752004452406) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212065) (lf 134702523875376) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 891813892295540772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3457387) (lf 891820490707484740) (lf 11074183301)) (node (lf 95119232770189) (lf 12483084346) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772246211) (lf 9150566950839874437184) (lf 15772246211) (lf 15772246211)) (node (lf 129207851638955) (lf 7010528436916257636364) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 15033524320) (lf 5436219409) (lf 5436219409)) (node (lf 20669825044) (lf 1053942375476805672) (lf 20669825044) (lf 20669825044)) (node (lf 12544200348022960848916) (lf 1026943867188707424) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 206716307161192) (lf 7305604289999667413014) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073868947) (lf 900822189384204346) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 900814489246040108) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245066955) (lf 1103500666297057306) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 747685504442744864) (lf 3227927) (lf 3227927))) (node (node (lf 6778298373) (lf 136348770959446) (lf 6778298373) (lf 6778298373)) (node (lf 15369543875) (lf 1008906378532274230) (lf 15369543875) (lf 15369543875)) (node (lf 15772459235) (lf 134706147819630) (lf 15772459235) (lf 15772459235)) (node (lf 3178821) (lf 8560289139485441769508) (lf 3178821) (lf 3178821)))) (node (node (node (lf 614411) (lf 3424633) (lf 1044957171689521246) (lf 614411)) (node (lf 3154468903) (lf 125357748158536) (lf 3154468903) (lf 3154468903)) (node (lf 5436465227) (lf 1117002666804428872) (lf 5436465227) (lf 5436465227)) (node (lf 16040943823) (lf 972854491232206860) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013723795) (lf 102263641554984) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1008916274136809512) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470535) (lf 1103473177566429196) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007261) (lf 747680006884605974) (lf 2007261) (lf 2007261))) (node (node (lf 10805829787) (lf 102263910350906) (lf 10805829787) (lf 10805829787)) (node (lf 7084410014100092207262) (lf 1053936877918928940) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843421) (lf 134702523777060) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 7969885240535582031904) (lf 3162407) (lf 3162407))) (node (node (lf 10847144907794660253730) (lf 125353386098788) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 56630687948871) (lf 1116992771199909942) (lf 56630687948871) (lf 56630687948871)) (node (lf 13134550210374361710628) (lf 1103512763877933126) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3178833) (lf 1044936279760633894) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7969786166841337839658) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 105564659515436) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874309) (lf 8412697184591615311930) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118569510) (lf 7969660049559096819724) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 647199) (lf 123154362793995) (lf 8560289158177139441734) (lf 647199)) (node (lf 26941055115281) (lf 128657491050586) (lf 26941055115281) (lf 26941055115281)) (node (lf 1513262256791076880) (lf 9150593983432754987092) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 679987) (lf 7010510426915794632724) (lf 679987) (lf 679987))) (node (node (lf 10671546515) (lf 128649974317067) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957909034) (lf 1053965465221333032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12691792317210438565960) (lf 1103490770289606676) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3318163) (lf 738675006653104154) (lf 3318163) (lf 3318163))) (node (node (lf 12953329809) (lf 109960223309896) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 8264979114614571089974) (lf 1597507) (lf 1597507)) (node (lf 53332690051105) (lf 1103503965637296166) (lf 53332690051105) (lf 53332690051105)) (node (lf 3309873) (lf 7453250307880231714852) (lf 3309873) (lf 3309873)))) (node (node (node (lf 172037) (lf 3424613) (lf 7969876242132420296752) (lf 172037)) (node (lf 59926403964965) (lf 123157516910646) (lf 59926403964965) (lf 59926403964965)) (node (lf 127557845983430) (lf 8412670166292385923136) (lf 127557845983430) (lf 127557845983430)) (node (lf 16712016073) (lf 6272631652368769122316) (lf 16712016073) (lf 16712016073))) (node (node (lf 1695919) (lf 13422362635) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 94563771711528) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1117018059967332438) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 7969885233938512265236) (lf 2023543) (lf 2023543))) (node (node (lf 118757994446996) (lf 900819990360948790) (lf 118757994446996) (lf 118757994446996)) (node (lf 846779546229620890) (lf 9150404810258172526636) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 52232909840411) (lf 1103490770423824406) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 8560289133987883630618) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 116557293076564) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 8265042165009354391606) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976714764448) (lf 134701986218032) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3506491) (lf 1044936279626416164) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1368199) (lf 3309935) (lf 108863999836230) (lf 1368199)) (node (lf 103915728511117) (lf 116561118134336) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634058124478159274122) (lf 1053947873035337792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 129207784521898) (lf 7969759128750899150860) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 96767761850508) (lf 1106022) (lf 96767761850508) (lf 96767761850508)) (node (lf 30239992635415) (lf 102260353220648) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510599237829) (lf 9150639026026098540640) (lf 121510599237829) (lf 121510599237829)) (node (lf 136904835801273) (lf 7305631311597431685142) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618172539877081226) (lf 102263641784378) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 900814490319781932) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867162) (lf 134702523744288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162395) (lf 7453250305681208459296) (lf 3162395) (lf 3162395))) (node (node (lf 94569074278532) (lf 1026940571136852058) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495621) (lf 1116992771199778870) (lf 13490495621) (lf 13490495621)) (node (lf 15772442787) (lf 1103500668712976446) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 8560054953404329705510) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1663115) (lf 3539321) (lf 8560181067388035842110) (lf 1663115)) (node (lf 7449468967) (lf 14227783764) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 6124994653782087483412) (lf 16040943823) (lf 16040943823))) (node (node (lf 7748434236364146507923) (lf 109960223064104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 981901273039798312) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907479) (lf 1103489670241091596) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577847519) (lf 8560054944608236683286) (lf 16577847519) (lf 16577847519))) (node (node (lf 10671579287) (lf 1116994971229945914) (lf 10671579287) (lf 10671579287)) (node (lf 175926223028256) (lf 981879283612598316) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 1103492970386636836) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326247) (lf 972865486348484640) (lf 3326247) (lf 3326247))) (node (node (lf 819750800901554310) (lf 136348502524006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504854511682) (lf 864793389882146874) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108474425509) (lf 134705073340496) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293521) (lf 8560145025396877279270) (lf 3293521) (lf 3293521)))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 7969885243834116915238) (lf 155653)) (node (lf 26940786663461) (lf 13422362664) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646665) (lf 900822186901176378) (lf 1646665) (lf 1646665)) (node (lf 1099004218327990436) (lf 5903624713299868942348) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1206988890263601156) (lf 3416479) (lf 8560181070686570725444) (lf 1206988890263601156)) (node (lf 16040468655) (lf 128657088397396) (lf 16040468655) (lf 16040468655)) (node (lf 7449862223) (lf 9150639012831959007304) (lf 7449862223) (lf 7449862223)) (node (lf 15973810352) (lf 693635711844433940) (lf 15973810352) (lf 15973810352))) (node (node (lf 14295408787) (lf 5771689995) (lf 14295408787) (lf 14295408787)) (node (lf 9076626847213796245654) (lf 1117009263874179112) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1103509461450686476) (lf 1777753) (lf 1777753)) (node (lf 16510730430) (lf 891795194960723990) (lf 16510730430) (lf 16510730430))) (node (node (lf 14966841503) (lf 1008911878707740736) (lf 14966841503) (lf 14966841503)) (node (lf 106115691389105) (lf 8634085127377715462188) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393488019486) (lf 1103512761596231716) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260715) (lf 6272640672762163413028) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335431) (lf 3162463) (lf 8781541985277836836906) (lf 1335431)) (node (lf 102816082649251) (lf 123156845821996) (lf 102816082649251) (lf 102816082649251)) (node (lf 7047094345) (lf 8634103149472806371386) (lf 7047094345) (lf 7047094345)) (node (lf 57731273498665) (lf 6272568601973985820684) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1302673) (lf 11543085067) (lf 1044953867785797712) (lf 1302673)) (node (lf 11879702701) (lf 136354475212896) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1117009263874326612) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 7305703368091958116372) (lf 2007219) (lf 2007219))) (node (node (lf 10805764245) (lf 837764098019508268) (lf 10805764245) (lf 10805764245)) (node (lf 105016045559963) (lf 1117021358502264872) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564368585) (lf 1103509461987557396) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 7305658335394219212826) (lf 3178761) (lf 3178761))) (node (node (lf 1335331) (lf 1117002668079775816) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 7379562420672666271798) (lf 5033746499) (lf 5033746499)) (node (lf 53332555800609) (lf 1103489672254357546) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473717) (lf 7231916400593078714404) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 972874282441506864) (lf 4630618117)) (node (lf 11068532859376786292772) (lf 105565599039546) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12175328513094792527882) (lf 1008911876090413120) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 109412288176133265261609002) (lf 8781388846397831544844) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288473613) (lf 1106006) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 837769590141796392) (lf 12550824099) (lf 12550824099)) (node (lf 51132995624981) (lf 9150593986731289870426) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 972858889278717972) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404224882845061103626) (lf 1008906378532012043) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565801365676) (lf 9150422824656682041388) (lf 105565801365676) (lf 105565801365676)) (node (lf 104576584816600607743361050) (lf 1103509462121775126) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293455) (lf 7969732118148251156512) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 123154362794070) (lf 1351717) (lf 1351717)) (node (lf 11953868501719538221060) (lf 8043735279319965663286) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 6913040483) (lf 134703329247300) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 891802891542118436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188989886728896516) (lf 3424627) (lf 1071967774337515594) (lf 1188989886728896516)) (node (lf 846771849111306380) (lf 12885737536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14765605060) (lf 954873079011115080) (lf 14765605060) (lf 14765605060)) (node (lf 61030076833871) (lf 891813890684928012) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1812127763) (lf 15704612970) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 954868679756480552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9002984002601856041108) (lf 16443179131) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007723) (lf 6493992586751244533782) (lf 1007723) (lf 1007723))) (node (node (lf 6375612447) (lf 981886982677020730) (lf 6375612447) (lf 6375612447)) (node (lf 105015911309487) (lf 8412670155297269645356) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510321755) (lf 1103503965234642976) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 909828290536620064) (lf 3178785) (lf 3178785))) (node (node (lf 125355869642884) (lf 1026943867054456843) (lf 125355869642884) (lf 125355869642884)) (node (lf 15369543813) (lf 1008906378935009334) (lf 15369543813) (lf 15369543813)) (node (lf 59930162520133) (lf 1103500669115629636) (lf 59930162520133) (lf 59930162520133)) (node (lf 3408201) (lf 855785095410728998) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 8560199068592405823526) (lf 286731)) (node (lf 3288670245) (lf 15033172008) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 8412670162993851039802) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616103) (lf 6493920523659648335884) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774698310208405636) (lf 3539325) (lf 909835981749305414) (lf 774698310208405636)) (node (lf 12819226791) (lf 15301640278) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 1053958868151484500) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 6493992585651732906004) (lf 974931) (lf 974931))) (node (node (lf 47832446984211) (lf 123151745089547) (lf 47832446984211) (lf 47832446984211)) (node (lf 136902151184567) (lf 128649974693928) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287348809) (lf 1103469879568367636) (lf 53332287348809) (lf 53332287348809)) (node (lf 3187075) (lf 1044917583902015510) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 109960223178824) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115557105825) (lf 1053936877919060012) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321423) (lf 101166210834470) (lf 15101321423) (lf 15101321423)) (node (lf 3391789) (lf 747687703466000420) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3408225) (lf 891813893100847152) (lf 1597579)) (node (lf 8633859947400709554314) (lf 136350985551916) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738633) (lf 6272586616372495335436) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433739) (lf 12214951990) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 15704342630) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 1053962166686400598) (lf 5839151123) (lf 5839151123)) (node (lf 1859795) (lf 972878684514615316) (lf 1859795) (lf 1859795))) (node (node (lf 14563942551) (lf 1008900880973791243) (lf 14563942551) (lf 14563942551)) (node (lf 105015911276715) (lf 7822239236948668891180) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711950553) (lf 1103472078725873686) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 828755800259641370) (lf 3293449) (lf 3293449))) (node (node (lf 3422871587) (lf 981901276059746388) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 8265006136212335362102) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600517664) (lf 1103500667370799146) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408183) (lf 8560081973902582349860) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3359083) (lf 909831590682116158) (lf 10000375941)) (node (lf 103915728511147) (lf 119859250413626) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 1116998268757917760) (lf 14698537163) (lf 14698537163)) (node (lf 131407411962059) (lf 8560036924712169029644) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 663569) (lf 14630871130) (lf 663569) (lf 663569)) (node (lf 20669939748) (lf 981884780365135912) (lf 20669939748) (lf 20669939748)) (node (lf 51132995510293) (lf 1053962166686498906) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023607) (lf 8560262109091584475156) (lf 2023607) (lf 2023607))) (node (node (lf 102815008776339) (lf 1116992772206690358) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738356211743) (lf 864785693300752428) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610379350171) (lf 1103486372645683226) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277077) (lf 828753601639006240) (lf 3277077) (lf 3277077))) (node (node (lf 55528357437477) (lf 125353654517846) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111478853827) (lf 8634031089679745056822) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913024035) (lf 134704671424600) (lf 6913024035) (lf 6913024035)) (node (lf 3506497) (lf 972867685371740196) (lf 3506497) (lf 3506497)))) (node (node (node (lf 106507) (lf 3252619) (lf 130854232637520) (lf 106507)) (node (lf 3288719399) (lf 13422477384) (lf 3288719399) (lf 3288719399)) (node (lf 120959836651660) (lf 1026930672914841672) (lf 120959836651660) (lf 120959836651660)) (node (lf 1648378493358686254) (lf 7969885229540465754124) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12013707411) (lf 94567328481320) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1116998268757737512) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721031) (lf 1103466580496564236) (lf 52232775721031) (lf 52232775721031)) (node (lf 1007709) (lf 6494001593950499291158) (lf 1007709) (lf 1007709))) (node (node (lf 4228112407) (lf 1026922976333217803) (lf 4228112407) (lf 4228112407)) (node (lf 12819325087) (lf 981879282807259180) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 747687706351681572) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 7305793446681575456800) (lf 3195173) (lf 3195173))) (node (node (lf 56628540153895) (lf 1117015861950873696) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 8634103147273783115830) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930162274341) (lf 1103500669249847366) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195211) (lf 101166210482214) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548899) (lf 3178841) (lf 8560262118987189125158) (lf 548899)) (node (lf 1400875) (lf 16643981352) (lf 1400875) (lf 1400875)) (node (lf 5973286983) (lf 102261427191866) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 7305577262904345001996) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253963) (lf 100064618266635) (lf 1044943972181082182) (lf 253963)) (node (lf 26941189365801) (lf 123159932829786) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750363153) (lf 9150566961834990714964) (lf 53331750363153) (lf 53331750363153)) (node (lf 1007667) (lf 8560027921910960783380) (lf 1007667) (lf 1007667))) (node (node (lf 1252047979033059346) (lf 9060532264) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 1531963) (lf 1053962166686400552) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 134702523645972) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 8560009910810986151962) (lf 3260675) (lf 3260675))) (node (node (lf 12953329823) (lf 1008916277022687304) (lf 12953329823) (lf 12953329823)) (node (lf 869299194305052832) (lf 7822257256844736544822) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1008928926708908190) (lf 1103492970520854566) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 6494019616045590200356) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 1071957878195994672) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 116560447045686) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303684) (lf 8633977051981774651456) (lf 118760746303684) (lf 118760746303684)) (node (lf 16712016101) (lf 6272613637970259607564) (lf 16712016101) (lf 16712016101))) (node (node (lf 1695879) (lf 12886007872) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 837764092583575592) (lf 450611) (lf 450611)) (node (lf 14295916739) (lf 1053965465221333078) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 882786896194338836) (lf 2040053) (lf 2040053))) (node (node (lf 14564139157) (lf 837769595577647158) (lf 14564139157) (lf 14564139157)) (node (lf 855787295844221098) (lf 8412535047308448284716) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 51133398278219) (lf 134702523662358) (lf 51133398278219) (lf 51133398278219)) (node (lf 3244301) (lf 891797393983979546) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 1026937272333533268) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 7822320307239519846454) (lf 15235342531) (lf 15235342531)) (node (lf 123710025179297) (lf 1103486374122078256) (lf 123710025179297) (lf 123710025179297)) (node (lf 3391803) (lf 101166076264484) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3539307) (lf 107764488208452) (lf 13221666949)) (node (lf 103915460059277) (lf 128655343566906) (lf 103915460059277) (lf 103915460059277)) (node (lf 15772377291) (lf 8412724209487914467392) (lf 15772377291) (lf 15772377291)) (node (lf 130857656139978) (lf 7305676342096147333132) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 10805715085) (lf 15301927012) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 1116992771199516712) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429617172) (lf 9150612004428334268512) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 206716307161176) (lf 7969687076654419230742) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 837756402512576650) (lf 954865384644313146) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691405487) (lf 8043681230626878980140) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610245066907) (lf 1103472079396962336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 7969741125347505913888) (lf 3277079) (lf 3277079))) (node (node (lf 88255274378863047984037892) (lf 1008926169741606923) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 1026920777310191670) (lf 125908377182403) (lf 125908377182403)) (node (lf 15369789635) (lf 1103490773108179006) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 8781695104366632828964) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155211) (lf 3449251) (lf 1071984267011932264) (lf 1155211)) (node (lf 4228243499) (lf 13422608456) (lf 4228243499) (lf 4228243499)) (node (lf 5436465223) (lf 981894676775387208) (lf 5436465223) (lf 5436465223)) (node (lf 16040943791) (lf 1044912086343876620) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 102258474024971) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1026930672914726952) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232641470487) (lf 1103475376589717516) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007229) (lf 8191102048734865047574) (lf 2007229) (lf 2007229))) (node (node (lf 10805829783) (lf 1053944576446644282) (lf 10805829783) (lf 10805829783)) (node (lf 1581121) (lf 1116987273641639980) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 1103486373316771876) (lf 1810645) (lf 1810645)) (node (lf 3227943) (lf 8191246169420499304480) (lf 3227943) (lf 3227943))) (node (node (lf 10847144912192706764834) (lf 125353654534244) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12027664488512367419458) (lf 9150639002936354357302) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 13134568224772871192612) (lf 134703731048522) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211601) (lf 1071957877524906022) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8560081977201117233194) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 109962706092076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436416069) (lf 981886980193992762) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 8191020978444014092300) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 647215) (lf 1105960) (lf 999910174259544138) (lf 647215)) (node (lf 91880723694654925561987088) (lf 136354072559706) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 1026937270118940756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13651140118577370775602) (lf 7305658332095684329492) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12282159251) (lf 136348502523944) (lf 12282159251) (lf 12282159251)) (node (lf 11585104751532957909018) (lf 1117015860944044072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709622493385) (lf 1103492969312894996) (lf 123709622493385) (lf 123709622493385)) (node (lf 3350935) (lf 7969732114849716273178) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 109960491745352) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 8412553067204515938358) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018385) (lf 999890384996515878) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 7969759141945038684196) (lf 3326257) (lf 3326257)))) (node (node (node (lf 303109) (lf 3457381) (lf 891809488611885104) (lf 303109)) (node (lf 26941055082509) (lf 125356540198966) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557845983428) (lf 954868680964603968) (lf 127557845983428) (lf 127557845983428)) (node (lf 136355080077512) (lf 7010501415318493364236) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 7600842271574581133446) (lf 13422911560) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405347) (lf 981879282806915112) (lf 3691405347) (lf 3691405347)) (node (lf 981901281160872082) (lf 128649974825046) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147495) (lf 8191246162823429537812) (lf 8121147495) (lf 8121147495))) (node (node (lf 118759605059732) (lf 954863185621057590) (lf 118759605059732) (lf 118759605059732)) (node (lf 855786745484361882) (lf 7379535393577343860780) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 50033349713947) (lf 1103492969447112726) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 6125057710773940551712) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 1053958870097805396) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 900819987877920822) (lf 1613893) (lf 1613893)) (node (lf 123709958095008) (lf 1103500667773452336) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1630343) (lf 3342703) (lf 972886383511928902) (lf 1630343)) (node (lf 103915460010125) (lf 12885606464) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832722117) (lf 9150639008433912496192) (lf 14832722117) (lf 14832722117)) (node (lf 7315742821) (lf 8191120057635816423436) (lf 7315742821) (lf 7315742821))) (node (node (lf 1204243) (lf 835595) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 981886979388424232) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307415701) (lf 1117018059967348836) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121531563521933528) (lf 720658409120333846) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302559) (lf 102260353220619) (lf 1302559) (lf 1302559)) (node (lf 106115691372703) (lf 8633977040986658373676) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253801626) (lf 1103486373048336416) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195163) (lf 8560054950105794822176) (lf 3195163) (lf 3195163))) (node (node (lf 125355869642914) (lf 119855827959898) (lf 125355869642914) (lf 125355869642914)) (node (lf 125908377215173) (lf 8265123229802647207990) (lf 125908377215173) (lf 125908377215173)) (node (lf 1053967672365564066) (lf 1103503967247908926) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3227975) (lf 828759099599880230) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 3187075) (lf 972881979022901310) (lf 1155085)) (node (lf 7449600047) (lf 119860995244116) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 8634103157169387765832) (lf 6375989323) (lf 6375989323)) (node (lf 16040927409) (lf 7305586274501646270484) (lf 16040927409) (lf 16040927409))) (node (node (lf 1220629) (lf 109960491499560) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 1008922871206674472) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 1103490769752735756) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577847487) (lf 7305703369191469744150) (lf 16577847487) (lf 16577847487))) (node (node (lf 12819095707) (lf 1116994971498381370) (lf 12819095707) (lf 12819095707)) (node (lf 1441187619047604256) (lf 8634058105779951190060) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690001999) (lf 134701180911652) (lf 53332690001999) (lf 53332690001999)) (node (lf 3457321) (lf 999887084515360800) (lf 3457321) (lf 3457321))) (node (node (lf 95668720124038) (lf 11543085096) (lf 95668720124038) (lf 95668720124038)) (node (lf 927851487757353094) (lf 8633941019886220738618) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 125909316706469) (lf 134705744511056) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 7305793449980110340134) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 8191246172719034187814) (lf 286725)) (node (lf 2751782949) (lf 14227767336) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 8633977048683239768122) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099005867796758692) (lf 6051198665889813790732) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 9731940485) (lf 3441021) (lf 972885277557784644) (lf 9731940485)) (node (lf 11745452199) (lf 136353669906516) (lf 11745452199) (lf 11745452199)) (node (lf 13893198023) (lf 1008922871206690900) (lf 13893198023) (lf 13893198023)) (node (lf 1900720) (lf 7305631310497920057364) (lf 1900720) (lf 1900720))) (node (node (lf 14295408773) (lf 119855827861544) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651826838) (lf 119852807929896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 1103512759985618956) (lf 53332287348821) (lf 53332287348821)) (node (lf 16510599358) (lf 7969885235038023893014) (lf 16510599358) (lf 16510599358))) (node (node (lf 8191210140627843104918) (lf 105562176798784) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389089) (lf 9150593961442522431532) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195727) (lf 1103475378334548006) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597575) (lf 3318163) (lf 909820588586516522) (lf 1597575)) (node (lf 129205167055019) (lf 125355869110316) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047159881) (lf 1053944574500454458) (lf 7047159881) (lf 7047159881)) (node (lf 66527500755017) (lf 8559964867118130970636) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1433745) (lf 11543863340) (lf 1071975465952673872) (lf 1433745)) (node (lf 12953460911) (lf 15301656676) (lf 12953460911) (lf 12953460911)) (node (lf 5704933395) (lf 9150639019429028773972) (lf 5704933395) (lf 5704933395)) (node (lf 2023651) (lf 792714903646765076) (lf 2023651) (lf 2023651))) (node (node (lf 12416376981) (lf 954857684640038923) (lf 12416376981) (lf 12416376981)) (node (lf 103916399648939) (lf 6863008545114027376684) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885013) (lf 1103512760522489876) (lf 16711885013) (lf 16711885013)) (node (lf 3211529) (lf 747682205907861530) (lf 3211529) (lf 3211529))) (node (node (lf 2617548835) (lf 116557292945492) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 7822284278442500816950) (lf 6644359235) (lf 6644359235)) (node (lf 53332555735073) (lf 1103490771766001706) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 7305703376888051138596) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 999895880608383024) (lf 2483200005)) (node (lf 11068532857727317475340) (lf 109963645616186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12175328519692063694858) (lf 1026926274868330560) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 109412288176133265261412394) (lf 6272640659568023879692) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 704523) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 864791188308672552) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 1026940568653824090) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 999880487445594132) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033136959498) (lf 1026920777309929483) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1564735) (lf 7822284272944942678060) (lf 1564735) (lf 1564735)) (node (lf 104576584825607806998102042) (lf 1103512760656707606) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326223) (lf 8560027928508030550048) (lf 3326223) (lf 3326223))) (node (node (lf 2751766563) (lf 123151745466379) (lf 2751766563) (lf 2751766563)) (node (lf 11953940559313576148996) (lf 8265096208204882935862) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181475939) (lf 134703463465030) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 7969885242734605287460) (lf 3375425) (lf 3375425)))) (node (node (node (lf 145140367032324) (lf 3473779) (lf 118759604551760) (lf 145140367032324)) (node (lf 846773498580074636) (lf 128655746220096) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 120959836651660) (lf 8634031099575349706824) (lf 120959836651660) (lf 120959836651660)) (node (lf 1648378493627318318) (lf 972878683977744396) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 5570224147) (lf 16644104312) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091763) (lf 105558888153128) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002017000365523092) (lf 134704670924888) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007707) (lf 828752501456273430) (lf 1007707) (lf 1007707))) (node (node (lf 2080595991) (lf 1008908580172857402) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309471) (lf 954857685848326188) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241869909) (lf 1103509462792863776) (lf 6241869909) (lf 6241869909)) (node (lf 3211553) (lf 101165807829024) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 123154362843232) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 8634085132875273601078) (lf 125908377182341) (lf 125908377182341)) (node (lf 59930162520101) (lf 1103509465208782916) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457353) (lf 882806693175001126) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 972868784883367974) (lf 548875)) (node (lf 7046766629) (lf 15301640232) (lf 7046766629) (lf 7046766629)) (node (lf 48933703852103) (lf 954865382429720634) (lf 48933703852103) (lf 48933703852103)) (node (lf 57731273252903) (lf 828743704692031500) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 139275) (lf 3383707) (lf 8191264204709729747014) (lf 139275)) (node (lf 16040452263) (lf 835670) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 1117009263874195540) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 7305649324896429572116) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 125353386082344) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622839) (lf 136347495612456) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769431) (lf 1103472078591655956) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 8560289131788860375062) (lf 3195139) (lf 3195139))) (node (node (lf 1297071879269629968) (lf 981894678989979720) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 106115288670369) (lf 9150638997438796218412) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 1103486373450989606) (lf 15101321375) (lf 15101321375)) (node (lf 3440941) (lf 7969741127546529169444) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3440993) (lf 909828291610361904) (lf 1335443)) (node (lf 8633913991695816810634) (lf 102266795671606) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 128107668906183) (lf 900825484362317888) (lf 128107668906183) (lf 128107668906183)) (node (lf 66527500738601) (lf 828747003226963980) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1695883) (lf 12483354682) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 16643981414) (lf 12953460881) (lf 12953460881)) (node (lf 6107586627) (lf 1117012562409111638) (lf 6107586627) (lf 6107586627)) (node (lf 1859763) (lf 7305766418486741418004) (lf 1859763) (lf 1859763))) (node (node (lf 14564139159) (lf 1026915279751708683) (lf 14564139159) (lf 14564139159)) (node (lf 105015911276699) (lf 819749695953223724) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711885001) (lf 1103473178237517846) (lf 16711885001) (lf 16711885001)) (node (lf 3326217) (lf 7453250302382673575962) (lf 3326217) (lf 3326217))) (node (node (lf 6644097059) (lf 981901273039798283) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 864791190858891318) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738332016672) (lf 1103509463463952426) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3424567) (lf 855785095276511268) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3391851) (lf 972881985465417790) (lf 11074117765)) (node (lf 97318390292621) (lf 123157785346106) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772278987) (lf 8412697187890150195264) (lf 15772278987) (lf 15772278987)) (node (lf 131407411962027) (lf 6494019602851450667020) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 15033491552) (lf 3288604689) (lf 3288604689)) (node (lf 20669939732) (lf 1008906378532012072) (lf 20669939732) (lf 20669939732)) (node (lf 12544200349672429731908) (lf 1117012562409209946) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2039929) (lf 6125012669280108625942) (lf 2039929) (lf 2039929))) (node (node (lf 120407194820755) (lf 900822189115768890) (lf 120407194820755) (lf 120407194820755)) (node (lf 11732417495893935505438) (lf 9150449846254446313516) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 121510733439131) (lf 1103489671180615706) (lf 121510733439131) (lf 121510733439131)) (node (lf 3162391) (lf 7010510433512864399392) (lf 3162391) (lf 3162391))) (node (node (lf 6778331173) (lf 9060532310) (lf 6778331173) (lf 6778331173)) (node (lf 125907571876035) (lf 9150539923744552026166) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181459523) (lf 134705074077790) (lf 7181459523) (lf 7181459523)) (node (lf 3522881) (lf 1044925280483409956) (lf 3522881) (lf 3522881)))) (node (node (node (lf 221195) (lf 3375481) (lf 1044953873154637912) (lf 221195)) (node (lf 4228259887) (lf 119860189937736) (lf 4228259887) (lf 4228259887)) (node (lf 14765555852) (lf 109958008586312) (lf 14765555852) (lf 14765555852)) (node (lf 13503516619794991923246) (lf 8191246158425383026700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 100064618266664) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091735) (lf 954873077803057192) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775720983) (lf 1103469879031496716) (lf 52232775720983) (lf 52232775720983)) (node (lf 893021) (lf 828753600967917590) (lf 893021) (lf 893021))) (node (node (lf 6375596055) (lf 1026922978950807610) (lf 6375596055) (lf 6375596055)) (node (lf 12819292335) (lf 1008900880974135340) (lf 12819292335) (lf 12819292335)) (node (lf 1810651) (lf 1103475378200330276) (lf 1810651) (lf 1810651)) (node (lf 3227941) (lf 882793493264105504) (lf 3227941) (lf 3227941))) (node (node (lf 56628540203047) (lf 1117015860944044043) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687899719) (lf 9150611981338590085174) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134568226422340206660) (lf 1103503967784779846) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3244363) (lf 972878685722574886) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 9518817198302440800260) (lf 3277145) (lf 8560289140584953397286) (lf 9518817198302440800260)) (node (lf 58827831877675) (lf 100067101294636) (lf 58827831877675) (lf 58827831877675)) (node (lf 7047028807) (lf 1053944574500323386) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 7453151215494289850380) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 109960223064075) (lf 8191327255104513048646) (lf 385035)) (node (lf 35737416622121) (lf 125358956118106) (lf 35737416622121) (lf 35737416622121)) (node (lf 12396644407632502259728) (lf 8412724220483030745172) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 811091) (lf 6494001592850987663380) (lf 811091) (lf 811091))) (node (node (lf 1252047979033116695) (lf 9328967720) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 34638576115755) (lf 1117012562409111592) (lf 34638576115755) (lf 34638576115755)) (node (lf 66526426865737) (lf 1103486372243030036) (lf 66526426865737) (lf 66526426865737)) (node (lf 3285391) (lf 6125057707475405668378) (lf 3285391) (lf 3285391))) (node (node (lf 15100813471) (lf 1026930675263766600) (lf 15100813471) (lf 15100813471)) (node (lf 869299194036617376) (lf 837769592020877366) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1843297) (lf 134701315129382) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 7010528450110397169700) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3375461) (lf 7969849220534656024624) (lf 1089541)) (node (lf 26941055131661) (lf 12214517814) (lf 26941055131661) (lf 26941055131661)) (node (lf 127556839325892) (lf 954868679890862144) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638241481) (lf 7305631306099873546252) (lf 15638241481) (lf 15638241481))) (node (node (lf 1433759) (lf 12885426187) (lf 1433759) (lf 1433759)) (node (lf 483379) (lf 864785690750451752) (lf 483379) (lf 483379)) (node (lf 14295916691) (lf 1117015860944044118) (lf 14295916691) (lf 14295916691)) (node (lf 2007269) (lf 7453376399873705295892) (lf 2007269) (lf 2007269))) (node (node (lf 14564139169) (lf 864791193073483830) (lf 14564139169) (lf 14564139169)) (node (lf 855787295844221082) (lf 819749697026965548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 51133398278171) (lf 1103486372377247766) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260685) (lf 1044919782925271066) (lf 3260685) (lf 3260685))) (node (node (lf 15235063971) (lf 1026937269984591883) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 900819986804178998) (lf 14161633475) (lf 14161633475)) (node (lf 123709890961569) (lf 1103490772168654896) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440955) (lf 972878685588357156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 972885284000301124) (lf 13221798021)) (node (lf 103915728511141) (lf 136351925076026) (lf 103915728511141) (lf 103915728511141)) (node (lf 129207314800843) (lf 1008911876493148224) (lf 129207314800843) (lf 129207314800843)) (node (lf 130857656139946) (lf 7453250294686092181516) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 11879456909) (lf 15301640203) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 900822184887795752) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311307530389) (lf 1053965465221382240) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307046488) (lf 8559982887014198624278) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 981871590588432522) (lf 954865381221548043) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691405471) (lf 8265042159511796252716) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245001371) (lf 1103473178908606496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 8191102054232423186464) (lf 3293463) (lf 3293463))) (node (node (lf 125905692565667) (lf 1026940570868416602) (lf 125905692565667) (lf 125905692565667)) (node (lf 14295834821) (lf 100062403936310) (lf 14295834821) (lf 14295834821)) (node (lf 15369789603) (lf 1103492972131467326) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 828755801064947750) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1269899) (lf 3473785) (lf 891817185193279550) (lf 1269899)) (node (lf 7449468971) (lf 128656283091016) (lf 7449468971) (lf 7449468971)) (node (lf 6376005711) (lf 1008916274539659336) (lf 6376005711) (lf 6376005711)) (node (lf 1958095) (lf 8560262104693537964044) (lf 1958095) (lf 1958095))) (node (node (lf 12013756563) (lf 102263909990440) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 1117002666804314152) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 134702523580428) (lf 47834326425623) (lf 47834326425623)) (node (lf 1810621) (lf 8560036930209727168534) (lf 1810621) (lf 1810621))) (node (node (lf 12819112095) (lf 1053944574500093963) (lf 12819112095) (lf 12819112095)) (node (lf 35738356162593) (lf 8265123224305089069100) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 1103489671851704356) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 8560181050895361425440) (lf 3260711) (lf 3260711))) (node (node (lf 10847144912193109426215) (lf 1053967666190827620) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12027736546106405347394) (lf 864793388808405050) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 13134568226422339960868) (lf 1103500669518282826) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3244369) (lf 7305766428382346068006) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 7453376411968333201450) (lf 1335429)) (node (lf 102816082665643) (lf 116559775957036) (lf 102816082665643) (lf 102816082665643)) (node (lf 5973286981) (lf 8634058113476532584506) (lf 5973286981) (lf 5973286981)) (node (lf 1908841) (lf 8559955859918876213260) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105864873607178) (lf 327691) (lf 1044946171204337738) (lf 9961593105864873607178)) (node (lf 11215841098488869093392) (lf 125359358771296) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1513262256791027728) (lf 8634103163766457532500) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2023669) (lf 747678907372978196) (lf 2023669) (lf 2023669))) (node (node (lf 12282224791) (lf 136348770959400) (lf 12282224791) (lf 12282224791)) (node (lf 11585104749883086422042) (lf 125351171489832) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 136904298930389) (lf 134700107169812) (lf 136904298930389) (lf 136904298930389)) (node (lf 3449251) (lf 8560027925209495666714) (lf 3449251) (lf 3449251))) (node (node (lf 15101075617) (lf 1053952273028038728) (lf 15101075617) (lf 15101075617)) (node (lf 5033730115) (lf 837769593094619190) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018337) (lf 1103509463195516966) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 8560054952304818077732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 565253) (lf 3506533) (lf 7969885249331675054128) (lf 565253)) (node (lf 59926672416805) (lf 12214648886) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 8634031095177303195712) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7453223273088327909388) (lf 1925227) (lf 1925227))) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 94564845453352) (lf 12550856883) (lf 12550856883)) (node (lf 1744981) (lf 136347495743574) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8560181044298291658772) (lf 8121147479) (lf 8121147479))) (node (node (lf 118759605141654) (lf 100064618528822) (lf 118759605141654) (lf 118759605141654)) (node (lf 12953559227) (lf 837764094462738476) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608357357961290) (lf 134700241387542) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 1053958868151468043) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 8633977046484216512566) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709958062240) (lf 1103503966308384816) (lf 123709958062240) (lf 123709958062240)) (node (lf 3244351) (lf 8560145024297365651492) (lf 3244351) (lf 3244351)))) (node (node (node (lf 4899282949) (lf 3482023) (lf 999907981276201030) (lf 4899282949)) (node (lf 846773498580123812) (lf 119859653066816) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13624713357) (lf 954873077937373256) (lf 13624713357) (lf 13624713357)) (node (lf 7315742765) (lf 8560054939110678544396) (lf 7315742765) (lf 7315742765))) (node (node (lf 1543675923) (lf 1138790) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161703) (lf 1026922976333217832) (lf 65425170161703) (lf 65425170161703)) (node (lf 121510330671253) (lf 9150639028225121796196) (lf 121510330671253) (lf 121510330671253)) (node (lf 1121531563521933496) (lf 8560009908611962896406) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214846491) (lf 102263910219834) (lf 2214846491) (lf 2214846491)) (node (lf 12953575607) (lf 9150485875051465343020) (lf 12953575607) (lf 12953575607)) (node (lf 990912328639266970) (lf 1103490771094913056) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244315) (lf 7305703374689027883040) (lf 3244315) (lf 3244315))) (node (node (lf 1026915284114751620) (lf 1053962166686400523) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 8412697182392592056374) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 1103509464806129726) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 7305703377987562766374) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887652990688889487364) (lf 3219847) (lf 1044939574134571070) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 123159530176596) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 1949928) (lf 675621313334919188) (lf 1949928) (lf 1949928))) (node (node (lf 5704425491) (lf 116557292929064) (lf 5704425491) (lf 5704425491)) (node (lf 7010591510958326464662) (lf 1026937269984591912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 134699570298892) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577716415) (lf 891813891356016662) (lf 16577716415) (lf 16577716415))) (node (node (lf 14966579355) (lf 900825487650652224) (lf 14966579355) (lf 14966579355)) (node (lf 175926222913568) (lf 9150566939844758159404) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690001951) (lf 1103500666968145956) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162411) (lf 1044923081460154400) (lf 3162411) (lf 3162411))) (node (node (lf 100066766635142) (lf 12214255656) (lf 100066766635142) (lf 100066766635142)) (node (lf 109964519030918) (lf 7822320309438543102010) (lf 109964519030918) (lf 109964519030918)) (node (lf 128108474179749) (lf 1103503968992739416) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277139) (lf 882796791798988838) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 548869) (lf 3490133) (lf 8560181054193896308774) (lf 548869)) (node (lf 3288670247) (lf 704552) (lf 3288670247) (lf 3288670247)) (node (lf 48933166964805) (lf 9150485882748046737466) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731273482311) (lf 6124985642184786214924) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 11611021453) (lf 3473789) (lf 1044942872669454404) (lf 11611021453)) (node (lf 12819226795) (lf 14630469718) (lf 12819226795) (lf 12819226795)) (node (lf 14966972619) (lf 1026937269984608340) (lf 14966972619) (lf 14966972619)) (node (lf 1007735) (lf 720657309608706068) (lf 1007735) (lf 1007735))) (node (node (lf 116558232961156) (lf 119852807553035) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 123151745466408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603593) (lf 1103464382010146836) (lf 48934106603593) (lf 48934106603593)) (node (lf 15973728446) (lf 8191246163922941165590) (lf 15973728446) (lf 15973728446))) (node (node (lf 1318945) (lf 1116998270033264704) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 1026915279886385196) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101321435) (lf 1103478676869480486) (lf 15101321435) (lf 15101321435)) (node (lf 3326251) (lf 828753601907441700) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1204363) (lf 3342687) (lf 7969903260431649685546) (lf 1204363)) (node (lf 129205167022243) (lf 11543560236) (lf 129205167022243) (lf 129205167022243)) (node (lf 99135754527527676485877828) (lf 1116994970223165498) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500754985) (lf 6051225687487578062860) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695889) (lf 12214919222) (lf 1044957166320730192) (lf 1695889)) (node (lf 106114751766673) (lf 128658162139236) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 1026940568519524438) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635))) (node (node (lf 14563860629) (lf 981879282806915083) (lf 14563860629) (lf 14563860629)) (node (lf 103916399648923) (lf 7084369473998944649260) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930377) (lf 1103466581167652886) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227913) (lf 8560036932408750424090) (lf 3227913) (lf 3227913))) (node (node (lf 2885984291) (lf 116554004594699) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 864791189785149494) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 909820591472197674) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 792723699739787300) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 8560262124484747264048) (lf 4630683653)) (node (lf 11068532859376786243596) (lf 116560715481146) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 99740291233317385788735498) (lf 105559962075200) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288167125515646877738) (lf 828753600296828940) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (node (lf 837769598262853778) (lf 954863182198259752) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133264076821) (lf 8634103167064992415834) (lf 51133264076821) (lf 51133264076821)) (node (lf 2040055) (lf 1044916484390387732) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426299748362) (lf 1026920779927552054) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 35738356244535) (lf 864785692227010604) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350227) (lf 1103472078994309146) (lf 122610379350227) (lf 122610379350227)) (node (lf 3195157) (lf 6272640670563140157472) (lf 3195157) (lf 3195157))) (node (node (lf 6778298403) (lf 123154631229526) (lf 6778298403) (lf 6778298403)) (node (lf 11953940565910645915652) (lf 8412670160794827784246) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778806339) (lf 134703731900490) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 8191246171619522560036) (lf 3408193) (lf 3408193)))) (node (node (node (lf 145140367032336) (lf 3506547) (lf 122058139484240) (lf 145140367032336)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 13557596300) (lf 9150539933640156676168) (lf 13557596300) (lf 13557596300)) (node (lf 13503516619794991923246) (lf 8560145011103226118156) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10134659219) (lf 16643981323) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 981890277923356712) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834291348) (lf 1103463281961631756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007675) (lf 8560027923010472411158) (lf 1007675) (lf 1007675))) (node (node (lf 4228112411) (lf 1008908580441292858) (lf 4228112411) (lf 4228112411)) (node (lf 12819325111) (lf 8634031084182186917932) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 1103512761327796256) (lf 6510321749) (lf 6510321749)) (node (lf 3244321) (lf 972878685319921696) (lf 3244321) (lf 3244321))) (node (node (lf 30239724216359) (lf 1053965467167572064) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 9150593966940080570422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 55531981545509) (lf 1103492972668338246) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490121) (lf 891813892429758502) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 999890383050244134) (lf 286739)) (node (lf 7046832169) (lf 835624) (lf 7046832169) (lf 7046832169)) (node (lf 57729796874311) (lf 9150539925943575281722) (lf 57729796874311) (lf 57729796874311)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 1105931) (lf 972886377069412422) (lf 253969)) (node (lf 16040583343) (lf 15704342614) (lf 16040583343) (lf 16040583343)) (node (lf 16040845519) (lf 8412697198885266473044) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 738671708118220820) (lf 1007715) (lf 1007715))) (node (node (lf 1252030385236402194) (lf 125351036780555) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 16711688377) (lf 1026940568519524392) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 1103473178103300116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227907) (lf 6272613645666841002010) (lf 3227907) (lf 3227907))) (node (node (lf 1297089471455674384) (lf 981894679258415176) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 869299194305118384) (lf 7084387493895012302902) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 14967070927) (lf 1103490771497566246) (lf 14967070927) (lf 14967070927)) (node (lf 3457325) (lf 8191102056431446442020) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3490145) (lf 972878686393663536) (lf 1597587)) (node (lf 8633913991695749628042) (lf 105565330604086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906181) (lf 8265042170506912530496) (lf 128107668906181) (lf 128107668906181)) (node (lf 57731139051561) (lf 8559982881516640485388) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 1302663) (lf 12482723851) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 136355146301546) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102157552558725185994768402) (lf 1026943867054456918) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1728691) (lf 855765298430066708) (lf 1728691) (lf 1728691))) (node (node (lf 12416458901) (lf 1116987274916986924) (lf 12416458901) (lf 12416458901)) (node (lf 105015911211163) (lf 8043600165833586163756) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454554312) (lf 1103475377260806166) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 891813891624452122) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1008922873824018516) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 8633941017687197483062) (lf 13624729795) (lf 13624729795)) (node (lf 12986944727638820388896) (lf 1103512761998884906) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522871) (lf 882806693040783396) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3441003) (lf 1044939579503476798) (lf 13221601413)) (node (lf 103915460059301) (lf 125356808634426) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698504387) (lf 981890278728876096) (lf 14698504387) (lf 14698504387)) (node (lf 131407411765419) (lf 828755799320117260) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 15033171979) (lf 5436088337) (lf 5436088337)) (node (lf 169328146415636) (lf 1026920777309929512) (lf 169328146415636) (lf 169328146415636)) (node (lf 12544200349672429731860) (lf 9150639022727563657306) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1693419988264484952) (lf 6272586621870053474326) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 120409073901723) (lf 900822184887795723) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 7822320301741961707564) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733373595) (lf 134700509823002) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 7305658338692754096160) (lf 3211543) (lf 3211543))) (node (node (lf 6778363941) (lf 136348502523990) (lf 6778363941) (lf 6778363941)) (node (lf 14295802051) (lf 981884780365398070) (lf 14295802051) (lf 14295802051)) (node (lf 7181459491) (lf 134705745166440) (lf 7181459491) (lf 7181459491)) (node (lf 3547567) (lf 8560262117887677497380) (lf 3547567) (lf 3547567)))) (node (node (node (lf 352267) (lf 3408249) (lf 1071975470918910040) (lf 352267)) (node (lf 7449485359) (lf 123158724870216) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 1053952271081717832) (lf 1695823) (lf 1695823)) (node (lf 1958123) (lf 7969903243938975268876) (lf 1958123) (lf 1958123))) (node (node (lf 10403111059) (lf 100059182333963) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 109956934729768) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 1103472078054785036) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915397443676) (lf 7305658333195195957270) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 6375858207) (lf 102263641915450) (lf 6375858207) (lf 6375858207)) (node (lf 12819292319) (lf 1026915279752052780) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 1103478676735262756) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 891800692518862880) (lf 3309861) (lf 3309861))) (node (node (lf 10846928735012546469922) (lf 1117015862219309152) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 56630687883331) (lf 1053942375477198902) (lf 56630687883331) (lf 56630687883331)) (node (lf 13134568226422340206628) (lf 1103509465343000646) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3342667) (lf 999900283486847014) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 828759099868315690) (lf 1106053)) (node (lf 90067113590792198824411146) (lf 102266124582956) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 1116994970223034426) (lf 48933703852101) (lf 48933703852101)) (node (lf 108203214755541699262988326) (lf 666609716033650700) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385055) (lf 9060401163) (lf 8560262136579375169606) (lf 385055)) (node (lf 35737416605737) (lf 14630568026) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513254010252492816) (lf 8634085149367948017748) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059))) (node (node (lf 10256777044239291965458) (lf 128651921014824) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 34638576050203) (lf 1026943867054456872) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 1103489670777962516) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 7453223280784909303834) (lf 3293443) (lf 3293443))) (node (node (lf 123708011454623) (lf 1026930675532202056) (lf 123708011454623) (lf 123708011454623)) (node (lf 869298094524989600) (lf 8043618185729653817398) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 53332690051161) (lf 1103500667102363686) (lf 53332690051161) (lf 53332690051161)) (node (lf 3244337) (lf 7305676355290286866468) (lf 3244337) (lf 3244337)))) (node (node (node (lf 106501) (lf 3391845) (lf 7305793455477668479024) (lf 106501)) (node (lf 24741897609229) (lf 119858981978166) (lf 24741897609229) (lf 24741897609229)) (node (lf 1044953874296258756) (lf 8265096213702441074752) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899593) (lf 6125057699778824273932) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695903) (lf 13422878792) (lf 1695903) (lf 1695903)) (node (lf 417811) (lf 900814488306286632) (lf 417811) (lf 417811)) (node (lf 14698569923) (lf 125351171489878) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 891794095449096212) (lf 2007253) (lf 2007253))) (node (node (lf 101165808402580) (lf 900819990092513334) (lf 101165808402580) (lf 101165808402580)) (node (lf 855787295844155546) (lf 8633895976193365557292) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 51133398212635) (lf 1103489670912180246) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293453) (lf 8560262112390119358490) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 1026937272601968724) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 8043681236124437119030) (lf 15235375299) (lf 15235375299)) (node (lf 123709958095064) (lf 1103492971191943216) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473723) (lf 999900283352629284) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1071964475802632260) (lf 1237127)) (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314768067) (lf 9150593972437638709312) (lf 129207314768067) (lf 129207314768067)) (node (lf 130857655943338) (lf 765688907835981836) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879587985) (lf 15301959780) (lf 11879587985) (lf 11879587985)) (node (lf 34638307680279) (lf 954865381221548072) (lf 34638307680279) (lf 34638307680279)) (node (lf 117112149942421) (lf 1117015860944093280) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456473) (lf 6125039690877872898070) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 981886983952621706) (lf 954865384912748602) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12953575611) (lf 8412616112101741101100) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867210) (lf 1103475377931894816) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 8560036935707285307424) (lf 3326231) (lf 3326231))) (node (node (lf 125905692565637) (lf 1026940568519524363) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369576645) (lf 1053942375477067830) (lf 15369576645) (lf 15369576645)) (node (lf 15772442819) (lf 134702925742142) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 765703201487142950) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1400971) (lf 3506553) (lf 7969885257028256448574) (lf 1400971)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (node (lf 7449747535) (lf 8634085142770878251080) (lf 7449747535) (lf 7449747535)) (node (lf 1958063) (lf 8560289126291302236172) (lf 1958063) (lf 1958063))) (node (node (lf 14161240211) (lf 105562444922920) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 116554004594728) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 1103486371706159116) (lf 52232641372183) (lf 52232641372183)) (node (lf 16376365244) (lf 7453250300183650320406) (lf 16376365244) (lf 16376365244))) (node (node (lf 14966595743) (lf 1053944576715079738) (lf 14966595743) (lf 14966595743)) (node (lf 175926223028272) (lf 8412697176895033917484) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 1103490771363348516) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 8560199065293870940192) (lf 3309863) (lf 3309863))) (node (node (lf 10847144912193109418018) (lf 1117018060974129252) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12027736550504854519879) (lf 8043645209526441345082) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 128108474425541) (lf 134704670638160) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260753) (lf 7969849215037097885734) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 891806190077001770) (lf 1597573)) (node (lf 102815948431523) (lf 11543429164) (lf 102815948431523) (lf 102815948431523)) (node (lf 7047028805) (lf 9150566947541339553850) (lf 7047028805) (lf 7047028805)) (node (lf 66527500755045) (lf 8781316788803793485836) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187979) (lf 1138728) (lf 8560262138778398425162) (lf 1187979)) (node (lf 11215908654132681310224) (lf 15033221216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 8560036929110215540756) (lf 2007267) (lf 2007267))) (node (node (lf 100615985488019) (lf 819749693805658123) (lf 100615985488019) (lf 100615985488019)) (node (lf 105016045559987) (lf 1117018059967332392) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101272277) (lf 1103500665894404116) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 6272640667264605274138) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454609) (lf 1053952273296474184) (lf 123708011454609) (lf 123708011454609)) (node (lf 5570601027) (lf 8633913996089433210934) (lf 5570601027) (lf 5570601027)) (node (lf 53332689952801) (lf 1103512761730449446) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391797) (lf 828759099465662500) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 8191246178216592326704) (lf 1409392645)) (node (lf 59926403915789) (lf 128655075131446) (lf 59926403915789) (lf 59926403915789)) (node (lf 58829979639883) (lf 9150539929242110165056) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076604459) (lf 7969732107153134878732) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 139277) (lf 14227767307) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 1053936877918584872) (lf 12282388643) (lf 12282388643)) (node (lf 48933972369429) (lf 1117021358502264918) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 8781541973183208931348) (lf 8121147447) (lf 8121147447))) (node (node (lf 118759605141652) (lf 981884783385329718) (lf 118759605141652) (lf 118759605141652)) (node (lf 12685107373) (lf 8043618180232095678508) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961242) (lf 1103500666028621846) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3244303) (lf 828752502127362080) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 55531042021443) (lf 9150485880549023481910) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709823844512) (lf 1103509463866605616) (lf 123709823844512) (lf 123709823844512)) (node (lf 3277119) (lf 7305793448880598712356) (lf 3277119) (lf 3277119)))) (node (node (node (lf 145138219352068) (lf 3359091) (lf 1044943977549987910) (lf 145138219352068)) (node (lf 792728653582860428) (lf 123158187999296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832722061) (lf 8265096218100487585864) (lf 14832722061) (lf 14832722061)) (node (lf 7315693613) (lf 7969786150348663422988) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812111379) (lf 15704580202) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 1116994970222805032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406084) (lf 1117021358502264934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521802424) (lf 6125057705276382412822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 2214846487) (lf 981886982408585274) (lf 2214846487) (lf 2214846487)) (node (lf 12953575599) (lf 954857684774584364) (lf 12953575599) (lf 12953575599)) (node (lf 999919527894007962) (lf 134700912476192) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277083) (lf 792721500716531744) (lf 3277083) (lf 3277083))) (node (node (lf 125355399856260) (lf 1117012563684425818) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369674949) (lf 9150566945342316298294) (lf 15369674949) (lf 15369674949)) (node (lf 57731139264581) (lf 1103490773510832196) (lf 57731139264581) (lf 57731139264581)) (node (lf 3293511) (lf 7969786164642314584102) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1206973497100812292) (lf 3375485) (lf 891820483728162884) (lf 1206973497100812292)) (node (lf 11879702695) (lf 125358553464916) (lf 11879702695) (lf 11879702695)) (node (lf 6375989319) (lf 1053952271081848904) (lf 6375989319) (lf 6375989319)) (node (lf 15973810352) (lf 7305604288900155785236) (lf 15973810352) (lf 15973810352))) (node (node (lf 5704425477) (lf 116553870016523) (lf 5704425477) (lf 5704425477)) (node (lf 9076653869361651925158) (lf 116555078336552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1103500665357533196) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040845503) (lf 101165136740374) (lf 16040845503) (lf 16040845503))) (node (node (lf 12819095703) (lf 954868683179196480) (lf 12819095703) (lf 12819095703)) (node (lf 106115691421881) (lf 8412724198492798189612) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909938767) (lf 1103503965503078436) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 8560262115688654241824) (lf 3195179) (lf 3195179))) (node (node (lf 100067236438150) (lf 12482723880) (lf 100067236438150) (lf 100067236438150)) (node (lf 113263121064070) (lf 900822185827434554) (lf 113263121064070) (lf 113263121064070)) (node (lf 1099005867797004484) (lf 5534689831825006821388) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375445) (lf 7969876236634862157862) (lf 3375445) (lf 3375445)))))))
set_option maxRecDepth 524288 in
private def p38143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c64905473d813a0e8c914873ca46701cc03c8468a4030e8c90041f583ea02728b0c27122c148c63f8849a8fb31f643f5c87d0fd548be03b827d01751cee04e873b10f61c8c031800522c548b615580baa457466c234522990fa1fac220518d813a4634088522780c2489600383f288b301e422c522380b209fc05d52218836125290fd1ab0321486e0b3806d2435487616d8776a437038c16d91a6a433104424b5217806e020290ac6110cd5484e183812905fd484641288590cd5483e13f8680a41b09f4340520b88e20e8c904c41107e9450604e91410e75481e04e873f240b46a40315203800e01823a2c7450139480631f8446a3ff0d1c0c641f985a607e28fec59f21a11f5e8a087d6a3f746a43fa51f98e7602728b1d16303e1218644188610d3547de2ca849aa3eb09ac14f51f3840a00ec02f51f185520e4a8f7d1a90f2d47b68ae8066a3d7031c103826b0eed47a601e841f00c1464e1ba829ea2db167c24d4777a31620943bb81ef001e00148b6518b8e561d548c941f5a31607d23dfc8570f7d45c604e91710321479e071816500de0c5c16d8143239e47968c7875ca2eb005404e91750e191e164128784a2f701dc8bd47d590d61f523f0c7c30fc11dc63b8809ca3c7013412891e1836207628efc73d013945de18b809d22ee050a868c09d0936434439d51dd850619f28edc0d5055d47668d5818ca3af0aa413051d5817e01f48e9c06123a346a439951cf81c6043a10bc317042d14fe2b184a70aee14fa8acc05922b147360378216a3970a5c1be47b391061eca8e4d18f0ecd471e42b8782a38b1fec3e18738a3871e144128736a383035412b82aea33701cc06a8257233546fe0ce85bea37b21c43e451bb8da246e6377886f110622028dbc7a30ef721743bd471f8e3e201a8acc27f22b1442688485aa9037220c40d51b58cc219fa438c87310e11d0e3a1809c9003220c40051b3856a0b328d8c2b5059546be30f90c8a35b034c8c3515b814602a48ad51a5856a46923bfc09d22ea1dfa3bec87b0ef91dce4358772a3571d9c8d4c86b0e4d467e103919ea34f02748c68116a34b0b2c898831a8f6322343d851a3859646868a386d0a33f00e402f473190fa1cc28afd15f0539433634d86ef219a217a8cec5ef22cf1a6c8b38834a3370134045519990fa1dfa8c5d18b0ee51dc639d887b0e5d1c6e51381cf15491c663f0809d0e361d12385c7710eee1c2c38c87230fbe46623edc73f01391c4604e873b0e7e1c2c38887230fb646668c48062a32f21ac3ed5195835207c28c9c05f0006043a3cac07d05361cc443e8794a323463404e47158e2a02728c7c86b0ea146363a8918b90d61cfa38ac7150e811e6638c8798a313001c1fa518780e6456a3a6c87b0e99461601d80c72307017c8aec09d22ba1c8a8c0c8570ebd1d4e0e68cae8e2b1c543a9810ea2d345a43b8517f82ca043a8bec87b0ee11d6e43e875aa2f706c4117517990f61f5a8bbc75b22eb21f439e51738ec6063a8b8d15d0ec5055e03a8156a2df028c15747758ea6215c3ba516d821e017c8b5c74d22d321ec391474790fa1d1a8b3c88d10bd078e03b81e2a1cf01e487351658e321dda426c8831099458e3bb809d0e321d0a0f1c2870459076e0ed801d03c545860d481eea2bf02743c9915d90f61cea8adc04b011545660d781f8a2af016c1d383fca2ab007c01881d890ff21fc377415980ea05623d7c6b707aa15cc26f47218e421eba898d1310f61454e0dc81bb0d614546363914f8a4a4536359830f0dbd1c7e38f8876a2971adc37b514981f604e28a3c86f0f3f220c3cf471d90e21c743e48376a28b1a048a1c29106ed450638587f1092d44fe36083ed09f944f6364913b8d660c3436f51398d921acc18586dea26f06d401947a9911a1ea289ac52d224944ce31c867c8f431e841bc871d0f9144c6446879ca25f0b34875c6ef21d61e82896c56d0ded44ae15981eb05bd218e431869a900721cc40151298d8e1c0a40cc88d1031449e06b82aea24b1acc31c86daa24713f4890c7ff10172234405511f866a0cdc161822aa23b445c358511b90e61e8288cc2ad054a02ea88bc02d005e176a88ac1bf051208aa889c28704514446142822aa21f15cc1ef8462a21b0f0c00a87d110f61c22885c56d08a6118a884c87110e620b22ffc6b50bfd441e283910589421332881c1b303620ce2880c48b21bd43fe1ab8334a1fb01e424283af08b143ee19f8338a1f3028c0538592a1ef122c0c08592a1eb0d0437b43fb80b60fea879c007000611cc20684ef07e60444878c7dd21df215c3a950ed8dde20e4875c873110906d60d981b50d6143a602d848507f5439e2438458a1cb19f4342828321c7123c05d50e18ae211a286fc1770b2543762388498904721ec41150db8ae211b286cc0a1015e0682370c6b30dc1435e35986c70dbd435605a81a0a1a712543eb90d190f61fc2867c6ef06ee220444187c6a19b223443f50cb851208b2864c6d10bde431e4378837910620da862c2430dde1e3c42e8886a18715c437b50c181ee055285fc6bf0da542f625984b5006542ee36990b98d1a0b2a85bc6e705720d1c18c50b5836e0a1410050b38ac61b942bb84a70a7942c6858850d0a1e30ba858cc2d0a2e310a857d0af176a145c5e850af8a1a143c5dc50ad83d60842855c3ed084d) (ReplayFast.packedGroup 6 0x171432353118946150a987c7df232e45943ed800b03e14c36038847d0fd14c2e03980d301754c2600d81d8a60f1bd423153058ada1572981c3a708520fea980c6150ffb211c3fe52ff862e0d3a97ec4590752436a97dc05103bd4be61d1841525ef0fd49148062a5eb1ad40ef52f3807a102c1fa92f1a452018281cd039207a107481b50398816104c81c52ef80ea162c2c380bb00420552976c17901de054a975c55321814ba635881b50066174c0f052e786ea058492a52e582d60b6c08752e381d24b860b88152a5bf0314021807ca5bb054c0ab80f70aad4b6e3918062a4a300ec031509b8bb24942846c5310b25422e846847508fe422a846d09b08e6423296cc02f08014b5e102916087671b2c38043b187660ec4358517780de09cc8bb50cb80de09cc18b90caa5ab15c423152d3a2d207c28e7c2db239e1dd40f752d1a4f20c621c5c38b0ded4b3e33a8700a59b0a0406b8387055d4b2e0d291f3259345a40f752c788ea1fa2962c05702fe02ea961c3890ded4b0601b841b255d4afe2108061257b1cb43fd849aa57700dc03f52b98ba217fa95bc17f05020e0c1768370a56b19bc32b52b38ac62192958c283055d48ee02b923aa55f45b403052ad83060dc2955c31702ce050a954c2590ded0d561aa80baa1c7060c8715185834e08648c281d2a54f0e6c1f952a58ce202ea951c0e702411d960c7807f0e621d92950c3ab07cd4a7e2458400a1c70a3c871529d89160ffa94dc5d10cb14a663a48732a52f46ac0c7529589160fea949c73300fd4a4615a8318a51f0b4c1b8528d8ae61382945c03103bd4a263b1818d250f0b2c3cf92858f8e0dda941c42b07f54a0612d86f6a44b1fa43a287230fc2489293fc42100cd48969128062a4fb1acc37b527b89ee045a8b9c7e922e549e63dd869aa4ef13240805275822247940a25273904a19a292fd25f06e149c6080926f8e7e1c4a936c3a7080149ae01181d8a4d31e6414f52678ae61bda932c48d24c70e9c1fd52618e2e1e7292fc28f0e01497624680baa4b70e9c21583e6a4b30134069825b011549062fe83e6a44313f490dc81110bd4866071815d0e661cbc39a918f0eb21da40878143031a0b4c189837306e1485e210849d8b4e1272904c3a707cd0eb62b881a087570eb41d586b0a40308c404551f982d21fa28f5c05f23ab45ac8bf51a588ee125a8c9c7a90f3946163b687808f2b030c020823b0f2945b6392873100fd0bf617e86a9060907e602c81f88f2b01ac3ca408180d60202446c0d124311c6623c87189117057c8c2421780de085a444c0cb2441221e23a916c910b09b48c9488380e2480243ec277243521ee03591d490e7057c920486b82be0442434c15f23d5218e239920890bb01ac90b485b8dce469242cc05103b1192637186488c8b1b8c32246478dc6191a321c6e30c85190637186408a8b1b942a245418dca150229ec6e50a79050e0368142810701ac041421980de08620a2c06d02890526036814880fb01ac03e444380e2110a220c07108811116038844480ff01ac03f421b80de086a223c071088d0c6637383188a871b942a1431d8dce0c7218dc6e70635051e036814690af21cc431484590e62112407c873101d1eb643987ac907321cc41c4831910621a23c5c8830f151c3e435870e8edb21ac3b6474990d61d223f4c87b23f11c2643d87088f9f21ec3f447cd8f9e1f323ddc7cf0f751e9e3e787a68f231f3c3c8482f906220ba40fc831103d20464188810900f20c440347e790621f9a428c85d10a1211e42e88468fcb21743f2483b90ba20ea38bc88d0e2d212e446884a9083223442047c38f86216a413c7c3104d205e3e188168ff71f0c3fd4825904a21623b7c8250edd12be42b84ae902b215c40a476990ae1da2386c87d0e191f4e43e87d28ed721f43b546ef91161bba440c8890ddd21a644086ee90cf221c3774865910a1bba34dc8690d35217e433869a8ffb219434d471790be1a6a257c7fd095d005638b80148e271c4c00a470f8e1e0052386c70d00291c263848014a4ab031c92a5257850e19bc1ab822ea2ff038c8bf525382ba494a29fc6e50a7d445603b9114a22301dc888511380ee444a300c6b50c01080602c820083fb01640fe41fb80b207ea0ffc05903fd08be03b822e845301dc114422b80ee08aa116c07704591b6e35986da89c31adc270412180ae0482045c0730115181635a86048c071ad430144e78d6e139a271c6b709c5137e35b84de89cb1adc27246dd8d661b7236fc6b30dbd430603a90c082ab01d40aa415380ea054a1fec05b07f90ffe02d83fea1d30ebc87450b580b242d292ad1d900bd494e03680df028549462eb80328f2f1e8c3c7c85d0f1d1c9e393886b0f2e464a8cfc0c9233d493e1a0825ca49b09b406683750535492e101829ca393059c8e791c903191d463c0886b0ea2473e0b382db239d49263f88498a48f01b4923440180b61002923c1490ebe086a8e3c66f0e0d1d7e8e3875ea48b1bd41c747ef8f861fba921c72f0eb321ec3ac524181ba043a91fc5a7092948f60e690c8a47705cc05d5239823603e2865c77f04351dc603b90ca8a6f14ec29b90cc8e8316540c8409d8e8202723a5c5290b7d02063b880808e7f215c3a541f9813a1cfc435875103f2043a91bc375031948d603791a6a45345e4391471980e2)) (q (ReplayFast.packedGroup 6 0x128489f85a9101620a2a3ac05900ae0d7417e54158de65052913c7290fba1044913470b8e1607c2a39c6ab0d5e0702a38c33f066951be0d2946d84f207c2a35c495240b48143fa5469891a0feaa33c0d7070e06842d9813aa8cb1b2c38154638a7205221a7c16f04f60d3aa30c16d0e85517e069808aa8bb0edc358545b84e207daa2cc0f3024149d60b280e324e91e1e10c87870f86199aa17d42f0ccd515e99c86d4a8ab219ca29c8510c81514697e90e0a89f212c3ce5393867a4e4a2efc79d0f4e1c5c43c85df0d9d513602c81fb005202eaa23c86f106e17b2a18c33d0ded508e35d86cea6c70f04969c5c50bd9415e345868d284525de365835d0e0925c634686d092db05d49d349678d2a13142f943dd8b9219021e6c3cd07ba00ca4b1c65f03960a5c123495da0ae102c83049579faa3fa431f8ff2926707ac7f84923a3ae08e247ac86522360b2a458d2d300c508e611c88b112f624cc49194311156259c4ae88f510de20c4371940512ed23d62b3856312ae507c4b148b18472248c49988b1003200a4a2386c70dba25c4319896d03ba23d40e581eb1f0d08e611c936311d1512e13887e8a6c71b1c45886df0a4a4d8aa24c3a322e94d8e45893630dba01e4039802b003218cc1f38466a88f02ac014820088cb15b403c8073288e10bc232544780f201cc01580190c660f9c23553638c721b72471c2c70d61235e29586de915715c49194239a46608e42b888d0914b217c11fc807099908e645288ab0472507c37388cb0ac608fc37787a711c6235c0e791b091c7507c46585630dce08fc418886f0dde1e9c2b986bf23661b4c07d85030a2e4d8c45d423f80f201dc32e865f11c64a6c46b4239916222ac35f86e700e601dc46085670a261b4c437879f106246c411f82391c9d51162c98706a88719841a28702a84b15a4a1248b19162475c4525441859a50fe3d388790da550f63308702a87701cc00c80770052077c131543980e601dc13054378a36137aa1ac5ef286720ec3d14ee185660b32458cee11161257685f850d12b950c603c80770cba197c4bb929b12d950be4128742a833446c8d84f83839e4322770d419285e227c0148231003207640e480ab0052080403b8f831dc2081c7c94ee180ee02ac014820107063b824f9c2910d0124464f989110c3e24524f9c6270c5a27caa17c215280a238a875d0eb236150b635a86f69dc33b84455542b90de50a63cf91b0a84f17142f7542580f201d42c3855a9dc33e5477082db1f05507e03c80750ad6507aa11c4cf059a50863d38808a83f12c42ae541d803200a40ec51d7a3ae505aa0dc07300ee098aa0cc0a9004e0482a0bc34100e6006403b802921ea505697a8262a82721443db541190ce20ec2f6540f90a2190a97cc47925f15036131940b803200a40ef532fa65e190aa04d3fd0da1475e37a807300ee475aa03c6e71061501603c807725694fae37393eaa8031afca0054038f661eaaa00c2e127ff1b4c9fec72110f1474601b806123a221729fdc71f099d4fe69b984cca7ef19bc34053f5850a4fce0db81fa95e7107c10685e915e54fc68b5810ea7df09fc9f253ed8d121a5427e53eb8cba085443f87b106314fa60de81bf0d614f9e03782690e854f960d781faa7c706943845283874e4a0a9f0c0d7071a0aba9efc61107ed4f76071918ca7b701c423d87e8a7b3083c7f853d784ee05bc3ed53d58192032c7d353d382f60cbc0a953d181ae4f3e0ba80baa79b035c9e5c17701754f269e38fc308463f229e3c48d07fd4f1613e865304554f0e13e8249278306c411453bf9ec240ac82493bd82ea0a041c38370a7771f1c3e4879f10e242ea9dcd0c70da14ede2e285f2a76b4e9c05d807506714ece8dc90bea5e34bc41f953b181a6385a8e1c1a900fa470c8e653af82ca038c0a153ad85020dc29d5c281055d49de8fd8496808f011c93b53a98c7e19a29d3c077050e02ea9d2c28b04014e8e06e80e31c014e863868724a3cb05940a191e502214e7e2fe81dea73b0154019539b854e0d049ccc08704c14e5e0bc80ef024146460af919102294e560bd832f050e0dc2204c5670b5220ac416880110e2134c26784090d161b3a9c9c351057a0cca9c8c5c30bdd4e3e2508505099d4e364208834a717170c8ce53898ade137a9c3c6c90c661b729c2c0e902a54e0e35585fea70312c43d7537f8962137a9bec839109d4dee36d86a50c014de6404937785664dd63d382caa6e7201c44053718ac616aa9b7c56b096213829b6c65b26354dae25884e4a6d318d42ff536789620f7c27253658a2e1b4a9b1c3db09cd4d8606b85b702ee43929afc86710a2191a3c4c84b0f114d761ef8602a6b71ed488d91b2a6b3088487d53578a0616da9aac5092692133a9a9c5d10ca54d462b684530aad4d3e41585a8a69b1754019534b8cc219f29a4c807268f21dc36953458cba191a9a1c86f0da54d062ea85d3006548b6151922ca67f0cfc37b533d82ea066c05d53118aca4c4299dc67701754ce68de8378a66f147c2db53358f220912999c3230ded4cc62849316a65f2144433532d868a0de2995c2210ca94ca62e88600a64f46e4367532584420cca991c2a90d014c863378702a63f0ad418e45218a42449298ec1b104554c6e038806f26254c66438884ea62f46e436953158a7e207443886d2a627) (q (ReplayFast.packedGroup 6 0x1c8c3a692e520ee0e1486c549d825e108c21084110926042c02d81331ee2016c02c81332006015c782949d10de1b54472549d82be03ec3cf82d1059a47cc15982b727e1526e3a6810ea92b1184954547d91221fa29eec4530ca54f2612c82aea5ef145c28589cea53312c42c951e988062576085852e912b1bfc33e485f87461102419c16527b920ae0838136905302bc010815326091f2e43787ad8f3e0b2a36bc1cd23610c1686c8136838b01fc94c810082170c143d681c50db2042c292840300b6009400b949487df12844ae913e82171eb436b949d038a18e44c586c50a4a2624250850313221b644198895060a016c02c8057004a005c47c8633293626541f381eb0b863f9c7768d8b1fca0fbc065810b10be00f415d93a100c11b5e0e2863900ae1eb40e286d90dae016418182b105fa0d14414850312fa26442928989131620cc3d287cb00ae0b344158378a217159c2d548ed8026001497b41c5860a0714a3e80b3015e1eb42c99287061a149441485030ada23b42b684030d6602c405086f7221647a448b510b8ada009400b910b08a60f9c94d84690ba2478c30048ed8d6623b49e486f691db1b8c47e890111da12841598913293f172490d53c9816202848f4d1e9055e1a1247ac2b30392197447a51e9816202bc19f837122521a1412a91e90c5223628f4c40300b6016420893c9040a401a0e2c1c5250d20ce2b38057100e20bc9c785ab105703ec0c38136838b20a43d68503060a14b4292830d12fa26444c48937131623e42b382b30942071441982cb0f4a201c41784cd0b561e7406782b305961e8c3bd86c511f222543d4880b09fa13fc239810d133207ac16f834906ea1fa4856872323d107164c484a10d8a0acc2b388950a060eec26687ff10122004a4d87a910161e9c41581eb09fa13fc16582cd0b560b7c23983ef021a042c02281c5019e0d248ba4829861e1eb42928829250d52762968936a93714b44cc5499807a01841e287d30e49525e250913e90531eb4a4b852d060a016c012801728ea18cc1f394891051525e3d6852d060a016c02c8fe7082222daa4ac411083618cc1f39050a927016c208841b1d615216a4288fca913104420d9050a8ff1b2418586dca8fb016c208842321314a1e36386dca24b016c20890948f5b1eb418290d70d8e0c3436d912511da18cc06589011212224402d805900ae005c01181df250e523c47c849108223c14086891320064bce8f9872303da1fa2943c05b1f8a1044943512580b6016400b8023224a10448018633040a077c7e251258c66016400b802303be52247c69125039a2652943c05b250d1eb602d87ad1212240428592879f1223e2822c30f21ad1eb689e805b1f121eb276bc2b3250d1eb676b830508421eb276bd4931dad3b7e2778edea01f0e6c9794ed780b63b5c7c4c63908713c3602d80591de73e241058fdc9daf0c1421080b3015e016c02c89911312169c76b8fe7200a3c347a74ed7816602bc02c8057131613bc7768ef31dae3c362c9812f26dd0c16182947f0d8e0c347869045201e1b1c892805b00b2015c778947d20015246a489494a927523ca4994959322141c4e15493a91e524628285111315523e3639124a91b498416550458d8e2424822850b1201403ea44900f0a1651e2a44d1250f593c36a3f830d1e1a0c14a44548ba8660b2aa44c059201a005c01186c70db618cc0ef9489040a3f2aa44c8ed20f6244a852d1ef053941ee02d80571e12423c16d861120f61bfc8525487868a0c1aa42c9b903d624ea807c94103d62792786c305214251fc02d805900ae403c7798f0708260c34414805700b63c1c02c8ef30c723c3430694838412244aa40c94113ca07ac484500f80b6403c2779090a08b449447c500f80b2403c48083050d8e1b6c38082070cf64112a3fc30521ad51f620984ef131551e64e6893d03d6240208bc1f70eea045a890c34522513d567aa82091f013ebe12482ae9f170d5c19e8392930b164c382498180b2015c1b382bd060d257689084cc912f08247c5482d840e08147cf482991f21eb649b81eb13310c16281852d0a4a1eb418290668f5b149429685030db20c3c1868133026a257441487ad133227944dc89cd1292159c25086c50b5220ac4168801101e133420584fc8f5b016c02c8057130a262c4e18897134a24f44c086290ace1b0c1598f571dea401c74f85a90316062406e83eb105a46343d6834905bd26167d789911312159c4c285a89f5f016c02c862907da401a4c2c4a1105620b43cf8801101e133489f83bb126e0acc16588338386073430289949053257441981eb126e250449e8829127520ce4f289b9129226142b382b30b5220ac41688330f3e203c3e682cb04060ddc4e684a10d8a0b6c27f495d9212240447c88fd0ace12842d4882d101e44fc4894305a8f21b1c36e863328fa51dc012801707ce4d3c1828999137227c41e082051f5d0c16012801707ce07ac4ae8304a69f016c1028fb092bb18444ae430580b2015c9a78305126d257602d805900ae25741f686ff060a24f2a3ec025002e0f9c02d890111f223f4489890d07da0f04828547b80b6081c815534f80b2015c4c58989132226644ca86c10942159c0f585c3126e0d9c181894d05621b9c430934ea8f301647f55477802e008c0ef521b8d82486c89f48298ace) (ReplayFast.packedGroup 6 0x41dc27b8fcb040a240244cc12f0b79216620488591d72528402d8057207e4bdc44c84211e0640ec2768ec29133016c74692f70aea015c011908f207a3c1420d8475040e09ac84090771d7616dc0978f710b3e2264445503f80b2015c2098411201a3c2481f9042a94f1b448a382cca87f0324103826b0fd24634391800300bd40fe27b8ec3840e240242cc8591d73016c7618eb908423ada761c41308223b0a42cc409004650fc42c805900ae529c20984111e1240fc27b8900a94f016ca52d2f71d76528e102889aa943016c832d4a10826104483254a1a0b6108482c543f8806016c37b91e91eda4d3e208840b082642127b6cde90836377a39cc413082210548514409881215c4a1f841308221ce42048f6d269e4192a4ec1a922c517d632f81cf05a250cc2fa543f8e7210247b6805b293a1084a1f9058a93b016ca1f905aa32b09c48ca485984aa2162965c2052595524e14882071e1950fe2b8934f825e16fa1f5c26b034a08ec040807d07d61ccc986c77303e14bee36386daa533468477051e9804a005c35b86b507cd3f1e3f4924893031b2c4c04f6d88121ce428f84928fcb50fc8d944279ed610447b6440988123f1c204810b13d6016c21387e5135e14548f49095a102106c84747e58e721f94213805b02663b16a448e628fcb109c05980af00b64c3484a85732532137a213c409021627ac39c805b0046109c3f284db07be4bdc4f0862b261a428484b47e580b6008c3f292fb25ed1f96201805b00b204cc7f3842320be20a49a78908884f102408589eb0e72100c21389af0a2a14bc08589eb00b61f9476290968fcb01640119077207e2422213c409021627ac1dd83df13c218ac98684270fc61f943cf88750d9e51de34682cca61b1024085930d13d5519e3cf8ee0a61b143c4e152fb9d1a428683b90a11d754bde02d80592006495621090009d773f142108fc29d1b3a342108423212d3a36847842521251ce6204873900b63adc2118ebd1d4e108475c86d91d7627ac44c841b0196524c02c8e9b1d1a0f7c4e1925513c13a3602d84231d7a524c02c8e9b080620a48508e8c9d771ce402d8eb708463af42108eb90196524c75d80571cf6016474d8409080616cc742815f0a3e20a483d8e8ca4ab1af4367886f10da20dc40593ed09fa17c425484ab007606949d091f29d8b18944f247398822105476384091d8a1ce2920c20712111ce620584111d66490439c8e8ea483016474e90a1840a2422762c4030816104c208840900b2015c7628e7d1d3a3acc76185b31d0e031c0af851f10523a3c83dd29723e506b60d681ab0e2d414e38b886c9f8f270c1f689e4881316542044eaf8fba465c87787db00120442736c5c50cb617ba204c4091d5e04cc7364eaf9d5e187402e8fc70826414c36a886f10ee21e43cf882f0f9a16b483d81c305a141ee02c903f018e016402b8f09201a42847e5815f0076069402f92550e4645f483d8377224b09dc90e507b80b2403402b8f0904d621a483d81f0a0a73f1c209840b1d5e102402e810b00b2008c842905320ef17f497d5053923640fe7e5820520193f1e08592f700ba40fa757c4091cda01747578fc70266109481fc05b211d3f1e08592f700b604cc84b4eaf882639b42048133082a0174851440980ba102475784151d8d3c1e3cf82d09d5f1024085805b00b23a6c75e82091226189448d440980ba016c75b8e6d00ba102c2098eb308120f7c75794771d1d3abe02c8e9d00ae39f430e810b040a3abc752889112361b5433d88771d9220bc2408279111616b2757cec31d8a016474e826b0192069410280571cfa04d4743815f23e648743918eaf22fa1bfc0f886111d911026209840308163acc02c8e9d021620a4747820508113ab601b91829cdb01747548e6d02620174832810b25ed39b602b813d0806042c29784db00b60174731d0590816414a414c025002e4902204c91b081223f2249c021002e041a02ec4030216016c208805d0842522482d84931d4e136c297449380ba016c20894890846417402b8efd00b23f9c24980af01f6037441487230e4a1cac3a687310f324b948248e6d1cc63ab4a3381369d5b016c02c8fe70142005c815947b04d639fe900829c9cdb00e403f482980b6417c02c8fe723e63ec439cc5fd28ed0176208805b00ae01744148f0680bb124c208949d20ee04d42118491016602bc02d8e6d29263aec75e85930a620174008800301c639fc2aa8eb508821fb43f791a90e723f1c03f8e1280bb016c742815f00b23a6c7b98e131d5a3f1c02e889a9d5b14c40af805900b63a6c391874d0eb24b940a28ead1cfe1bfc2aa8ebf1d6a09e49864fc780b2016c74d80170046017c8f982071d1a3a8c2fe825703b93dce035803700fe1ccc39791a9231e1fa402f81e7021d39b6201810b09261044a4e90770a5e12f409a805b007203744148f7302be07147e38e6ca00b155c0aa4fc780b2016c8028039016204043a4873f0ece1ca40c691f3233e0dcc7e391c1207d20a6201810b09261044a4e90770a5e1adc20d8423084202cc05785930ad61bdc258856b09ca028400b83df224a1174045833f10514496234845311ca234c46f86d50b8a196ca2350778836108c2108403016602bc02d805900ae009400b9125212e420478290031d7204e42c980dd26de0f9c2fe8fc523e6)))) (q (q (ReplayFast.packedGroup 6 0x15c09d410b82da13dc088405d80b60eb402e948920b1017602d83ad00ba417c2119058810350c40a9405d80b60eb402c8fe7002e008c82c80cb00ba1c8c8f9939f1f6101761d6808100ae016c77e80dd03ce0fac82c80cb00ba16cc82e816d08ea042c1a285b51b8a061c3a68759021e0b4c1bd93bf06261bdc74393af1e5d0dee02d80591fce081c135947c80bb0eb402d808100ae3bf482c80cb00b23f9c02e905d02da11d41bd902b1d6e09ac8cf947d0e450dee1d6808100ae016c77e80dd03ce4164065805d20ba05b423a810b015e02841c381a08217015c02d8efd00b23f9c17e904904ee0b6c449871480bb0eb402d81e700ae3bf41f590590c3a140c02c8fe70aea042c02e89eb084e0dec1a282db05fa25021bdc05b2056061c824838713060dec8de86d4884f016c1d690590aea017402c92411fcd0fae0408057075a03ec09d43ad83ce016c1d683eb084e40f4210903a884f0fac04080c910524bdc103826b233e1cac3cc84269053032401c805b25ee467c392873100fe39a42108e6a87d704d40f343ad8806016c1f583ac8e931d2420d841f21251d2683f842321051d1e12a8ea6875b0e3402d80b1075a1bdc9f08255026a5292204c16b22490eb605780a107590fae8f48f6c83cf020402d81e71ec210247ae874900b635741f584610e8d1d2602d80391c6a02fc949805b1c6a02fc02b8ed901ba01647a78039080646a43a4805f23e604041048f41097a3dd441487479ed6106c7b744098102079c20444278142005c73f440980b6015c76c80dd00b23d3c8cf87250ed61d1c3988039020212f47b7805900b63d3c10380c90806028401280170836108c2138f7510520f9c7a085dd034a01fc0e992011c69079e040805b00b2015c06381e7081202640af8eef1e063bec752919f1d761cb2204c081018e00e4201805b00b2015c75990011e0640ec06e919f040e09ac3918e7b0e9a16544358409211e22444ae4eb38102031c01c840300b6016402b841b08463a940c7876723521d2402f8eb31d82467c7778ffb1d7e401a760c05b00ae40dc8208efb1d7f20a406e84bd02013ade02d805928f63f9a752c5951d49079e1488ec30102031c07d840300b6016402b888f026e04e475b81e720023c0c7998ebf275e0c4c76083730706472483a4ec180ae016c7818059200200e405880af1d8e1c8c4ae874d04ee3b044394ec780ae016c78180592002031c05880af014247cc7e182af04ae4f0c1188e69203e01f48f3921920e93afe0af80dd018e1d743ac91a9231e47cc972887305664a220f3c503111e020406380390836108c75f85950a3e14ac76388bd118623940b1847509421af40c786cf0ece1d8c437886d2352463c3f488011016017c26685010aca21cc46381e71dfd3ade4478081018e100c057802102aa3c242118eff1d6e3afc2ca8ec702c611d48b94eb7815e00840aa805b04ee09c478693d31d6e19ec8104f0d80b6374c8964f09804202bc0a98313111e016c02c90011e1209dc138907527a6407a784c05700b63c0c02c9001018e00e400b802312ba47cc7e181d90462095c1248e692386407a4aec15f01ba031c01c87230e4a1ca43a687e90e8e1da44358101031e12f42ca857b12b93c1623086f69dff016c02c856d1b1e1bda764c56d08d13b0e37a8ec30b7615d42df8ec78a06147c29588bd1186239425088118d7a13f440893469d872334752805900b6400444d8ec3040e3a9c12a903a9d87016c02c900129463f0a760d28f20e93afe75288cc9d7b50848834eb784f209c48114eb3a926016c7868eb1840a3e92754c05b002e008c97a8d769d4f005c9354ea58b3e0172751c03f018201fa74ec1010e921d72743c0af00420c8c0a941c5807e03040e24e838bfe216635584e4881313b4285850f021627aa040c0810836102442c805b20b204cc75b4e7d85b621a273dd29700bd398e11d807c8103016c040840920a221640998eb0904f21d436a44098822020402d8e6310b20204205841102663aca040c82710b204cc7518e7b0812015c04084f71cf9020675184091cf611fc413840323d2216402c8057082a3b1c73e8e9d02da020470b846108ba3b041f58ea500e250fa1f5c0b101424b0c95482ae8103100c8f48037017e0fac7528e832586016474e80b101420abc33d82311d9209e40404e8380b23a7402b8e7d015e00842b6813502aa3a1c44c8e8287d702fc01b80591d3a005c011820704d60fac0408e8f046217f40ee4ea3882239ea742c8790da939ee41388590812016c7538eb71cf6167c09a8e849cf7016c2118ebd1d46015c73d816d08ea032c7548fc69d771fec24c4eb5834a07ba751c05900b63a6c13582791d4619ec75f4ea980b601ac0388e1308ba3ad2753c8270266216244cc0c71131209e42c805b104e136c75384111d51209e42c84090806016402b8ebb08fe209c7548eff1fd610540b684f720d220a40988fb31eca00ec10280c700be1c8c8bc874d022a21ac004801125e60fe2413c4111d75160e3ab88270b053aee02d84931d4d3ae635e86d28e3f1c7c266489981c63dca42cc859081215d402d802329423ae444c812f1d764bdc7468ec3211e3dc420d859f21424202761c40300b6015ca48841d084241fc78184dd09da269275dc4130e72016402b802308161044842900d1e12) (q (ReplayFast.packedGroup 6 0xdac9db4185849e11640128933067e099422f8079043a021c05d833f04ca021c0c2896d276d0616976836b03094bb619f817f276d24ce127845907520edc1da8c0b087a0cc419792ed049a0924a31860308da1bc4358893326a948f6316923c9267084c38386cb27ea19ec188935f155228345528933147546f61be91bd0da14d5638386cb210619ec1888aaf142228fc4998aaaa5db093c22c802f02aa05c40bc8331003e041c1d483b7076a302c10f833f25da09949aa86b50bfe18cc35886cb24f14d5622c931f803e077a976c32f067e117c9db5279862204da92bc69d0ded302e10f833f0552302422c802f18161a0492b9131a8e21aa43824c0b865e05540b88392981312243404ad789424d523dbd00102791c7e98f91312361093e2b692ed0ab2127c35086a70d5652cc38f856d0896113c21e946d04261bdc38287010802092c12783450cc22a0c9af8c0b0c0618041eb863318122b5c94887b710a219242e48a8095af30345fe8ad707da3ac2604c6e31812323464482b525221aec608c5c924f1302e3718c0b182252ec64d4c2787da184a3ffc6330c011c7e97687ff0e3d191e42b884f0c8d304e0d886028fff52cc2b685590d561a9c350849f089610f410986f70e0a1c041278345050e19841178023296a50dc301860107760f5c30e863318261ffc28285090a0e31e23ffc4cd100a1ffc40388510f6221dc32492910d1217243678c269827304c2668c711511304e40287ff10a21ec432492910b92304aa1bd35f18221b8c52794bb154930466088cb725221724a1b54bb856a4a442e486c124f152e61e09106a5a318e4342471fa5da52cc2b6871f0ab102c605880328e3f1aac35386a1093e15b4225871f0e0a0a1c117802329691c7e2b682130dee1c14127834525a2180c30083d70c660eec30e8aa1155e2aac638871f28454b465478a53154e2aac37382b50d82170c96854b787ae180aa5ac5bb033625b2a59c56d0ab21a8499f53558d7a4d52a58c5110a0a31baa57c7a7059952b699c90bea9570f8ca54c1d70c05511e31a83d708694bb6a2392eca94b446c16654a390ae213aa50c19d0b75511e2b6844b288e4f442dd817102a600b4010822f245e4ebaa49c171017552463128cd0a913017445b53df80ba2622976d44727a24f7c976547d8a16322aa3dc2890cfd51b60db8285045d4f7e00e801b045e02d40a953d1814a028c117802d02a54bb69ef856d08da511c22593d10d6a0f5c37b834125d9518e3638704a79303a40834c718a22144c2828c70a5db01e49e492ed0e0e1c1436382890d9608bc297802d020e0c4409d53d180f2112c9e493df0ada11b4a2392ed089e0f9c9e883410496516c3838289045e00b43428107085e04e2a2dc1710341511e2b6833f065e4eda9efc56d0896021c9ef5437a82619229f0c21d029e02ea9efc25327a301e49e493b7a76e1bda9c7d38f0b36169c6b153c9850e4f4c0bd802101754d7e371865b26bd4efe267869905994d7e2e2935ea37346e436a53b78d3a1c129d7c2890d014e3e6b0859f1bf94d8e1888dcaa68f032ca35517782ce45da865c16721953d960658f649d83187c760476581821d92913c0cb244d1196a0f84649267189c4995335818e063a97fc27325fd4bbe0be92eea39f09dc8e7531b891a4b62446c47711191c660658718a0ef1ab483b502b81ae40aa7b9c6bd1ee5398e0208e62a5ef05a4a3152f38cb64d8a960c48127bd4aa6062807ea5470a049e851e581c6479294bc03f00f94a4e06292c0842f09cc10b4887819e221a442c0cd1109220e23c888290f700dc43d528f8ade50da81bc1b9206d3d0602a8f409e1b11c47864e7b82fa39ea76cc0d51db1470e32d93b6a22b159c9c7485d817e217287fc33d21fd27a60be92ea93c7193488a492ba51e01ac037892b13c6470c4f451c980d601bc47088a323922352947c92b039e278a944c6110e1549ae036806f263d49362478289017549062459302a47f1aa41995219839e0912907c51b0b6d480643886d0a3cf06bc10051c9a636073c99a8852a38709143c4931aa2eb0af417f5111907217ba850c35d28c9423e31181cb0cbe4e42841c27f03fd4206016801b03bd41de19a833b067e4452828c0d5279140fe0ff828d241d40de17381fca0570e340d05023835e07f2810c6af0605407e8b58060a0034a8c09f48ed84664932385c8ed0e153fee0d4945a9f8f01440834f738a1212842804f6b8ade1382746c4110e911ce639c8e8c9ecb108491f4f5d834a09dc0f74f41849217f40eec1b103b93cce25885589e5f05f49c24f0d873a1102779c1b722213ac677982071d61106602484190bd20f121d9c3b306e13c262eb84510ca53c0e78181c9039a2892781c9fb039e283277fceff186e142462b4eff8a0a143461f4efd8442097277dc27f03f53b661268ec7809e022a761c06d01c605948ba4ec18d76170ca2386d09d7f3afc4d7850d13493afe289850913853aee15990cc9d6f170c30f86d110de20dc43086e90bd93ace308946c8edb1ccc3b681d29d4f15cc2724ea58aca128c2664765807e1d9273fc71d0da939ee2aa81549c6b057c066918c92bb076430148938d6614ba414d1cd0f0a4f9a2c1c2d32729017602e88c307da2362213c4bb0d610fae27b858302150eb62b885be86f71a9c357830683cf) (ReplayFast.packedGroup 6 0x1284362865d0b9254da322c6e30ada1ad437b95310cc25324a7b844b089e01e421e88530cba1914319946325f60d1419185030ab2127c35586010bfe070c1dd868505221d1c95185bb27f23b5ca6fc5671471191632e94df0566191455685c90d86549a322c2b30cba1b8c35f95270b9229cc54685072a424c5c43788790ace1e7c42687cd153e542432285bb0466548aa93c6e32a71537e5208a35147a28c435d85150c4a17241f6878f8f1e1b4a996c84110d9214e37188a1144e285450d8a1f0b921b0c1f682b30942214c38b8a2b0f3a18cca8481c32699214e36195210c4a1e3e43a88470c2517ce2b694c9119a214c5148aa7155628fc32f81cf0b8654243d1883b0f1e17bc2f986210c3e0eec53a9527155d214e2b695310cc2153ca64843d0dc654ec32d85c50c82213c41c88531432298c51781cf0d860acca2a91c30982215a429c65b0b8a190442987cd109e20e443894550ace54f451194df0b76518c0c3932caa7b073c3c454df944e28ac50a86c329bd54ee3718a25154a28ec32e85c90d860acca9cc641109e214488d885710ce130c16651af8d7646baa9bc2b32a6b528c320553385661b0c38b5453a8a63b82a98c7070e021a9c34e93330ab14d36302860107c64d32a97c3452285532ea658680aa5b20ec8478b00aa5750cc16851dda3ba1a12974c56d25d154a6186938698d3142428a8c68a5d30f5c31a85ff0d5a511c02d86b507ae18d423685ff0c0a1aac352804d25d1549e968846d052201ec12355258d9254723e5c7cb217d1e262e2865b238617bc1dd861d08da19f4342807b0cc20a443208789048d548e0c3837caa43145485f551f8c564bcaa8ec30d0db9546e3638700aa331b8ca2a88650cc2446c38086c7179a542c5b45517839e0b2aa8ac6c30c3e46eaa29d4530f45153e19e854eaa271aeca6f55118cc21a02a87c513262d54360ce85b8aa17073ca84c2b3059551761da945caa0f18cc33e5505867a49f2a81c5090a2632ba1dbc031003e0eda4aec0b9014e25729bbc6a10ded4d5e9bb86eea4030cf415e8351066925761578c08876f0edc1d4895c919b10f419f81850dda158493e94c90a9e4edc4b6933f068a1a8434e86b50ab21c0419786612a0623344d989bb137e24ec4dc85c50d7e187c9008640919b15842b388b3119a239445393570b76061ca5655018a1a29e2a7cc2b329f10b3ea1982cea77f187ca114eff9dfe310a82bd057277d53f61a28376a9f3070c16554f7897205442ac54f5839a4e42a76c5091515153e1ab93b70e0a153ca74c6a921fd537e30f86d0a9930d9c9b9c6cb0e09134e9b984d2889353246694185867e0614a7494f52a0253dc2b8845f08b6098c0eb94df089202dca7c94fd02fe116401783b7020e17fc31992788893061419f94e929ea5404a7b857108b6117c130826303ae537c0ea82ab076601e4a7695030342112433e80330c660b1487d93c901de0d9c93c54df86660cdc35682bd058a537c9e485ff02aa18cc0bc9278aa0701e4244828f273154060c294e907660cfc03c94f708be098c840833f247e0daca768155259e1aa419c523fa47e1c12a7fc65b106153f60b88175066d53ee2848a88a9f30af41b28332a9ef53dc19f818529f205eca7d54f9867e53e419954f7867e0614a7b94fb867253e6351933ea9ef0cfca748155005e24cc22c54f5867e0aa412e82611812117c94084590d4600bc87d833302f60552a74c56d29d21ad499f54eba45a53ac0ea825ca9e71b8ca78c5c50cb653be87685ee8f970acc3e554eda45a4e641478680a9d748b4019808904c153a619f856d0896061403c843d12da4edc1b4933f0d3a1c04330939911be234ca2ac6e30b8a196ca2a5399a45a4e6405d54e780da01ac46d93f50c2238a2a6ec0a329b953960538458a9c718c43128b1ca9c3092c3405147a28e1b52a6fc171034253760aa80a7005e1162a6bc3a929ad536e1a0927ca9b3213c41c92d2a9af149426f54d58a2e143c65954d38ae61adc99f49a180ba26824bec05d12f9267602e899ca9a3148c3d753e182a2087c2b993e10066021c1f0846ca99f0cfc10e83b3259e1c1422c832b06d60ed41db83a90d624ed4378808708d9533607d82cc876700941d954cb85220df2989c65b262553262828cb8876702cc22c424fa45a1a020c2c24f030a0ecaa63c6e30b921aec4309436a94315c4a5043b3a97e1c1c143822f0062116405b9323076552fe2448289297d531622c83b7075217faa61c1bf03621802a60c30905fd52fe117803108b152f6284851518dd52ee2848cb2a96b0c04a59c17901de05529dfc6d310de1e7c40093bea8ef1f2c36a53578ae24d5aa1bc86f0da14806900884ea6bf20c4432886f223651dc36853558b863aea605caaf0a261b4c437881b181544c63ce82ca98172a648598a8e830b093c21e8c0b030a1224898857108b61a0433e82490c3a4bb49aa4c5d8a1a145c62e4f079e0e21ba9aac29104264b3c38386a50d721b2c9fa83450c060c44a1b935f153a2a2c54a8a0d154a4d5451d543794ca0ddc3e488710da22aba9aac57703d63fba976c6c7259d44c619f8933a4ae4b3a0c2c24f00f211640128933030a48b41b59130830b24cc1278459076e0ed40c286b50d024bb435486fb28e1061610f824f08b2007c0ef8184a5db1ac4195870492db))) (q (ReplayFast.packedGroup 6 0x1b8c35b94c9267e17cc6508a95153a2a9451d85630b921aec75d8865262e127c88d88710a061ebc61f4f838a2e31aa1d9c43d28aa19841d94f7b8d5a0cca61cd1090da52d162b993369377431c367484f81f63b821eec185096215ac2ac94d10896113c42783dd29ee01e45a289a113752d165a2856b0dc610f45158aad0cba17247c1887e98271b2c3584b45896215ac1ef84e501f610f455685c90dda54c4a64866128a629024ddc14f067e4f84a75492ba62e219434694a4909f0614258856b0ab20f741ef84e501f6137c28186b70b421c6e99987048b431a9435c935d0da6070c783459780f6436a1eec1851376165c1ee86ed155210f42b584b11456073c2e2871b0c821684427471b8ad6304a1eec18518720f722d0d11b10722d121eec1851376165c21e8b890cba15ac371887f109654c466d866107b9165e4dd871b0dda06148e484b10ad65344189843d273242ec437892b277e140c2d085a30b2e4dbc7bd812f20cd4efea8986d50c5629ca85dc5c50ad612c441b879f109a42ec9898641038e073c0e8827514364734315878125a60eec1de84e50e1e03ec15b82cca73312c42b594d114e22a2ca9886bd154a19843c7c5c90f1d24ae9df85b713761c6c0c284b10ad610f418986ed29a24efc26f83bb26de03ec9cc81cf12562d542878b6ca77f140c28f892b925654640e790bb10de1b549df862b18e942ee2b584b1217554662e2856b09622d5431586d510de20dc3cf884d0bde17b49898641038e07441dd83bd04ea13948e680fb0f020b3415b870ea99f143c65753b983922c5a9ccd52b238542ee41b879f168b470c5a282d09f07212c60986408e3726ec0c28ca1096215aca6886e310ca446c4388839187e1c6c28184df07763c0c8e14c3f94e230fc28185170b6e2a72650c65b0cba289261cc56b087a30e238dd5130e3642ea61fd31721761aec38d4c39a8aa304e3309530968b0eec07d84e49377534c0c249338ad612c402a864580a213922a7c50d191506160c28a830a9e19144999541194224cc32281850a9e26eca8a843d07661984a3183450dc6515461c8b6315fa197414b90ce876725741d94933aa7a19166508644908b304c1154747894e2d7a322c1850a9e191461f9399030a53245d28c3b0b921afc61c865b0c3e24cc7c18b448c8b153c9cc81850a9e24cca6486450e8e15c42dd884509124b3c60487070d720a441a293b91dae327c0e78b688e8f532421e87471926327c64c865b0ac654623a3d4c90c8a10f435f93b90cc21d1ca679520aa2b29ec2b18a7ca99f1584a2a8a7ea7731c1c1d983450912302433e82910c3a1c7638e86d0a37b0af419d4cc18cb64ee49694b83894e32320c2c54f19424e640c28ca129922e0ca318345126629945148a3f1e06284414b8ed697070614650854f12662e0c2b885bb030e211424492cf181219f435c82910c3a29948de8aae9707153ca648185126633045538b8319be2fcc6678b8d0b861b0c37284a30cbe3aea5c1c54f030a24cc5c18cbb8d761af465d4b8397062a9a9dbc65f10612e0ea64843d1705302e354833a970733046058a9919aa2e0c5f286e50cbe54520c2c1851943153c4998ca0830b153c0c285711266551211fc3c1047e4b4a979c3c125e608fe11f883c92db128465641858a9e25b40c29399926617ca0c2c6b5286215842a78185194125b62a7893319422574a64843d07661984a9f94552a750ece22c83a900620ecc03c87070e020da41b586a9045602eca6e86810672035437a846c9267153c1d98079067e54dc99f8933276e25b434e8369299e4e62650c33d06ae1c1c91f84890cee328422c50eda1da4b4aaa2c5bb12ba2112609c5d51825550e3d390b8998315942b38cc0aa830edc22c84892a0d54fe2b28567152554f6359933f2a6f15840c255358ae24cfa580ca2b16022aa2422c459108a4bf2a96c8390f91549e02a83e6aa471aec98b5343856621849a153df83964322974c21304c53286018822a987b144c5f049bb92ba26ea580c1cf29e526ee2b8845925fa21142dd48cd891219f2422c01f28bd1e262b885b68be70edc4ae84588a9f01e4466844f0ada53dca64854f2a6219842f9878925d221145b389bb187a32845e58c6519160acc58093df19492c06312850f28ee07245804845a992548c50e884515014f7e3199463269a1a141a281c305223b5a422c65d27be01e421e85c90d861904427911b108a54240e181c9269a18743098aed07da2bda3c7c3ed0c4a143c3c75523887a2cac5e48bc1176619742e486c107da190442788450c2618a456347898be65324466878916ce32746508bcb039e5424a9687a28f1315b4a988661299210f4371952328c649f41918559093e549c15995370cba1e2464d85c92a6954e63639134aa6f1b8c5b18b650cb61714a9ac6c32a69549e21e8b2b0f122f1aa91c43d0e8e54863c48a7ea633053c1b5855910a71a9c38247898cba17140e7864126fa1e223a3cb6316d22d9432d85c52a264c643204645979a2cac5e38bc90c3e19742e281cf0d7643222f9c56d299253dc22788cd00f217cc9748645151e237c5148aab147e29d436282b30a0e1d1c557863328c64d341a281c32a121e743d482df03d628423a3c2b30c4a51dc0e48a108c8b15b4a9886610a9e532421e86e30c8a296c50c8a63145e) (q (ReplayFast.packedGroup 6 0x31b2616d5ad0a121454616544f842a576ca278642abef0f4c25984e4a03301d403b83389f3757ec3404e5f80f257da72cc183066938fe71f90191cbe08dc7d44e3f9c7e08cc11d8e589c7f38fc11a8f9aac0f027c05582aea68b172410a9344ac0b09f411655fb817257eab01c27d05061952b00c27d045157fe10a8318aba7174430095d32bfb01542ff516f816a45baafdc0a7055d4aa61db84588087010c95455718d5a06ccab855f9842a1c7a984c02d261157de1d480328f8319a43e187c0abeb0374088554185520992845c47b21152f6eaa08bdaabcb0b140904c7198e2145caf247a18f420b2a1dcc6af0d5a0ee2af9d02f040e3fb2af8c2ff025a0c1aaf7c28b03f557b61838310abd713dc41955e98ba24d4c32c81b12ba92e0e227846292db2e0c4b68c92abcf184480755e597662ee42898bbeabc7184459055e1807201828bbc0df22ed5716ae2882d1f0d577e0e495dd852e0902108c1c90421576e0e491b0abb3128432e93f8abaf426420890a6abab19643398228aba7174432c91e10c01572e15f95caaba3060409e55cf8622573608d8138ab8b082cae255cb858200caae4c28d03f5571e7f682051f6940c681882071fe1555e08e8138a09b555c5e64f67a09a40bc1ba8f66ab8b20b47ed55c3858e0eaaae0c6ff03020bf2adfc0eb01da1ac2adec52d0db556ee0798306ab73083c1048fda881f103c43d55b7861a0bfaadac2b505662e62ad9c9090c4e2792ad8c1a92195335e58d81eb19ad56be25c85589daf0d1c76b43558df61ac21a9c35306a94bf697e90e0a97b52f4632850f191556b6615850f186956ae1e090ec87730ee4aa555a98b8a1902ad3c2910d094dd69ba8808ab0f561c12352fd890e4bf2ad2c7eb0fe54536295914cab470da4ad0c6770e05567e2c587068e8f128c3a34b8389462e0aa9dc3692a760cca8e1c44f00650b3e0e782cf2385567688c8396ab3711dc13a809c87670ecc2f7559987aa118a2efc6bf0bbd565e1e784e4904f209c2f7548ba916470aacac65b218d4c562869314ab27197c32d8b8ca9b3187c8b39390904f20ec4135427a9b2562a414c2691051177e1598717114a177c43682cb0bd21b3a9a1c6bf26852d9e32f865b16cd431e36790c7284d258e03d8962ab23508426853b9a7725422a46c2b32919563ea31957b0b25419e0e69066ab1b0acc36288568fcf1f9c41e558b8b8a190aac4c1cd2b0943b637190ecab0f1e4441f45118a220f047525585aa1250cca135583839e5606a459426aaff1b943718cc6970f17245c3540f90ce1714a07557d83d61852abdd129091e518aabcc4870b2555de244945d08b1497602d925caaeb18849c8423f8a2208faab9c3b1080155c62ff805503b118de296863725f54c5635e9314aadf02e41449444a2431984890556d887a0eec231556b85d60ccaab4c02d006212eaa9ec3572a79559e33a867caacb069c38787812399558e38487d107894cc635e9330aac315d4382555f8d521c0a9a4c6bf26923a92aaec6750b25556eaad86250c4e2bb24b8c9710595556e631863115fd556637286e31921555e5f38511177d555615986bf05bd326614b837698e32f1428a8bb898bf1b2c1884c5d98be31c462e9554990b428c7bf859f215131a6aa5833298bf317c634955698bf321464c850f18bd555e63c850719695556646850b18cd554e24384892a35554619a833700ee552aaa7c07500ee0cdaaa6c48f21bd552e16182c5006554f619b833500ee1aa4a9e54e9a9d2545aaa4c3570721551e37286e3199d551613e822aaa83129c5e8553d86ae447c19b953b85121c0aa9bc6bd0d7e2f42a98c0b90b2554ae199952193c61ac2a8bc3570e094d5624f869926a9533635e850f262d514e0e482caa73303eca205355a99a1392783c1b503b12afe0e68abe99bf0af41b3833499770af41b3833296030724a84495d89fa203c40e492b92561a1c34994408be7432443786970f590ece346948a830b06145a283b28b433c1c36a43b38be60ecc0c285a112ba15cc35b94c9267e2c0465d8cbf199e44245c68cdd19be2fcc25386c50dca197c9aa4cbb95422a9ca299399277e32ec369931710de1b94349879f2a2e2deaa75c3450e39514e281850d0a2e1ebc63753998ac62a622f9c1850b4230fc2b986b7267e17ca2d0d3990b411c6e0e682d08b4306142b584b10ab2053c1d986b700f2112ca68899d299254c438d933f0cee02ec2d084b10ad65344a7583bb28a633745c68c8319be2fcc0e7865f0c425424a8cd4332721514e5558aa728a628a2a75c46d01aa535e31d86848b430f7c27284df01f6140c2d08aaea94b143428b8c6ea8a7197c76053338cbe4cca9dfcaa70cbe28a21d9c3b3030a4efc4ae53e1894e14f24aec6b70ae6257422c83b529ad4efe1d99399830a1adc258856b0ab21b1c38d495da8624cfc4ae53578d92149489d43b3830a2d141d94b018d4e12cc1eed2cf08b10ece1ee83b3030a30fc35b8573267e17cc21e910915525154330867d0c3a2c02999c1cf26ad47260e781cd158146be06a808aa2132a8c2b18a9aa1770ce419a828704550ece0c283b3187f1adc2b9943087670f740c286b70ae62d1461f865b0b8a4cfc1d991090ac6288485d8a96a213288c54f90bb839e46ba833c1cf15753aee2b18a08987f06141ee8b450ae6) (ReplayFast.packedGroup 6 0x204365850089e71b2c49b43a582021dec0c6856700ba0b4c45e88b701021ae4280418d8d721dec36988790f9a0df443b882f0b5e03441bc826d02de11d4447805d22810406365877b0d721b4c43b882f031a13cc436880b10de1e7c02e86cd00ae0e9449b82b32a12510407d857d0b5a040425e910b0a5e061c09c45ad90f21f3443b882f031616b4068837c8afb037425584fe8203011402e81010e7e1ca403043a58ef61ae427980810da621dc41785010afa03ec3668057074a1ae40408501117916a6ae288fc8afb1b4c4378801222a5104159893a8a03015c29190d9114e04e41599398831b13cc3bd80810d72015c49a897d056606344bf852321b24524a20418d8d9a1b4c437880100ae44544f580fb031913ce3bd80810d961ae43698877105e1b343538057127a0acca2080fb0f7a26941d2d10b031b061c93c4081a7f61a7405980af0a0206342c980810d5243fc35c86d310de213434e86a7260a15b421e845321ea22b446c88df268a2282040c54b010106369fd877b0a020e94279818d0d4e02bc0108153035b15b42ac418d8d96229c02e86b90da621dc417857d0b5616a4067837305661f2ca208045035a05840c6457d8ac6231a0d6c6b90d961b4c43687a910ee20bc43783730afa158c2d480cf00ba1b9440587a910361ecc3cf82b305be0b8430c89cd12de129c859853f236646c494884fd035a0e8c23c804504e23b0a30cc1eb02be4764033457d927e276c159890505bd14063bd850d0a0113ce057802109e353a40aa856d12b10e963bd93fb09e20e9446c805d0d721b2c28686d310ea211c437879f09e613dc2bb816d0aea1a9402d8059129218642be90ad131224ec4a982b30dce46c443081c30b8626cca4286030c0210bc801457d80ba1e7c35c86a70afa26344d586e7056a46cc291886101f6170c27183db13a91866057802129d205541ab87070cc21b2c35c89590ad623f4a4286270c31256634e943092931434453805d06e6016c02c8949113607ac74d9002929327940f5889a874b1b2c3bd86b90d4e24f415985010da621bc43a886d1002211c3d487bd134a159c02e893d139a05b42ba890128f2189c16f83450e0e198430c861508fe1a541d284cf07e643c4afa47bd80ba53444c5450180ba262c35385008afb25642bb895e8af70ad418d45018a061ebc75f44f1a7f61ae436584f1127a2734159890128f2189ca0482e289e31b2c2ba877b27f61ae4286857d0aee15ec278894913b60acc75c940110de21b43cf87a905c6140425090ad137114061b987bd04ee202c02e8501035a1c5c1d283f50fba1f7c3df9165069a07c410291b08f7b09dc37382cb069a08140d2930d0f7913c63bd857d27f614341b986b909e21b4c43687a9101614041f68eef05660b8ca00860f03d607b49a186e728820d3401c87bd23520192777c6cb114d13c63bd85770d9615d402d805900ae12842788eef290242b4a42548180b6015c02c8eef0d9624fc482c1eb120942b634e86a7215950de15c82de9e9f0eec2194e9b80b6016409981351d363d3c07f91ab818e06360c691ab00c14fee36388e4a5b7102c84350ad8ad602042ac4c3987b64da2040c0af004202024f5c5670a2630e24f2c05b00b23f9c27b8fee93c3070c2d049c38dce26be15a871693231e7c37382b50e2e20c42b09354930700ec9f192da928310bc2724909a742018a3bdc9090ef627ac02e89910c7256f43bd86c713d524a69fd86ce8ef7279435d95b300ba26444d7863513c250dc4c186d110ea1dec49482910cf6270c4a081cd2159270e35d86d110f21f344e1492992521a024f3c4f710d5259615c834705bd24a602e8991135e18d44f089292b66279435d86d110de1e7c4f3833f0dae25924f3c6612c7619bc4f35437935e50dc330892906820aa44f2805d132218d44f085c30d7656cc33789e72c76210c30a9481061251d2b1dc65b106e21349c893dfa7be54faa1bd32312514f7e0e1821304b924a64f2805d132226bc31a89e10b861aecad989290cbe4f7a4d7c9e50d7656cc4d79436ac730aa434254fd8cde4d4a4e1d4fd28c926be02e8991135e56a44f049af938601744c889e50d9a58e44d783d52b3158e602e899100b610d24d7c80100ba26441dd8ec10dda44141ea89aeab53016ca235325867e4c9242cc8590c05566675f89bf0a0a27aa913c473244d4bfe0b392fea11715d4845558b8cb656a2a9fc65b2b1554562b99598a97f54fca8a52d38c9e52fa77ec65b25a5398e19f8efc8187030c731529781824a5a9bfc56b26fd58de364830d11ad14de3728536a0f7031c83d563582be57d2978c41b007a0182435d227082243bc435801100064bc2419c06d106558ce15382a10175586e2b4961aac6315c42dd562f86ae0e4c153953cac5b1b1c380828f28c558ae2c685baa67b0a3c99e56298a3e3daa99cd3390da14cee33a933aac4f112c2ab56258b164b3ab11c38f2c430a0c9e6561f86c20d7c05d561d833e0e4aa86c51f2a19586e2c385baaa930cf4aa4446b80e601e4235561980ea01e42ae56178a72217ab0ac5d307a617fa058c0ab016141363ad872498e331c482656138baa075430054c3a98608bab08c41510f5521ea43871c9f9f3f3c1029012ac1f098c13282a3045d583633996030d01582e10a8242ac13189c61855ad8c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c3a691790efa0a6c6a789491a7211cc340849b1a62166c6a586ff1a812526b3196770d6603744a4966d02260b4c1888199070a56846ed4d4f85420a6cb3196771bd234f449f80dd021624146f98df91a9e59ae2aa90dea3eb1bc42364d8d806210026a5d6770d3a1a8c3798307051a4fd40fd93e526160ccc01681a302a6352cb368d2f1a5633a46938237042d352e69a8d4b01ba2412698d6770d660c447778373070a34c46c64db3819603246dc4d318e461cac3a687992cda34f46968d310196081c8fa4d8d9b6636340648207233e09ac6eed1ef053d36feb3b82a1053659643598d431b7e00e406e80c91bb957b6b31966a9bbb0184391874d2cda044c6ee82d3070a0c4240ac69d0d461acc951838d244657b2150d6630d661adc15041ab834a06ac16541f3834a08140f9429bacc61acc35b829b0543100c62e429bacee5a140cc8129007205cc02b96630a061ad435b8dc901960184394881505420eec26485190b363734b358433091626a4b3a80bb1ae20a6c0ed566b8d661adc62e42a1acee04a401c8dc90196018439687fb2cc65964b35429b84ce0dcc379823105420e3c6d8828b01923624030820705355a1635b96630d6631742019677025200e40b996590d6a372406580610e4a1cb439887fb2cd613246468c872cea06842f980d30cbe4b7c67a566b9b921adc3598c5d080659ac6e2968388e6125ab33cc9f039a2c0ab31d6592cc65a0c26484bf2cce3adc5465683acee598c28188c303360654b2c86b50d3e1adc64389a92cea17cc32d8c8b0f12583405d8487091e194ab40c6bf23425422945c05525160f9ab3fc1cd142559deb3b86f12cc614542898a6b0e962a223a9c753160d59f612b81daacf71a5c16556778a0603ec09c813f2cb21adcb3d8bc12cea59dab3dc6b30d6e3234b2c86bf0da221bc3cf96752a1159e63908848acef1adc35a8c870d66323417694650be6196c3378c8aaceb1ad435b8af7039a321a64ac6b50d6e32540e68afaace7197cb274eb78b861aec3688eb710de0b2441b85f0a2cf459c2f65671883a10846f0566f810e0992914d22900c943de37886a121ee4e5c878855cacdb05acafa54118b865042b35cdcf0856370ab34c0cb25e1599e35a8a8aaccb1acc53b50ed8cb643b2b31c6b31521598635f9338acbf3afc4e752098d6a1adc904565daa0629fab2dd6210cf95966b2c8a070d6a1accb2d8cb90c4632f2b2dc61d0a061bc435a85130c5a32bc4e589c926c31a149b085beacb31acc35b8c8d0d6a1adc643862d15ed595e0cd85beab431a740bb81a12cae0d7cad0565782ee0684b2c88c30d3a02ec24796570e05596637886a1015a5866b0c8592acaf0e1c340565589de13b46f65653856a0c7610a831caafb1b0cabe56518cde19f28dbceef210619fa108d1b7042153a60bb817129d155261ab957b28c644a419e9548ac470cc44f4952a90830acc36181eb28a61854420879caa93588caa443b5876a154422c514781f646cc28191469e5f4c147978556ac9f073c2f9564d88263f0ab25c1cd0be559262b983df09bd588624796209cb305f472c56478ada155aa1bc1eb286d59165a58c59042a2fe27f0cfe1040e08147d54fe19f22082c7f04f5f8196031c7af479586ea09b43ca4fbd9da6082c14d4ee79e8a3e447738e7d1f7926e64dc835d28ca0e540cc933aac871adc2b586f6ac831bd413053498a264d22b1fc05309bd448e88284a1224558f6110833706661ab407a8e7b0cb14a262409288ac7702fc03155c3851208baad9c6c303d62592ab0d61f0e0952162b984e68edf07340e48b328edb010411d876d01851cde3b787369da700ec7695481841e019aa3cc03b00c151060ff81fb05e2454aa10c0e30221452e2b7914aa7f74fa411453df82be46aa9ccd3e922250a6e8f7829aa6e30e0437b517184da45c2769c20b00bd3b4676984131da14d162778518a61b0e8c23c83f4a4f700dc030520f8d7e1af45da431b85720c6a8f8c17d02a538ae037806d1c554766018802f2b85452651c8a0b03d62a7a885ccd11936144c66d50f1890a0ebc20050ad801a004c8b150a5890619b281bc45326093cce2b485870ab13bbe14681fe8b0b16142db45f38be60ece34483b28be717cc3684ec3819242940314e9b8aee4dc2712c86d1d713886238849698bf01540f04c098ade483a4edc57308d91ff63fe861293ab302433886529373064c1ad839493571e9c8d8498d8b8a20ec42893df0bdd262e1a091f09313015472f49838c22182c82f497fa2a607f24bec07700e6097c475479b81a20a7424b87fb0f35257e01c80df018e0514826806092b340dc200957300620bc40fe494982da13b4afa493f88f20e8c1f9493781be05740a2422d845a08a40df8652926b03bc73d490582ca044246fc16d24f5236671282091c41186e2e8865489e7186c27982e2914319bc33f488f8cde19523dec56b1e651cfe29290d68c33061c1c395610b5516be8d99421222916b606480628afb08144c14501818e21cc01c901e89e713d438b410187aa10ca040c6c701020404281805721b2317c09e41018d8e040447243a5a0da416c3068fec8203020408088b2831b0d1c2bd41018d7202040808eef0566510407d82d3030e1b3402b9278820304043bd818d0ace0e9427986cb127513ce02e84f30d72) (ReplayFast.packedGroup 6 0x34a424e8d3c95fb0aa435985df06220b4c08c812f01d2039c58b875315fa353469b917f21de1ca4b389478962f032c0638d5e95fb0aa435985df06220b4c08c8133025e039c06d86f10d6a1adc3a9841d28f21c8c396874d0ff616fc64a81131a52338c6a1820d0bd22bf458f8513162d338e33d8d3d1a8a11dc7b2475385521acc2ef831105a6046409980e901ce35446f18d3f23aa51e22efc5df019637222efc11901ce0aa415586b5210235c401d85df0042009c9168ce308de00bc00d86b30d6e04f46e496bb07ce370c3a9841b23ed338e23781310342372c579c595257e37222efc0b70232039c69980e91a921ad48408d710042009c01682a30bbe060c9518dcd1ab204f46718af31b85338e063802f00361ad435b83e708523714b4f8dc895e7008401382a3005a046407386b5210235c40748d490bbe4a8c6ac80c71a66036c01787530e461d3408584011b891d4e9788dc88bbf34cc34e86a3060237041008d89040a06948e74119854600b42ef86a30d42046407c817b0d3a0aa43598171026e0c440fd83068bbf4d8c3a986b5210200b435986b705462bcc08d812b025a03bc1008d591a9235c46718d8902ba08145068a05140e41ec50989fd09421b142b393170bca177a579c6b521024d8c0108027245a5ad4237802f00362bcc6bd8d0d00724f8c23786b50d661adc1f38d75083647dc9784af3a6c60084013922d2d6a11bc35986b700762bccb5d96ad097e01848fbc72d0ff647dc29756bb807611bc9f1c4031bf749dc0304af38076036c9b182a30042009c91696b5005e006c0168d3d2d761c8c3a68af31bf637a40858df9090e37cc0fd807107464f8c6ca4dfb891a10b433e4af38d6a1acc35b83e71bc22bcc31d8dfaad771ad435994792d73100c31d84bead6f102c6f456b58196031c6af81351b914d8e3a986b52102036c1548d7d00764d8c169811b027634fcb33810f21de1ca46f18061019637da6f1c02f00361ad435b840307ce378c20d8df6accf0b4c04b808f02d64b2c6ec82eb1b2d4d8e35993628ea70aac15182a90a061ad48408021004e1bc43a985950b7e16dc9e6848b090e11bcb3381292d66343468e803b257d5ace01c829b257e37a42778d3ca57f032c95f56678a061ad484080db005a04ec08d80ef040235246e48d711b8a371c6c4806d019610841d1857c8ea71d4c35a90810d461a84a2d80f9025235c468995cf992a0a6a3a9c5030d6a42043598753192a573c6b84c958d6a1accb338c950a12334c0e68b1aaccf1ad435986b70a0a1434b3347538d6a0a6c6868d1d1a16169c3a956b1891a1002b57d6af0c1618346f856af9b3e18246c74c6b8a1231aab56c6b50d6618eab55d1c5092d47a608e8306897f12fc8f48dfb082a37a2a0ad3f527de098a8f4d1e9097e100c33e92651bc147a625f841f1bf53796018801f282912fe20d840323d212fc6f29209809e482225fc423097d47a633e84030de21ad435186f30d6e0aac1518de52d5211a4131864f23d20ea4244922f07ce00741178e59030937962118de4ad531bc435a86b700aa11a41d483e6ad4f09d49d456a5a31a3abcb51c01107e53ee6b508fb9040a3fc2b50c209041a3e1ab4fc47513cd5a7687d817b066516e60ca85b8a06356e4818569baae2076aa46c2091e7547fe2b38a04a12303d40a94fe19f0a3f820a1c0e30e661cbc39a918f0eb21da48bf91ff0285271e1f3803118bd266e20a9090922314ac36d489f938e245444f8631138e2444b47899a938f227c31389110c4a5a3c47d49b18b8a1afca4649a99352142428989c6935326a428689b0ad3301e40398ec8ad2f128428484cead2b01e403b8075066e0cec37a86af0ab92306460856711562342b49c51b0b7d5a462b983df08d52446488889ead1f01e403983d708cd5a3610a940ead1709cc38a5449867a40623a4c61d082a1d2244fc89f11d13e16104820f041a3e12a0cc4792891237632e960b28321e3244fc6c70c3a56f444f48bb8f3e542244fc89f11ba18a445d5689815602a411c8370ad0f01dc03a968586ce46f2b3ec07900ee1962b3bc4db07cd59d6491966380ee01d4b31566d80ee01d419f8336acc70cf419b56598a5a4beab25c6f507ae18d4236860523361a12a70c66f29c2223aaf6d0e908d15686018802f058d470e25884e5020a3cbc08191c2ab1315cc1ef8858aa07196cac454af9dfa330441f868d295d52a65268567148d47c601784b71d6f4c148f88556937726ec77e4dbf950a159c5514d4f8dda352e316964a9a63159c53f4c8b867e312c10f8c68989700cc0a8955093ab01dc03c929a87cb0f94a5449718baa07549ae47ad8d6a59f225fc4bf1bf513262088d76898f113432944bf882237ba150c4111bd50a6e461850301f60a6c09d967705420e3414881872cb21acc35b84bf191a59d461a837d0f8e1f243cf887112e112feb3b82a1071a0a440c396590d6a1acc26484bf0a2632e46258b0d039a0df43e388370f5a1a5c2f844bfacc62a22150c2a12cb2322c26386b50d6612fc65c8b0d039a1ad43598cb90d3e53cc4ea8cbe897f12fc26496632cb21ad428995031d6e32c2645c6b50d3e1acc35b8c8d190e59d42f9865b13aa322a150d6770d3a0a840bb894982ea1c12150cdbf2bda0a8421586f121e2118a150c2a1007236cc030872d0ff6)) (q (ReplayFast.packedGroup 6 0x834391872511161df43a6876b08de4734087811503a6046418a80e5236617840be879d1a4213e438b4b1780de19ec68e8d2508ee477c3ed919923520864978863f1a2e117468d49e5818e127415486b30efe0c44169803b0d6a27944394af385521acc3bf83110eaa04b4099858505a6177c126849d00761ad46978d111aae21cc06389e5a1de1ca4b5c80608eab161415486b30efe0c442ef824d093a044c35b875513ca475409c49e585a604941778d0b1a22345468780c704e64b2a3aac58505521acc3bf831105a6177c126849d0de203ec09c82ef0eaa16fcae747559ac236ac6cb80c704e24b2a2c2c2a90d661dfc18882d30bbe0934039849d02261bc434e86a3055608c40978135025227942ca81950b0a1d54183922308de16dc24596b31a7e599c6ec8df701ba032c6d5881580de5a2a3aac5950d3a0bac3aa889b2c4a4a8a3aac03b041a08146ce8d970cf636546cf8477257d161637886a30de6347c6888d070e9e342497081550666161417588151a1e016c1028d1909de24023a7c1a705a645fc3a787552332459410b8b1693cb1dfc35982a9025204d4097831105a6177c126849d055608c44f28d1f1a22341c64a81a715e52c5e68a82eb25ae343a579d02b28b6056c0ba8d09022a34543a79199042d27963bf86b3055204a409a831105a6177c126849d055608c4ae78dab1a7e069c06e9667021e1d3c8cc902b28b605d46a882171bb10a861508df68eff2c5c2ef8073093a00ec15582a305521dfc095923b02e6372c2378af303411dfe35b81130bbe2c5c8ea824d1b4201cc24e82ab0552344c699813b034e01bc1188dc92d6a27940d0945b02b605dc0ba8d491b9a370423a82730efe085a4f2c5950b66373423a92491b9a05b406e806f0e9a1fa4afa810b04e609c413a89e51b8a37046e8848d25452c5e6ac80c7093a177c1268da1034e2c5c10682051b9e362433d80591b92374423b8ce90e4651e497884030822338c6e14ce984ea01bc118877d0fd208640ad81630c7e04646e684871b8d2c5e6ac80c7093a177c1268da1034e00ec118805f0e4a1cb43b587fb03a62c5c6e1845d1b8e3724238849708061044671d2091b892c5e2f48dcf0cf637246e8841b2349177e24e803b0386044c37982ab0552098c6718b1701960184391874d19e633d4359831119e20b4c67385df026a04b4676887319d1177e6788ce70de233fc14d8c950b7e1acc18882d30252177c674917f19d533c6359831105a61bc40998125025e33fc67485bf19e233b2679cb170196338c8fb4cf1992a057c08a45df80ee4f4c0b8945b0bbe055258bcce31bc5177e378869d0d461acc188813502520c1c2c29222893b177c6798b1723a6032c2ef8cf30d6a502c24e82a323a233c467c92f10e5a1fec24b846f08ea11cc6808ea9279933c62ef8cf323a6474406586b50d6e01540ef81af19e233dc682867d08ee496c24b8cfb0fea18448cb91a91a07480c4314cf78bbe33cc35a805503be06bc67891d30de211a401180cb2816127415582a30cf61224681923b02324a8c1048ce902b6449467b51d1a3a608c406591d0a3a747d48e951f7846247428faccf30bbe2c5a8e9c5df1bc733f46bcc23110f533ce2ef823119de02fc8e88ce38d6a1accb5c45df84ae338c67985df0806106c9048d748bbf0224679805b19c6177c12b824d1ada01bc24e86f10d6a1adc1518d791b0219ec92d8d8308c611dc13a84852282056c9854d7999e6016c67185df04ae01cc24e81130c3a35e433e84752c4235fa679cce30bbe095c0898d77082233cc33d8d811bc610d48e951d58096041a8e9c6b52cca473e5388de58c5a280a6f1c41108e6095c0278d798d6e125c08387f51a1a46a4af04cf399c6095c6bb841108e6177c1268d6d1b0633cc22e8d790c7e0e8c6a6cd47092d33ce12b824d1ada360c6718d77082211cc2ef8073093a0a8c6ba839b1a9a35e467980592bce35a2679ccf3090e4f326a6ce210c7e351e3f987eb088533ce34e870099c7095c6bd45df84ae032c6bd449d85460aa424e80c7017e354c8e08cec893b12742ef840319c6095c6ba8d7b24121322671c4030de22c5c6bd841108d243a46bb4b1788061bc4b54846c8bbf0a8c15482310bbe35ec8e091d119f9177e24e82310bbe2c5c671887b19f1338e378823108d2338c8e88cec99c71ad402a81df035e068c01186b70492379408982311f8e47446798cf119ce09c401c80610e461cb43be87fb0432221c24b8ce30c7a340404c8ceb21ce14c44af4ce3910e125c680846f02fa046258bc87b19dd2bf602981068bbf127412b8d7508ba127412b8d75009e044c35b8d790bbe018401c81071a19177e2389276893b0a8c1548231007a12742ef82571af6106c03091a90e5a1fd457e8e211af12bf612b80610e461d646bd824d1ada044c35b87fb110e35fc0448497020e39ec23b8d0d1a8e360c92986ff062e35ca3a9c60d1ad1177e1dd91f4893b00f46a98d5f2382106c67691d325bd046635a86f3055648b491780732819044e35a86b30552420408c80e701d2177c188812f02660b4c0898d7d1a56351c6a9917f0eae1fec6bd80c7242d044e08c85df025e2c5c35b86b515fa006c01783e70de2046435982a90bbe04cc09785bf08060c4416980e701b61d4ca3c8c950e461cb43a687fb0226) (q (ReplayFast.packedGroup 6 0x383a4f2c9e51c1d33ce2118d4492b30324769471182fe05ec6798dfe83f31c440fc81731c06031c0c08e1b02fe383c4ac815b00be46a46ab90b51c1209cc23a8e169aaf34040fc48eda7ca38120fccdff03f223b26a2c475240d23b605a81fb1c0605d470781711c0225640dc81b71c120cec18b89fe83f325640638d451c3e48ec0d781b71c0a382401d805f0e461cac3a687991aae383c0fc88ed1b3d355e0ad817b1b8e4e8c0884d459b463514388c03b0e2238126a2c9591b1a031c0ad8d4500be00249f84d4592b2056c0638d8d23d6460c700827b02f6383a4acc15b016a4f949fa81ff1c0a464470482d31a8a387c03782751bfe383417589591c2e380c6ab80cb02e24e8c38a523b816a07ea8fbc4731c2d4646702820d0416367a6c6c2d3016a07fa4acc0b512b20b4c0ff495983f238740638e0f016e339c3888e050416382c706867b1c3e36344ac8e129b1b056c13d84811b1a13dc70d817d1c024e8c8c5c06d0e2936368c8806f0efd07e66c681f9041a3ef69f78e0483f307e470f8fbd05a63bba7dec0c702b602dc3888e05007647ac02f8e010e461c940be874d0fa6386c08a810f09ee13b40088e131c324c0c70884191c2d36360638e0f02b602d4705826d06ea083c6c682d324d2462a6c6ce0f06ea09b406391e71c0a3ef411991f683f3031c0fc8e0102fa363290bd0b500de38226c6c6610e0d1c4605a93e483f3485c0ad806d1b1a384c3048481082a1c440fc820d035e38126c6c0b71b1a485c6d181f981c601b40ad80b503f1485e05a809104ea09ec1378e091c1e382c0db817f02f637fc70092171c0a00ec10691eb243b0b4c1005217a2b20d949e1520584f211bc3355203805a0bdc8fe43b58caa0ed26e3c0312d62371c709488b84d2222c70551fd82fe04828fbd0b51c1147d6277810f1c32057c09a8e02a3a709fc9f781ff1a8a38128e8c0d7247545a6238839d0885458600e81faa11b09ac7cac67b1c153aa6201841f07f60e9c7084d9f9b3e382a0fbc3170291003e0b582db022e1f6c8d38773001e07da08bc0090016045a6f1c28b19c2381a6e7c26904660a726e3c4f71b5f1bfc70d488b9c2e355c05e8e1701ae380c4458e07014a371c7098daf03f5371e06b8e0302be01bc70b80bd082221ac27b94791c361c8c8d487e904e609d46d68e0e9b5f00c40538400911701bc0af8271040a222c892847508ee383c70d8dad8dfe387a6d5c4f71a2d17a60b185e91c05369623a91fc9b4711dc70b4da18c7a08ba6cfc67b1c39367670d8d9d09d6359470c4d9d9c361df48bc8d5b017a0fcc00680071c1a018417782ed2352381c9eb8e0e9b0b058413687e884e701bc13987da9acf04a47064d65825a38326adce171aaf11cc2388e131aab43c470a4d5183de45a40334d45840a350e70682ef1c0d34d61d5939c9a5f19ec70f4d2da11a3c32693c26704d209ac70493f31c0d17a62088e0b01a2082c01d80630e4645f46938e0704d6069467081ef1c3e0b4c24784891c3638549ed816d02d217a46ff4d278822382c068820b0076018c39587990e4645e46918e1f091e122470d8e15127e13dc2758dff1a4b04ac70c4d239c16082c068826f27ea0a741198e089a374ec4208820b0076343a68cc3831c19345e0908dfe9a2b123433e4d11871a3832687c0cb00c53426068849a9a0b08cc9254d0185de38323c3c2750f0d33fe353870099f3121c1da4cf785d63832679d17f1c0133c6037949c99db0b4c675ce09272a3802674cce11c2d338e3088481232e1dcc1fa80131d6533860688279040e30762089288962f18f433348b18002002c4584af380e211c439d49e5a43a37fa49ac6ff1c1e059c0b58e01126a37fa439c74f1c191dfe9fa8e088efb38343aac12d082638623a7c1291c0605742f4d3971c01178621594688bbf4e142704585a6761a0225fc6e3097d13e619f969c897f1b943738c1c893b12747c9826d1f29127613482731f410c5606592051c4107ce31d867c823312346c695c88227037438a40e582261acc154849d0bbe09343bf831105a6039417582ed0232031c0f9867b062a4b2c13882791b5d0c560638d851a5a0c546ca8d9f00de057c877959a83e70464063877f05521acc18880e505da0bac16985df049a127401d8113046212fca3c87230e4a1d348be876b062a4b2c0f98279040a06948b081d31b5a18342f48daf1b4a368c246926c862b1adc696887323aa343a08cc77f05521acc18880e505d6161416985df049a12746ab8d5504e24b2c0658d5e81cb161415486b30efe0c44169849d00761d54096813301ca356c6858d2902d6037408790ef0e52046425f8d65041a019208cc5850efe1acc1548755025a039469481331a1603746ad816b15e60c44169867b1abe5ad46b3847710290396579806f0efe1d5409685df093a00ec06380e51a6a058413981190cf634f46a284770fb646a403092f10806104469b92091a710466579877f0d660aa43aa812d01ca34d41398161018e12740d3806f0d461a74188830700b2177c01d8231097e350ca3c820d0e461c94903877d0ed611bc10b81d30232349c2f4817d1a6e350422e847b1a750396063849d15e6069c03786a30d3a0aa4359877f06221d54096830700b204cc16985df007608c40af89e519c234543a782731a122c5c25f8d2328f2) (ReplayFast.packedGroup 6 0x384c30883a30efa0fd216ece151c3e11bc03680910e8a1fbc3a188250c7a0b7429c8e1b0916384c308866685bb11bc22242d588de036c016848d091e12247098e1b1c2a14e497b83a31b4107de0778e0100da03c404880db005a0d140b387832226492c8c081f708de123424784890e8a384c70d8e150fde14e497b83a3062e429422341f7a49646043c1911301de38040b383450ec2381c07880db005e00b492d92df05aa385496b8ef321ce382429881f685ab00bc3c192df222603bc700806d0122059c3b08e0701e203cc92d87430f0a492c3df9181068a036c0168ce70c9a3bcc70486f903520c5c97f82170d62432c0a482dd05aa170432e85368c9b339c31e86f90d62193495352df8f06444c0778e0100da02440b387611c0e00bc07880f324b61d143f7924b23020d1406d802d1c364b7c70a853925ee0c5c7048ef30c7a111c1d19268a5bf380496b81ad835a116296bc63d0c9e4a9ead88e08a4d35ac4709525bad6247de8fb8e12a497444c0778e0102ce01b40488d5b0139462637c86b08f071e0c889c0cb1c2d429631e8ef31c111e0e70f80ef1c0201b404881670ec2381c6d187450fde1d0c412802f2226386c3c186110c16384c70e90f107fa38542158e170a723c3470847838122429431e8782a227368c017929f1c2638343b08e070c2203bc700806d0122059c3ed91a9232e1d548c4478381de38040b383450ec2381c0788091005a3bcc70481a9062e1e0c10b82311b4633c410293091c091e0e036809101b61e0c8cc918123be0524240847d0a62384c87e8e149de708bca38822a8ec334043b04da1888e0c4c6d04761805a0802048c26701221d7601681fa812b51c4779833a8123099c0108027005a05cc703826b04e2382c7048095012248b411540919c0e09dc70782791c3e36bc70382711c1209e470f864f1c2a18f413b8e0f01220cbc70083130136036c29c92f70ec21fbc22240919c0e09ac7058173004e099c04a82771c1e00849518e030176385c1388e0904f2387c04d8091005e00b4673822f22260a9c1b882c10dfe492c70d80f32d6237fc4f38e12812b381c13c8e1f091238542468e130746123c70d82711c1209ac70582771c1e025413380db005a19e4115822f04920c4c1978e051c02069497b875d00761c3a925c6fb0c9a1ac2924c7010d4a194a901c16f0e9e0bb470751d382da058c6ff8d671c05351e2cd847501961fa43f888889a0711dc70a8d030c7e0e746a34cf38062100487896b107fa11bc2458e151c3e386c03891d31c0e06dc704863f19e610b42158e191c22166c1ce8d47111133ce0db8e0904ea06bc7028e1b01963874106803b19e605b40b78dff2406383a8e9c48b1c3611bc0d191d3240a387291dc1631b4948163058279041207c43bc87c32409474e201842d08563864708859b073a00f444493470fe608143f58e05088606c48c8c63f1c11434e0b591a9019609cc704872300121fa413b93f51c0d42360b580cb1f2a423439191a90e9a043c0048eaf1c3e046470984730eff09cc3bf508d8196339c9788e11075601842018411203f0ff47094f9580763ef2757c47704f61f6a6cfce0900de1c8c3f48e0d1b1b383c0b58dff02c235160948e028b5b081c2d64d038196385443ec47109290fde063806080cb1de48be87e10e460fd4003806485ef21f40b7816d02c6383c6ff8e030822120417b80cb02563864275859b07ed0bde3088e0705ee420a43ec4110196120413a806f013a1fa43a290ef0e461f8443e86111c0e4fbc8418e0505a600ec03191d31bfe13dcb5188de90fb01bc13a848101961d143f087e90e461044681471180de08cc8af41f99d5e0fca0b9c1731c2e21f470980b70842106c6c68e1882e7385c065887d1c2607e4703817308ee11d42388e1f1c3638540c0818302fa0ebc6ff8e0f1c020b6c6a2917f041243bc70e87290bc205e69788e1082e7385c06581f91c0e05cc0368001001238040bc817b1bfe383c80f92e482e705cc7018e17019607e470387111c3a08246a28e1b00ce1cee39687fb110d1c460fc8e071b3e387c8468d9f1c3e385c065871103f2381c0ad873b040e3e526cfce17019621f470981f91c0e056c05b82790fb646a497892831c2105ce70b80cb03f2381c0ad817302e205d48698dfe93cb382c482cd2f1c391c4643e8e131c2e056c388890521d2385403891408e2307e4703827703da07a47078d9f0e21241643e8e1303f2381c05b91911c3248ec70892831c3a0824482800113c948ee70b81f91c0e056c01e92f113ca1c8c0f5874d0fd201b40048e01021e05e46ff519190fa384c0fc8e0702b610b42148e1d1c22082401e8d55a40e01c46aa487d9c2e07e4703815b10fa37fc0bf8179030205cc7078e011c36380c13b806d019e10446d25189a31201828c5c405254d21f670b847303f2381c0ad887d1c06033c8c884f71c36060c0be90d39c1e38049d1827705b6462a1fbd0d307ed464670b887d1c063d7623980cf10d521f670b847303f2381c0b8817702ea380470d8e0f019613dc43e4dc785b63d726cfd16b00cd36369818e10920b07e470382091a8a386c21280670e4646a43a693d71c1e05fc0bd8dff1c0213b49d1890493cb07e4703815b230601b4700817902f627926abd3e9045d35160fc8e0702b606040c18dff224a)))) (q (q (ReplayFast.packedGroup 6 0x1cb4033400f82f2384c208800f1c3e023470d808f0122045c0d691130a6e489449f89351c29023e0078e1f0292381c0468e1b0042009c0478e032c42081c705408f835a003c70f85372226045c0478dff0122036c0af918c801f444c08b81791c26023c6ff8e17001e21ac701400f87f206b40468e1b00420a147058e17022e023c6ff81491c0e444c04881791c2618440078e0f004e4f341c38411090e57ec96082051c2a1f7c70288250492464433343f99c2e05e470981491c0e444c0488c1c850b05e4709814919d2381a0d6c1170292381c0bc8e13011e37fc0489113035a387c308800f1c1e0a047058de31c2d06b608b81491c0e023c6ff809101b60a3c1448e0f1c1205ac16d9234822f444c0bc8e13011e37fc2778e190292381c0468e1b01e6380406d81ad02be05ac0868e031c1e16cc37f81171c3e385430883a31c2e218c3ee90ef23ea38320d6c1491c0e05e470983f91c1e06b4140828f1c1633a470f41ad835a14dc1428e1e835b052470381ad07f2383c0bc8e13011a386c04887db0e8a46a43e184470dfe19ac70f444783d60fb403341ad811e37fc04880db03590fe60478dff0292381c04880db05b606b60d683f91c3e14dc38a43f9811e37fc04880db0e2a0a160bc8e1302920a1470341ad8292381c0bc8e13035a01bc70482891c3e0a1630888da835b023c24b8dfe8293023470d875d050a38241468e1f00de024413f8e0b0192023c6ff828b1c1e05ac3a287ef035a1fa43b180b902e60524701837502d61d042c941ad81e638040bc8e130a6215544418e1482931d741428e0900de024413f8e0b0192023c6ff828b1c1e05ac3a287ef051a387c05c808d1c3603cc70081791c2605242778e190b66045c86f8e150a62220a0a4c75d04fe382c064808f1bfe0a2c707816b050a3824037809101b600b40a44117890e59aa046c02d011a381c08b828b243a023470381170516023c6ff816d02f2384c27b80f31c0203dc07a809101b600b46739113234e01bc0388e091c2a0cbca3682010ca20be435841179c1e05e470980db011e37fc08b88df231e0234703816d22261dfa08bc08d1c0e0b4c01681fc811b0fe470581791c26193470f8611035a023c6ff816d09ee03cc700809102e6111c037808d022e382400782d31c1e38341c1832f06e106b60bc8e13011e37fc06d827d0502382470782db035a237a223d113088d19361fc8e0b011e37fc0b681791c2613dc04880db0506444c8c6853781e63804017802d00de01c470485371c290fe6064808f1bfe05b40bc8e1309ee03cc7008091005e00b410383f90c22387c223806f00e2382470a82890a6f1224327822f02a21162223c08f1bfe02440b681791c2613dc06d918c87f34c3c85683f881e714dc70f80f31c0e023c6ff816500da05e4709809101b6444c70b84732bd61c542238e1a8a6f444c0478dff01e6381c0bc8e1309020594048806d0e86209490a40f3805a03cc0648efb1c1503ce326802d01e614da326c17923ed157e67b82008a6f023c6ff806d02ca125e06d80910e29111e16d86ff1c1d05e6017817908010b56065849682f3023c6ff809101b611bc24584851c36385470b816d00e2032c8c68e170196023c6ff846f0916386c0b68091090a385403887e90e4600bc27683fd1c3210a40bc421ba50638720fbc063000a07ba0fac209116207d20d6c7751ff505268d380f385a607f2047c02f011e387c93480f3011e387c1418e0b051a381c103828f1c1e03240488e0d0eaa04a403387271c05023e0a480ef1c02023c03680911b46477c70680c71a8905260778e0101e606b470582811c1e09f4704831704fe381c0d4808f0172024406d802f23321d6c10d81490c7a18fc29884591c2906b60d68e071c1a00b417781fc835b081c6d180c9011e03bc700806d01221f6c07980b9005e1004709877d19c5023e07980b9014a03bc7008091005e0084013808f02d205740b38e1b1c06383c87192a30516387c7058e07040e1004709928908263492079c0f31c260b5496c40f3804e00840b982d5017602f40fb8e0f0ec2381c0778e0100da024406d802f01e6387c3088ce90902382c9518e031c2e0574706809d0e861c6495b9181104a385418981490a6219b431e845881e700bc07780f101e60b54013802102e602ec673925b017a07dc7078e0100da024437d86b10dfe386c0b487450fde585c70a864b03590b761768e0c85ab07dc70787611c0e03bc700806d01e20244053846f22260b5416e8e130a6e33a47058e0d256e0e0c87d82ae85bb0b743b08e0722260b5470481a903ee383c0778e010122036c2458485091a386c70a8e1f02d214e431f92470626081c70692b71c150b763b08e0722260b5470480ef1c0203cc2238e13091612142468e1b0abe385470f81690a7218fc16e8b12888f385c3b08e0722260b54704846f01de38040368091088e14de70f848f0912386c70a81690a721cf2223c1a908de03bc70080911d6618443bc8cf10fc205a44318e1b074611162438e1485ab07dc70782d51c1a0bb43a742d588de1d8470380ef1c0201b4048809d0e861d148c088250fde0b5470f8445090a121c7098611162e00b40c2822e888b03bc700806d012211bc3b08e07013a46043a287ef05aa387c3ed919701b600b470a82dd045e0c4c97b8e1b0916) (q (ReplayFast.packedGroup 6 0xf420d8d54835b111c70480771ab60234709805b013203cc703826b019205cc1d381ad0fb601c470a848501760a2470f808d1c2601c470a848501e6381c94188db0c1638720d6c1ad011a407a223ce171ab60234709809901e6381c1358207019201bc9f387db104a46a40d38e11074e06b487494691c2a4ea470f41ad813203cc703840302f1069e01e841b1a1d023670b83e9013203cc703826b040e03240b98ce1011a10442398e1f034e382403b82890176015c6ff81ad112247b20d6c16b088e383a0d3c0f31c0e02641038ce11c3e0fa404681a71c1e0a3c0d684471bfe4b1403a8e0102d236ba223c28f001e05cc673816502da380470d807501763a1c37b82f78a9605520d6c0f31c0e01bc2398411013209ac10380c923d9069e0798e07035201bc2398411013209ac10380c923da104404c80f31c0e09ac10380c91aa205ac32640f3813203cc14689f281e7385c2238e1301320a440b993e51c0a00ec105834d0e561e6469181fb092e513204cce0b0bd2385c70581a700b605cc237809908ee11c470f8e15050601e405d40999c16157c70e8d2f1c1603cc0d68e0904e2385c065809900de1f6c3b98ffb05a611bc0d3805b001e05cc3288e1500f202ec14082f71c1d194670580f3035a38241388e170196194404cc46f035a38240d48e0d1c16069c02d80f30abe38740b980991b1a0a041c180bb0cf60abc03c8e1f0462385431f878688df06b470482711c1a385c0658e0b034e03cc237848b090a123470d8e151c3e1944901816d1bfd194631f806f285d06b63288e0d040a381470b80cb1c16069c02d855f1c3a05cc91781ad1e82122c242848d071a0e0c7088e1b1c2a387c7018e0f083601c413c81611b49194670b80cb1c16069c02d80f302e63834333922f0ca211bc2458485091a381470d8e151c3e0694038946f04f2459433491628ccf383470b80cb1c16069c02d80f302e638240378271232a1dcc8b28667122a02ec237848b0e86386c334d20328c237fa333ce0900de032c14182811c3e383c6c68eae8ca3385c70581a700b6157c70e8173245e3d042428e111c2a111601e8314834f384c0798e170196104423981a7088a3852326c2d310e637fa17bc2db1a2d09ce13987731ff5069e0d3817300f2488c7038e130abe387433d8e1f1c2e09e432682051c0a339c17b86f704aa076c2fe846c85ef11cc06580f308b6403c70841ad84fa3eba0d3ce1301e6157c70e81a70dea06b433d8e1f1c2e0bdca0a8e06888b1f5c90542f7846211bc13c864d040a38141248e0905ee06a4222464d819630720d6c55f01e6387433d8e1f1c2e104406595fb08de193470393ef1c0a38341c683831c06383c0d68161216a3824a3c91a904e51936208846f04f238341c683831c06383c0b087191c2a121c70d888724221fe20d3ce1319ce069c32695fa834f08c42af80f308de3874673867b1c3e385c37b824b04aa382470281a705ee11163c38e1b0c7e1112326d2c31c190d362088d0e862b106c18a40f39c2e157c70e80f30cf6387c1fc8e070c22384c32690e91c2a11f4038805b04f205cc065834d04fa48bc157848b0492386c70282050076194470c918302c605b4701812b1bfd1946210859b28d50d36065855f1c3a19ec70f83f91c0e1844709864d21d23854704834d22ae38421a6c47d069919361fc8e070abe387433d8e1f04f210ac70b8e110c9a05cc02d922f1c1243c470b8477019638541a6c39d0c7e110c3f691a925e103ce1fc8e070abe38740b9867b054a0aa470f8e1704f21844709805b069a100c216842b1c32384401e864d245e02ec70480f300f2340c1c385a71c05193624584851c3638540388650869b032c0b98da306e61934874848b1c2a386c0388d191c1e05bc04e87450f7e1f0c1a686692d4e0c4c31e96051c1103ce2018e17019611dc6cf83f701e519462158e11085a38648e98d468c9b016c05d802b07f5157e2f4855f113e05cc305860d1c3e384c141925c8abf157c02c94831c0d157e44f800f02e6339c2af8209041a381c7028e0d244645640d782f108de0b9c8898d351c2219348078e128c9b1214233455f8abe17a61fc8e068bc3454c0fd455f8abe387c0b982790bd248bc7049113232a45f4391864d1c2612042f0464d9d52019a2f4c27908de444c2f08e130916121470b8e1b1c2a108c579920502d205bc0d48e011c1e382419793c3034a38122f0c4150e15157e44f81730506385c05d80cb084612342448e131c2a482c3f0872d0bc24be401d8e0527de157c70345e1841208347de8e068abf0824033453784de1f6a07bc47302be103427780f7001a5a9207bc40d01ed07de0a98e0081ef057c27781f8811b384c703826b019611bc007817319c2387c244848f1c2a386c03883a3082202343a187e90fb64594391919707e636ac16981f6811b058c0b68e031bfe03dc046893e892f0a4470f848f1c36032c23781af036e381470482690bd21c42223ccf303f50fe68418e17050b38340d6c2d305de0bac17882e71bfe42347074179840e03248d48066829317443014117874e178207bc4eb1a4903ce6888e02812309fc2af408f82c64f6a007cce7005e05e470980f31c0203d407b800f08de120423f84791c3e386c70a855508b2192c8c4400f9c2e023c88981791c261044007808d8fc2) (ReplayFast.packedGroup 6 0x4b9a3a8c0712831085e0d48751042d1d560ba81a1014a0dc23a7c09f01520682347c8650d1e17b23a2d4372cf255f23a1c64328260c623a0c3412c851cf6074817102a91c9e1d883fc8e33196422e8262888f073422382d08e231b1c31d470b88a64ad2336c66f08a64922335c513264d19a6334820b040a3d22334cf3d040e3cea333d5870bdd1946110833f04c519360e682b5234517a62b9927c8b07196ca07455f8abe0834a4685830b3e225a2c1c2091f1d157e2af8f451fa2167c7e6455f8abe08147ab859f2029157e10290108a6f0d5cabd44e38ce64a9224bc3e11d4d121634790c888df084c18c4447a86617c21fcc25f04ca1bd419f92d308d10c56236846905e30ea422c423380f2121c9e540918122398472082331cb90b9e19e839085bb1bd41c842d582fa55e214ec6a70d5e0c02142c2a9071d09ce19e8152846f5894b2b80ba843709043cb82ca83ef0f54a4241f587b6138c355936883e31d7c0a241ef83864d720d6c2210cb105ce01985d9044e114c32c416f8d5a1a9417f410f88ea05bc3f44099851e4f3a04bc0e902a9024e06685368123024480d82371f55024611d82351f39023606792c6801f013c72f400b818e279a004c00905a605cc0878e068013024c04680d902e6381c00480991bfe023404b8e0f001638244458e05035e0242005c0971c1e05cc703800b013237fc04680bd001e06dc9e98e0123d600d401d8e050492076204bc08d1c2e05cc703800b013237fc004809b012e02f47ca805f0e46434ca4d417986221b6409c41738126380c04680bd02e638148f9872d0ff6002413b8e0f04f2387c70b826b1c1619ec70e8423110e36ba0b9c00904d6382c1388e0904f2387c04680a5049206c4337822a801700240058e0704d609e410489e4801700240b98e0f04da002a049c08d01ae382c69380099ab600240498e0702e733dc087c08d014a07fa049c173011a02f40878e0b01260dcc6ee8173011a02f402f81ef000205e2049c10f1c1605cc00480991bfe0234049817902da057c70d8e03276207bc39687fb035a384c6708dac835b023404c8dff02be380c9d882d5011a02646ff815f1c064ec40b68e1b083610840d68e1083df023404c8dff02be380c9d8816d1c3602f497880671c2210442108e13035b490470c4179821e382c0b980991bfe023405e80a70fd21f6c8c1943f0e461dcc002806703e2100c1f683ff1c25024e04c8dff011a02f4037806d0126382470085830eed043e0b98009013237fc04680bd01ae380c0af87771c1a0b4c1c1810f00de01b4675410f813237fc04680d71c06057c70b80bd014e1fa48c18723007a019c93f810f1c2105ce00480991bfe023405e80a7040e08241028e0b1c3a381470680d70706385c701815f02e61fa43ed8723232e4bc40d68e11000e000c38a81eb10c605e20b9c0991bfe023406b8e0302be01bc0368ced02e506b604680bd014e4bc40308e110842043e2088e192606384a004c0991bfe023405e80a71c1e05ac0048e0b1c2e043c70382db224a08249658e1d035a3812087c00900170fe470540098012002c105820703ee38140d78e068017023405e80991bfe383c0b5800b224a381a005c009001600ec70281af011a0294100400b813237fc707816b011a02f48c180091c1e02646ff808d014a01bc000800b1c12043c70281b103ee07d4391917d03de479c70341ef85b607ba0fbc08d014a081c1008e0683eb023405e805e821f002404c8dff1c1e082c0878e0705b623ba087d2170013383c0fa8e0703ee086c7088e17001e01bc70481b700e2385404680a11312381400482d3013237fc0b580bd050a382c087916b1da5086e0fb800900020b4c04c8dff02d6023405e8e1708364fc403041f7813237fc0b5808d017a02943f487231c2e0a140fb8e0b1c22069c10588ec83ef02646ff816b011a02f43f48723014e028404f800f19ce0a1470580d91c1a0b9c17881f71c0a00ec1058d1b240e384c211821a83ef06bc69a41f585a602646ff8e0f02d6023405e80a7224a4b2c10482071c0a38747058e17035b05cc3f487150e46000c97880611c2210440bcd2831c2505ce0468e17013237fc05e806f001238240878f4121de384439492f08133003c0b981211a8606b470580991c26003c0b981211ab60b4c04680bd03ca081c13581f50c22387c70b80d9082204a403381790e4645f46ce81ef00161bfc36587db1c1e45d40b381f683eb06b4705826b040e02647098d5b011a02f43be870a835b003c0b98121035a0b7470741ad8132384c00781730242356c16981ad1c0e07d4308860d120907d604680bd04ee4b2c70280d71c06058470b8411201e07d47088e1d1e8209cc70441ad801e05cc68081208133359404c40f38a1a144c61a409981e6026470540f3801e05cc090808d014e339c06b813f05e60ba4ab94099811a0a446b380d8811b023470981ad0132122c8e98e1a81330234709809901e6381c10381ad062a37fc0b58e0f02e6016c9d38e0904d60324223872b0f320a7468282311c0a455420043159c2e0234709809901e6381c1358207001e05cc09082d3088e1c8c8be81ef000a43c49368e15062a3842223ce17011a384c04c80f31c0e081c06481a700ce38442019262835b385c6ad808d1c2602640798e0704d6081c06481ad1c22))) (q (ReplayFast.packedGroup 6 0x197466e43f9839a1b5c311951883172ab41fc8aa91522062c54284a1067e295415a86e70fce1efa1fcc34114ce284cb258a7703162a1419f8a5515221bd41fc8aa3155a18a42cc86c10dce0ad440c8a9b0a0e128490d857507da1a6c3fe87bb0cc233fc2bd45998b821724a708aae87f30d045338a9103162a14b258a770a0e128419f8a55056a1bd455686c11ebe0fe4148824b04b211b41dd85990b8217243008aaf0b4719ec30d45998dce1c5c45287c50aca168a1fccf5f1426592c53b8aad0c522a441f686c103162a14250833f14aa0ad437386810cc20fe43fe85c10b923b9455743f98d022a44360818b150a128419f8a55056a1b9c1a08a6721c20fe412f84530b32084c5578c1106313d7e37a86f32502095423685fd0d093d2612a86849c2f1bd429493609a0b070c8d845a395360ddc2ccc34714820d1436585870e09062e2cc8aa90316284c0e6833f14aa0ad42d18aaf27ee0cfc52a86d70f4620ec0e6825921b62ab41dd85c311d3188c2f845a38dea3694a45861d0776385c34245998dea1bcc1ef8599250211b22ccc3df11ca23a437a935d0d5616620f7d6490d564d720c5c18b2c96062c5568aa311ca23a419f8a55152229dc2d18a9b094e15dc0f7418b83160d04533833f14aa0ad45548a13039a1e841a28347148251943378aad155e188c6d2457b8aea15640a0857b031a0d149b98a409033142c253857724351f9e3d386d71425169616092388b470cfc37a8f488b33139430181051a09062e5568aa3067e295454885a523661e7440c818b1536129c2bb90b303de10f4a8a8a7683170cfc52a91b3056a1b9c47288e90dea33cc53b818b225e3e3c258833f0dea3d7c32d83bb0f0e2aba0c5caa30b32168c376879d10161e8c1a08a670316239c47288e915220cfc37a913f095212ac3f38f8f95523d261ef897123851f9e41d9575039a071c0e893a100bd1696551833f14aa2a4437a80fb1e9212c49b784e50a06148c1dd8a771f1e1bb42d283df1552170c31090ab0fce17b27c7c0fb26de148c53b86f5096213941dd8f5f07be2aa27afc8e511d218848768aaf08a64d4481b817d1d92094c04384e30cad3d265518a9b094e15dc0f78a771e83148c0fb41ef856a1b9c285921b227e17042e1880d15521e7c0f791b09e7719bc3804f29831a500cad943158dea0c52787c17d02ad3b96129825b0c06117432c4ed38d7e529a767c3f90d013b069f4825e9d5b1aec31386d09c6b2a540e68a088ecf29cc3138a0285e311b417884688af31724abe431b868e0ae485f94ad280221bc43c816301ba58d43d987cd231e42dc18d83770ece01bc1349275019a38d42bc818e9d5305d43ae4e619cc217fa753c1cd28513a1e017801f020d397e00b80211cbd39869a081d70c09397e083813a9c57424488e81529c3f0ad470ec1cd1b49386e52c856714bd21a67948f0f1e3e21a47674e198c3a529a70bc25908d9385613491849c271aa435186af1aad384607891fc9c1f040c08280329c1b553c88f4d4582ba35124afc15d12bd03de06780f69c17113c8f84e09867e58f2703c65d2c15381606494809b3b02d46ce4e03840e4f6242fc47910bd33b62b78cec9a2f1a7c68b4e0188e6462a6ffc5732b2d378e0648f5e9bbb02fc93d4daf8552493a6d6c0372c7536ae0358e2a9b4b196cac0423f8ace08fa44cc15f1131368e32e95829b43196cac24d9f8cbe48626cec35f2add2e0e2b68b829b1b0d04aa04d678ae21d2a6b2c65b284d356e19e953c9aab164498c4d518c56538a16ac55505a9351e02891369a8b03040c74d4382ca5082697c1930729349e15a905285ef05f407482f69a4b15548734d238512193c98e4d1b8d4e408268cd34f212a1074210907e9a2f1a94356872685170a2c0ff4d11867a58ba687c6c3286d341608193409a0718cca3f4d01855a18d43424cf78b1e4b3a679c523270133c621d926d087133b628e84e099d71b2c66f82bd06ce52d2674c43d08c5339eb18819503364cec38087070d021a74365828106e258c42b8933f030a4b542348ce3809e517a670c56f2a1930762e186210c252d5604392fc962f18a40f59006850b0d041424af3a74a42d41994ad587ce013c87049919d820eeca89886f132221b255bc06b017e3ab24f3c5912491279605d858f0cf2492249ac26504be0cfcae1492987ae4da248ad65b0d0924162b984de91db014cb3b48b1a6123f1a38dcab70e362ca415988b10f461e7442387a911da18743198b5716b2170c0f586c32afa448416f48ed91621e9440380fb25f62d44295852516aa44545a748df844e0702458c71b109e2ca238dc0fb061a58dc86b8b5516a214945a7911510121e9c9c38ab70e362d5a1c7c38f0e09225e35f91ba91230d5c1c7951691170734431446f868a11ba441c6e705722182439c5e510c1218e43386ef10761e9c431486b8cbe073c41b879f10c759ec2f748258ace543a3f7c50d218d1f866a58ad48fbf143475c47dda13619623ebcf871f5a0b6c77247c389421af449447bf8b861b0434d47878962114c79784e48f07196cad5477f87ae18123bec61f0d76468a1c7c391071e588438142f1890e0bc23bcc28b25591dde0168031269a0f9a3bac04f25411dce236856d08b2119a3b1c5ff00aa47823b0c66f21411d7e31a93288ebb497c382475b8416) (q (ReplayFast.packedGroup 6 0x8341ed863503b218121bfc389041a1adc24980a1004a008c04085230c6a0e1427f85db26420dfc37b4385814202cc0578057070913fe05080810612148c35b805b0042008ca1882c70d62135c219438582724dbc1c289848713083435b80a100b207643d0420d892602bc02c87e5041a0e24107820909fe40ac09a8fde89ff0164adc8d8911650e2610680a109fe0e14184838889ff076410680a100b2015c8b5838705fa0e2624987e50ef6100c04087050aea13fa181c0a1070e19ec1c5869d0e05083624987e50ef6100c050805910560c0c0998309010207642d6820d07123e1427f420d83b2016445e8209041a35a437b48bd89261dec41583030266028404081d90b5a0c243f2840309ff02841b988e5117a230c35e86d5094227ac437886d1002202c88a84ff00724f7a2d6c0a108060dcc02c85750e0a0e0c2d686690072058c8d548d39e7e3edc2cf8fb29057015c0108017105522ce1c580a08fcb5664b2f47a1a5863f82181c0570042005c18141d9802e008c3d081d88b5b01642d6820504163a523d0c0a10682005c01192f50ded16b602c8e89040e3a2a2d4c52b0142015c0ce813c89270284237c19d1acd0df62b5936a85cb08147754101a2fa1c8c2d640a186fa16a417280a102020c3429189810fca11bc4f889f90f422732237c0a102020c342d482e50a4626043f2846f13ee273c4df89790b86128436086e70dae0ad4930446f8142040418685a905ca148c29489810fca02043138ead0d7621bc43687b3092627244d9896909421b9c15a8717298e17044fa888f08de4c82249c6bb0142040418685a905ca148c459852913021f9431380811a960734326865b0efa25cc249866f13e51f9648d890d122623f448088f12a261aec2e184a10dce349a1bec5a90142040418680570fca246c48689132a2621bc3cf837d130223c48d980fb21b204e21bec7e501420404186891b122616a4486861f1166544c43c87cd0d760b9402d8d67030e10cc1be83bb05223304340866f122d1f963f285a91392234c3f289cc8f4318b43d048d382020b940508981061a016c4698f4f11d1234e41f883b0f4e21d436b8ead12f11f962d482e501420404186805b087210cc30e83bb0f421f944fb88e9130220fc4bc87a70dad1f96172805b08660eec2d48ead10de20dc47488d28f4316a40508101061a27c44fc86bd0da226044378ea712dd16be37190ce8b5356a4172c0a100ba04043d082e50d520c344d088f913323ab443a88470d7616a42d7861d28ca4c84330899d0b92081430a47a18202016402b87a1068a1b2c18347a18142040418689a100ba23e445989990d7616a42d7861d04161c722d7c05d039a26540e188b300b2015c10586010d5a1a944cc83070c4e1aeca7545a981420404186805d11f226844cc8ead10de1e7c8d889811299124e02c805705621a34a434101820252221bcc2b31da50c162e184468607041c09c41018142016c188852d1f11028618288b306f20404050877b134a1f7c437879f0d7a3afc02b8303026e03ec3f28ee112a6260449d4303830e1dec4d287df10f21f3475f805906fa0204148830312761f2c0e185a88143522405780a100ae148c0d0813c8203015ca4485291cbe522402d810086f3124c472430380b2015c17e8303068a0ac41bc87a128ae1f240e196a110e23ae44804305a91216bc4a5805701f60c124f5cc8113d5252e07d852903cd16be24994890b5e12f402b8e5e8b5f140c2d790570ace14a43bd45af939e14a43bd91150b5e20244bc87a713023b844a55163a2c63ec2249d0d7015e028402b85250a56124c8c1c1a1026d45ae02c95c4a2cb3ec47c391638c223eea8acc1411e6544fe07d84e6a26f15bcb494cdb8d620cc49fd4891867a0d5caa7889099031af435f893c98fb587c1c74b21964231f466d862f190131f6314862318f92c8657a8b1f0c422c82746ce8d25b6424a709c2871c2544be7cf86d91f513a0e1ef85731d054496319852526f507d629181f4a1a7464c17141af8baa06bc3005069868e50dc9fe8eaca0bf0ad43cf91b110c2070c2e08600801741c482f847f00153da677e8f01a6fa562a005d05f1ed241a40058f008c7f18fc81650a780ea524a7c0cf810b4e429a0fcd0d309310036b52800d03f105668468158811f167c047481581ba205288fc33f0665444e31a81dea1a7471403e50cba17a13923f7c6bd0fdd431e3588efb897212dc01946839df6572434150ad8a12144c58350a588ee126a40ac16b102942562df81770b6d41367e38afd0c0508660d482710431398649b904d1cc1424619f822104c142360aa833aa0ff01dc926507380da47e2829c03b040a4d1a810c4ed1a85023e23880cf011e48c280fc0bf2511406e5dc8be307da2f421cbc6f5248a0e5c0cc809891d3170c0e688e89ff7175c2ec8e0e9fa318e4b284fbda8561b3a7d7c6b724cd3e761ab8f95867a0cca7c7cf8f1426187c5074f8f8c4618b45564edd82c605b476e459d8b3a3df42cd8c848b3b16746424983a0e6260c7f84ee58e06588438243c987922e0a730c039018e017a729c06f04d21f6a67fcacd15a6144c563485f80de01ac72947d990be1f6449f4c118ae21a1423480d50b310f3631a8e612c260f323fec2210c351f9e32f82970396199a2ccc4691d8e118a2bdd5931712) (ReplayFast.packedGroup 6 0x258c50146eb937e1bac45b808110ca20e450181cd14e6188c9c849bf8d8e19bca02877b2642546c1b58593014e57ec2c24017802e432a4dcc01720fd26ce00b90a6935f005c63e49ab802e431a4d2c0171df5224600b8890872f005c1cb49a1802e351a4cec0171dc9266600b8e0e879b005c1e64995802e385a4c4c0172a910e3e00b838e930b005c6734915802e2452119c01704651dde00b8776846f005c11b44e3802e138a007c017001d260600b8d3492f3005c4c44099802e02622c2c0170b0925ce00b8c8a92df005c6254969802e4d024b3c0171371254e00b9560929b005c634494b802e58ca49ec0172c3d24ee00b933a9257005cb1043b9802e0ee21a9c01706a5246e00b95ca922f005cace4913802e552a486c0172aa1240600b934c91fb005c9e648f9802e4e9a478c0172769239600b92a2918f005c91648c3802e4c2a456c01721c521fe00b91189057005c87240bb802e02ea019c01700651f7600b90bc8b57093c0a98a710b56159c4568c788b5729ac62e8a770d7a16ac32f865b14ea286c3bdc66f2656088435686a5256a43ec16a87008b57020498b4303aaba1c0a127c01702a6093c36395a30a5615c44559095046d093e53b80171156093c41585aa849f054c53885710102093c34e86cb267e28c49998a1a849f005c4559625049e58c4380933d0e09093e04085870e8e29ac50d865f2661054e3bd856d049e054c1818c61148a1f7432f94db169d1f7657683f918c511962e181cd0bde26ac41f43038ef615b4538824f02a629143bd887f29b616b42328303176a31bc5778c6d0c46540a181c30314e5119600b947f061644e485084650fb90c0e36085c3094202045018623056a07348ce415394d21dec2b68a71148a1dec127887f02a622dc18148bd839a53ca181c3030dd7196c53a43038102219488d86d71405054e00b86c719ee1acc2c3942506061c14b1681531e6612dcb1886eb02564a8c0ba868526161b642368d1b22c20f9a0a9c17b02a612e4715487f83b21dea127ca690ef607644618a4514e229dc45b808114ea171432d887f117a29aa0ecc0170cde501422981d9050e279c12748c3802e161ca1296310336065499d81f2917b020425086bd135d0a1e33784530e164f7411686a5050e4c82336c0170b0e509433641d9802e02e405380b703b1134e32f808110ca4fe42698839039e259a45bc56714dd1d0e10a874291674b742ad48ad9a9e2bc2345d3f90d164c5a453c30f250d226e2c394a09057161c336c66d19cd1f96363914c8fbb19ec4dc47a1839a170c159953322611dee5348a4514da29c4251808114060ad436b8a730f4e1efc5354747802e22ac2c6922d0d0219bc5aa933a8dd71b1ca318ea92c611b7e36b87a70f7d1a3e36b864ba866423a30cc2a927ed178e32d85a914e9177e11795c3050e1c0a2dcc5710f1216fc97e80d328be166400f90e68b5b197c32d8b5a8b57159453645a98cde07ca27fc8830bc63a92249c0172c4a093a22bc5132371115600b903702a24d44229832f0fba195c87180851d9108361108f7b03590206371808114e902ce2b6933e8103020410686c70d6602cc0f3c66f03cd0836371820d14e90c6633793dc841b083418c8c5d041a0c6429780810cde339405984550d4a079e0f3932088ab19bc9ee80b2841b02cc22a85690b0e1aac35285570c96083222ac0b3010215a42c3866f0e0e223c106832124ad10de2fb86b0865b073c5384319816612c4a0f8081065a10dc18c8173802e40dc0a88172863302cc258856b0632565a21bc0b3063212c42b583e109c90e262b59366870b1744447432d8dc629d218cc0b30ad612c404080fb06321b1c29286db09be0eec196861d0dd61b8c34986e9059a1e8c88d883b0d1e18cc63d432d802e1b1c2b584b1283e1adc7fd84530d620cb42ae437f802e426a18cc0b3063215ac2c3933686330e1400b80b3283e03ec18c8ffb0ad612c4040837f0aba0ca432c437f802e0204059941f01f60c647fd837e865b0cb49904385ac8602ca1bfc4571c1e089c44743198dd61b8c3748c8318ee31bc286892a8607161c2db420d8b0e1c020f3c56d08a6195c19086f683bf06843db41d988aa2792059c6e514d902be16a865281430ab434040818dce291202ec5871e6616e42ef405b802e01cc8ea8033217a01661e78904802f028400b830f002e16a4040805d0dbe14b445b405784f2407a012c39b0785005e00b889a8047416c7f680218c2241ba00bd48903b215b4249801701020764010805b0a460e1426e84328043239400b80a10612124c3bd88a700460084463402380b61afc85f86d10a2618b4a2389b28043124c0ec86f1002e028418480810dea008c4568c810041008e05080b3015e164ca8b402190de1e7c0508309010200840118313056a576c8d882c7038621bc3d9886d0dca028405980af004a00842c984bb0e0a1ac41a283830b820c6438b821304ba1d1a00bc1d9092623940509475010215843bd80591902077c3698877105e015c291882b030e005c2d590310aea0e1c38240178142158400b8023030e16ac2ba8705070e444c8b540578142016402b813d0c3257ca0efc0a128ea32043bd805b0a063afc28681e709ba24f407d8437056638620ecc05900ae005c011820d06fe07640ef916b1f72148c181813c83b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x267c1ae889f0c3a349c02a83d112360c2417f4d278c3a17fc2e98e94823731cc30e877f113e18747418c810d96046c4e7962501761a1406b80d52c36514208dcc730c3a18148ab86011a4e046c366852f113e31cc538955b0c3a175434186ad0d960c1c1b786850cfa24ec06b81390e7203ec42d905697f71b9c3718bfa9d2b1874342919b0ee53a0e1b6867728c9397e1ef85fe9c3343f42184e1783f609fc12e4bb7a15a2eda707c5d1125134c61c585ba8b1316242dd4a71aab634c453885092b5934c631886250a1e2c2261bc22b04fa51ea17fcd31035e0bfa21dc13308750d6e184835b023b047417e40f381e6310c2848c369bcb53ec53e4d67ad6219f26a3d447009a43c42334ae1ac122b8268dc6ad1a3534c617f8d3103f534d61ef93832c9134c6ae482a50cfd233646684669a4f227c30e89018c0a0f444804d1baae21802673c89f0c3a3396b0a83df1d0617fc670c5d51331322e13f94409913029c05b81a0939f1b2c1b789ce8c5718aca484c818c3a594263ec513191131ee62a850d188d31ce6398a0d0c4e2a9263cd3f527ca0972639c6cd1f1d31ae0ce874a91f71b9c47d429d853a1782634cd51239d08b6116865698c721fc3424c61a94a31da611c4b10ad63cba600c13905da04fa5ffc89f0c3a2eee4638684976f2bdc2868afa976b0db405d4b5386c60d9405d4b518ae62cec27084df079e266259dc57309661f744cc83e109cd2bbe2b68ec90aae02144d24a758de2118a3bac4630eea11a2538caef0a122bb250dc0e522dd27e634280d525f927deb1f84e0937f449c2df49b1830602ea4cfc977091e428204cc19b0131265e294909513ed0b9e1a882e6931f159454a498d86ba27e249cd3bb06ed23ee3718c22916f0d6c05d48a19a622a7242dc8b714d11f860e192e886a70d4c4a647bd8aca128cac891b289ff128c27f45a998d631820a9c65b131901760a9805d22a216a23bbd32106c219bc35b857301424dc42c245a980ba054c9ab85a88e870af40c0817d012a0c1a2fad4b3060d16a602e81530e861adc2d4856b267e12c429292fb0c3a17d4538474380ba054c29292fb0c3a16a43bb89bf0e8629c23bbc05d02a6149497d861d0b521b1c2b785ad280a265c49c899f2a0623ea3a1ca031462540c53a45a98b52054c02e83430bd11d061a387428b53054c02e8a710b52507c3638cf70dbe231c2b584b10d6e07647058e2b0aba14949bf936f08ba040c4cc89a11d811b7e2c8946302f61ef230fc5930eb9178e33787472a3516a60408a4514e629ac5368a03056a129c36f432d8cde4c848e386a90d4a02bc19a405d94ee16a402e833d18f1017653885e30b5201745388153065a286c6f29672865b1d04536405d80ba29c4196861f0b521ddc85086610ec2020450d8a6f14ea158cb46477786ba25dc8eb898b0c76245230fcc6300ba29c40408a31143629bc2b19332865b1f84538405d94e216a459d832d00ba25dc4c78c7c80bb054c3bb805d0c3e0ae40e782cb0efa1e743d88c7f18e6594c25891588c3f0ae40e7877d18e612c42c38f33238e05041a2885a80bb483c5db81cf00ba140c5dd861f1f791dde35b856f21ea2d4c2c38ce0865b16a419688ab18f90cb65388b3b02a61adc2d4856f21ea1ddc5a888a1010229ac1968a75094e26c2450c5a91246054c2b785a919c2147c84a858b0c7621fc4504b51a41e02045da82b5039e129c5dd85c329b11dde907808116a22ca42538b590b86187c3bb95330a0621b43674647842a191a59dc1530d6e16a42b790f514e22cec0e78bff1802161c4bb8c6897ff054c4a886b70b5215bc87a8a710a6231ec5ff8c7d8d9625dcb12858d10fe535a63dcb3b039e1d84634cb9105661df46014bff81022ffc59d8c01180a2e4425381cf1361318e0a988730b512d5e3658977061233dc2c8887f12cd21ce1a08fae8b5316a453b45ada12a31a22d4c87318c631e419f85ad10e6318c63c833f16ae19742d48c7a98f33ebc0a94c69ab4608da3bbc6bd056a170c30f877690e729c46318c69148a0ad432d808114ea29bc0ec8de514da29ac28686bd0fbe129c7de887310dd31a65388c6302a616b428f805d115631a2636c3430ded26462e186bb1321318e6318a7098d316a44c287478b161d1a631cd4b1405312e1a18fae96ab0854a9f45ad8b5216b24c7c587131d27e63658309071d212e461825e906b20d4425953e93ef595c05d405d8ade12c402e49f581f2125c01949f1aa620dc24f5c0a521a9279e15a8da293cb0d74b44893c939f163438249cd8e0a553438147bf87761c6e9aa93428beb138426f80fb0e360eec2fa47778f7e459c3d383bb227e46ca0f3cc750a1a31b20a9c1e702a60d5cb31877713930c3c4c4496380aa1dca474c58d0b56587449d477782a6079c1ab833d0c7623a40c9898b03b61ddc72c817d0d524c846ad4777814602d41ab9663067a471c91f8185045600743bb808b08cd23a619e83572cc623a415682a910fe24ec38187070d521a942c784871f2a43fc0aa802d278923a61c981990dd724ec33f45ab855a21fc49d959e86070d5c181951689a727a40aa82c52a55079e0f38a68849f50cc47441e794ae093c0f38a6f0a0a29aa0f3c5ab0d66054c12786c714e21bac2b6933f09a6079c2d644d38ada22dc04086ef0f22286c26983bb08da) (ReplayFast.packedGroup 6 0x11cb2e94ed0d7e1b4443c87cd0ae226dc2df9095030e0d2e0cd893b29950b6674a85a881fb179c07980fd05b22d9c170c8ab11750b6631282e10d7e1b8c98b88c114fe263c2c3898481fb179c35f80f30c4a1b44436880b10ea211c37182e1114229fc54580fd05b22a92170c6bf2b2a26ec02486d110de21349b685c50cb61ecc3cf86e31dc2071c98b93430a6612bc25484ab24e104361a5810d05c1179e2f386250f7f3c0cb4045e78d9a0c4435f86250da221bc3cf85e7109e1efa2f3c6250bce140c1ee8ae28bcf03cc2f386b70c4a15cc35f86d110da1ea4437879f141a1c7499f8347149d179e31286bf0da221bc3cf86e30cb6179c4dd4ae3808e295e52b8f83195d295e287805c91ef159452e44e7ad2225c459d96488877211c30b43dba2de449c3db40f38c4a03cc27386cd0622296c35f86d111ee0f6c284843b0a5218d483643db90ea211c437879f0d7e30d4a8481c321360f6a47bc6bf0da221bc28f879f21aa5422389d0f10865139e27386250e2522ee3a389848e27298445d8c2d0e2522ee20186bf0da221bca3386bf19821b4443788371cda0124426936d0b8a196c43686e30566071c44b886114b6130407084a922191efe28f8f6b027e04ec25a819502411dfe19f90e289cf03cc31286bf0ade147c1bc80fb09ce0eec6608a6087b730ac61d90a715c503ce079862521620f6c21dc6bf0d9e21b44058875108e295c52d8a5905b2298a1edc3db0c4a1afc85886cf214a21ba1edc6250d7e42c4367886f222a189485885730f7e29820fad15b235a1eda079c6bf0c4a43ac31a81f501e61b3c437877f038622ea0fac6350a460f6c0fa8e131872041421d8103204641b44b48ff118f607ac47b50eb8d7e189487580f30d9e21bc88ace1b14c2444e37194fea1d7148c1eeccf30f5e545435384b321ce0f72872c65b2375438e161821f067213e404b49f993f220aa86cc01b024131a61ea8c691f5d2b1e6a78ac6a1ab070c0f740478d7e1b44437879f1dc25a0415980450da221bc42686e30b8a4db466081c710c203841cf926f008d07560ea860297070f445c150cb839a5422863cacf2ce62ac285fca3b13fa171432d81cd104d1c7635f95090e3a080caaa50bda1ce0612853c5c9214d42b60e19588a14f07ac1f68616a14b1e7ca84871b1dc1426e31a877e9d87081c76147138d7e1b3c43788371cda196c43686e3056607349d984c115c514d693a82e08a67196c85f886d0dc61afc15984c1262d12bea85804926da17143718ee1038e4d0c1cf80e1002a1c4c3c284af0a6614d4ac59313031a09d48e642d989421afc2e494c707da185c16c8f72a0ff1284a634c69a51e4c1c67c8c088bcf225c2b085e692cf172433183f10c251d0e5e9967316591c6e0e180fb2b11179e3e583bb0bce1c6a2c4c30912cd15a62b4858886cb0d943a149e586ae27923a3c5870e8d2c866348b20a0d303448524f858d7641a2242c68709090ed624383b49c2718d47c2420d867e0832705c56d1c1529c62e98a709c230cac70942f585ea38426ffc4b31bfd415e19796228e8b1b8c99746678d861d12326c65f0ccd18b6316864c8cd7159c335414382ce050a3adc03b0eb5160e3718582890b1ba424247878ada1e1a6c2c0cd1b0902360b1808c92df5a544b749738dce43aa11fc65b047d2536a738daa8bdb59b44b945c7aa9e25321dec3bd0b8e17b23dfc6d510de1e7c41b86e30b8a1efc77e4de59bca144ca8044c18b8a330426087169f2b158c54a4f339466159451b48f1978e159c5f0436986d60da4478483990ca46ec41c86890d7a1afc2f68bd28b9f1b9c3718b9e8b9b04f47c491fc81ff066409b40fd8d7e1b4c437880111aa29fc5458f950942441407f80fd2686173c2e69562978b415c7998bc4a0af144c2868bc0a05703ec1be501f8dca1b8c54c4ffb9466142451a4fb79502159c54f4f9594fe5a5c5454f89827e039c09e4e198a4638627c2c3db0c093b0e1358ec29ef7064c4c54f4f830205fc3824efb858a3bea5f4c6bf0d762fa22a7c5130a9d3cce2848bd08c4b189430e956698e7053c639855b0d5e3962639c14f0ab91896312861d1da631ca77dc8c7049213e2775c1850ab51bae44f861d118e1baa772d5671da71dfc1eb89290d0a466c2e987729aab15b46aa48e98dfe23a2760cb67262d1d9e35d87669d530f54a8a90f1086932765f1851317912faea6f8a328b13065c2c44b3397d62ccc32d8b3697d7197432f8bea96cf32849df4353867a0d4a5b1cb6716c6197464e4afb9d5247fc57d4e1987aa54549c08e188c8f0ae43234bd58dce1b8c61247678d7a1afc5ea46258ece18943188a0e9d7f4ffcaaa44d382fa134a75cc6b521851a2e345869109993aa62b38a0a9d4f048409b4e958a1e145464349178332245a70bc13102660e42693c0b52a61339e74186cb0ade273c28f8236823731cc673811a95c35ac494f870094e30f442ff4939a7ea385a17fc6cb2981046e6398a7107ae046c63982ff127129c66398d27023524e644f8c7314e2070c36586b50d9a187469385fb00aa455c1e8891b0d623a541a2836f0d0a19f4148893b0dfe035cb18852f0e7224e45704e9599021b2c30e94650e0a33e474a84bb005a1a0cadd4e95913e18742c8893b0d0a03547644d27990218742ff85d32ace3a5217fcc810d96)) (q (ReplayFast.packedGroup 6 0x5ec0be87049cef4ab4380434d80760d32213c3ab084d39c603c809f0b3132de35e86bb196d1a2634494ee9cd7170c30a4e158e26118a709c53d27c2128c6434c9d8d761afc64e4e11943a159451049db87aa276a69ac0b5045633fe199817b067131ee9e3867c93df43a463d803113dd33a62b28a868f6f57443db45ef8b86184c9c685ee8b53225c2d449ef8bae27ba4cdc423133532ce83e841120f11f463e88a8498f70feca3490e9017208b24f7d5d50ca5270637286e7183d26a64d489c113de14144e84c6f88a2196261ec87b1ced30d693287388c7f18fc4ab4c2d8bfa18ea56bc40b1f85263e56b898e96772cec73844259efa10447ba441f985a109420f4c2d883e10742109086978b00bc1f34aa1a086104481e441f9542106c20f90a2972f17543014b3b884210447354af3920a5a443ee4ae38ade43d2305cae30c1618348304ae39fce18247f94ad7884210747fe4ac79fce10447f54aa1a112108c8424a81950208141038fa895033f7c1058f8c93c33f2c2088fc4938f014c1f349bb833e24ea14fc26b053d26de7d884111f65263e7ff841b201925c62fe89c68c7f081c80b863f2065251e209925491e3400c208900c853f0324103805f853e47bc02f48bba97a32fc6528507190521663b393268b9b0e1c2e6484f9e0239b20c8c0c703211d263a48e8c9073140c20e84132072082c7df4825a53a4f1ca8d47d18aca2a6a3c7c78f18de31942828c768f1f1e3ca58850719651e3ea3e8c968e131eac68745e7a65a1b42299c5332b1114d63a385ba8a675a441ef85732bee11b4026801712e2022c0538459221d08de2b889cf0d9622ac7418236898328242b28a04895f20dc4268efd2ada562a170c98f14fd04ee15e8e0b123503ce35d86bd188d012635e878e808f011c51f813b0092011c079866d1e6503ce31280470dc60124257865d142a0b8409d40498d9a04ec28f80f30092011c51d4275ace62852024c0470c4a0124299886f106e14d47364049808e1c242f38275008e189411885c50ac21bb437186d119824324437886d077601243cf884d158e132c1df84c123660adc67481f48bcf011c2f387098d7a28d22f3c6250276147c66083bb27124dfc259878921ce4b522d0c28d0e0509d6312804704ea1b8c38484af9ff646e213ac0470c4a04ec28f86e304ea196c5998047128e22ea13ad35f01f6179ca42413b8276011c257827517d512be257813b008e2fac312804707be1d0c0e18a390ac628dc81585a08e875a44ac4935d020604144b4471ba3622e5a257c13b0dda011c31286cd217e09d44788d4b19fd09d651c85170ac628dc6798a30827712bc38d80470dc618945e291b904ea04ec51c42758cba011c50a413b946a2f1436a886d101621bc40d88010d9a1af45198ad7094203ec1888a3d0b92531c4e182b1145a09d42978a3107da04ec0848f7284eb0cfc88283bb213609d451b871d8ada50b238dc4af008e1b8c31286cd0e3616a432d888b19fd12be023871d095e140c85786351a6912be31280470dc61c748dc865d142a1894b4883df0ae625c425780fb020604144b489e126b912be25788588e3b011c37186250e361c745f0865b2a6e46ea38ec50d0a2e1c7432d8bd28e3b1b8c02e8f4101f64d7a38dc0470dc618948dc87098cb628ea345ccf329ad179e1dd88388b5330f45e345358ede431a299c6d10d7a1d0a1a5ca830ace2a82023c04706961afc31286d110de1e7c5148b01142113feb398a288957200427f434b8462011c31285a90bba1ad4384834b0ae212ac99f8a5289571afc36888790f9a21b43d4886f0f661e7cb4082b3294e01141a390b706ee1c7470a434b8d7e011c31287090da221b43d4886f10021eccb4081c3056616a42f38a831542159c289853314a61b9c1a3818d069612ac29a4533808e16a42f38a831542144c2b386250d7e1b4443788012d02070c34586e90a651a2e19f80470b52179c5418aa10a26159c35f86250da221bc400968103861b34412868b0776180c35685d515562bcc1888a1103d6362a384c04714c9179e15986bf0c4a139c28194a70e361f2a2d4c0470c4a1afc368886f0f3e2a9c8658a108a670d2c54744d18d2a13421a5c4a106964412262d58907be25c4257c1d7002d12ae28984a326920d2e9a183bb0b82180a13ad3152166050421e90fb04a2119a0fad36d2b164c4c13a956481fb1aa4ae18e110e0503ce2b884e707be0c440fa9484808f03f402386bf01e6189436888790f9a12ac28183ad1156061c0ca834a89575a040e1850303de1b3484d8c5c878f145c2878cb081fb011c07e82e11156189435f86d110de1e7c77080fb05661b3475c8985068616342c385b925fa16cc93c8109272e0484a00802d00360b141a2808b0676029477941ab8196018207ec0fd008e03cc31286e30d7e1b44437879f0d9a5a0477081c3008a426c297831103560eec8ab905b09560f1c42d8fb707da07ac8ff8a8889571afc75f8fed068a420c0ff89eb1ecd0f1e35f86d110de20041e39105151a07ac50343c794f22a041f68a6883573b8435a85dd0c0612ac82a86ab0b821a949a1897f01c20e7c7f683c703561f4445f87088957180c82a85c1098a4d0a0fac1f508d912a6253953281fb189402386bf0da221bc3cf8ee101f642b4b40404781e618942f380fd0a06) (q (ReplayFast.packedGroup 6 0xc498f41f189c6131a00ac0150c3a09d40e3d651008d06360e790ea821b197c0e790c481c30cfc11086510112021c2eb80731226171c67f836909c6113432b401584ea011c1d99405002a0cfc1108e09256a0dac2268fc2802b09d402381d9076608c431e84850ece144c368886f0f3e14ec25582b31dc25a040e881c70da221b43d4886f0f6613fc08685632376179443080e1094e12b452488c5002a42dc4b28785043104365258a87216e06344b2810d0432037c0f844ab84ea011c0ec87670da221b45168a35146e28f425384aa8a7709d43b386d110de1e7c51790cb1401144e3b386d110da144c27f8a93153e4354544451397322f8c5ed84ab8b86270a242c5350e8e471c9de93f688ab1944731808912250ece242967308aa0ecc368445584ea011c0ec8a210dca21bc40d886d04ea011c0ec84ab144228545138eb9143e170ca99853b26290766a02866f03b24f7435586a508aa4c82242c275008e19bc34094050bba129429495fb0ae21212252c66f08fa19f2242c3ad137e2394352870288fb1b3431d427584ea115e640862484eb09d435b857321ea09d461f886a877f0eec6b243b38d7a1afc1d98b2c84eb121422b89e704ea0efc2e2865b0dc628cc35f923d15f6225a1dfc2310626171432d86e30a261afc15986d12192330443781d1038e0efc426886126da128c252870f03ea1e043f68441013611f48e686428a27171432d8a390a2619ac413421d9b5e08746c6427593ce09d424249e788ae23a619e83572a9e430c34e951711d21c0a265c661095d115e24284572a06132c502445793ce121432d86e317d628e422b8a3293cf2afc43544cb8d7e196c37188972532132c660466b839a27f213ac65b0dc609d435f82b31b46288c3358a1c90d7121443582b32a06368c4fd486b942a279c5164485890a18644358a3e957f15c4a0b853513764c8a435d10d2d011dde237805c8ad3353c26044ff8dca40e2242c48509fe59cc59b8abf2d0113fe36685dd0eee19bc35394d103e512ae5c08b3116da43545ba43b3839e197c1d9419f867a15c437b869d0d460d5c87f8f9d2a76545c38192ef0c9e067c87084631db20e4a242c4850956415427f44ab8ad228fc51486bf0ae221ac43784aa8ad322ac0cb44ab8d9e140c8df4485890a17742558b672c9e28a2255c27503b252fc35f96730da22cfc50b8a1d1442288c43784ab112d065e2b493f7032e0e1c2d54569ac6215c433793f72c56162c05082a50175121611c8569090a197c50a9681039a27ea242cc6f0bba3c0c24245698ad226ecb0d415386820aa40a9510d839a28422b4c569115615c405086810b32112c43f420d88a606b410686ab08a93aee75d8a0aa1d728842b18a2291bf00bc0aa42c38586237a871c2bd1cc52ed64e786cb09c61c04a32858b1769124e36589cf0cde50142494e63a64a54bc731508586ce421286ac5c30951431e9af86870d26529a637d6731c21237e2ec88de8a6b15c429a4af387be2bca07ec1bd01f9259e3608966823f0b0408f43b58d560ed22ebc5d718dd0166259805893eb37fc4fa49859156261282bc32920ad2bbe04f8aee80b7012c02d48198dca20623f7c65b0fdd42fe067923a9df7009c77d42ff86ba0bfa3bbd4050eed16762ba859ca16306641ca45a98b5246e2704c2211c1248fa10ec357043a262ca7488c3215b19d49914ac385660ad45614dbb9b76082c6be4ae386120d441424153a64619840a942e786120b9a344c6b715c5121624286892375429ead0945ca14b01d403c855a9fff43e44dc4ceb86a63ffc6754ce18d6a1ac467084e098c3535463050a393320df284ac4a11385422625389c2a10f3ffc18350858cde519283cd39324024fd483c507dab7e413283cd4b305f90e3e1ae86cb071d41b621785be9f1310bc09f8f8915f9415619e83570659414e2e49260a0873ed4105902e9377065c4dd503d8d0216fc84a819f09c540e63738a4a83f303140fc4719867e088438c473783a61cdc42e50338dea0992815c1950336138a80bc1c92d0126feb0189bea01b10bc29745f588f2414a1a9c5f528e1088e11183529fff4fd4ab54ffd8c3a4ca431245a3ac02168a7fdc2091fbd047e365811e9f971d2421a805c92fb01cc540897c997b32f4224409180ee02424bece3f12f9024644f807301213f0e46393f6993b19ec64e45838cc2160a048c0911fc225f27cac257010e1612389c713260d3e0e87c87009efb0dbc5da411f86de047c1834f73a1d251a432b4cbda9e63daa64ec0d9127520d641a8e6c981f13e40aa431d9842303c2828c1685730ae418e4215842a4faca2187448957144c25549af935e46e25f8d3e90bbd26be64e91ba89d326bc53c84a714f50b8e27482e28893112464f49af894612845434917922e2f643608bf0922f1b0c3628cbc8a670e3c1b08cf7122e26ba1c4c3890a65325ea5d8c969ed732fc66c850519493d9e2828bcc837707f485a81bb111d3c065db8b1b161a141458146478cba191a58bc3ed162d3b9631a8ee4967f1b943738b3e9de72a8c542850515213afe3ee96289d73288c50f90b31441328e7ca8a9c991b16440a695ae8bdf0fb42f74c67991a328c1f68c669cef19bc73b932097ef1b943738bf68b4308049d285a09d2b0d1c5a147718dce1b8c61441e38ee2078c3814e8d82ae) (ReplayFast.packedGroup 6 0x2304839810f1e423f8c07780371fb6105c05e8ddd0e4a1cc403e4afb80d63fac7f78475011a230620b8feb017a48c220bcfeb014e100c4608fed082e10347f292631fcd230656380a711824c0c7f248c188363faa450ce7b1e41030e43d80c3046208d47c38d231fa9216e37f8fe280fb01f411a93d31fa91d96363951b255a1c0a364c7f11ec919368aa93090975091ea96908e838b0a5c0e486ed10de21e43c5879f038a091a261c11b2ce5119637685f286971b24adb42fd95f6158426188a1285a3edcb25885b08ca2fac0f5862906960cfc19e82fd0422386a1a5c4c311423edc2b094bf285a592c42d862908ca2fac0f581d90696172436194a90eca0fb430b884310921e7c3908b012b660bf41a08e1a8987119400a8dbf1f6e158493e86ed09860bf419f94a907f22bea261c46517d60acc7db94bf03b20d2c6d1862315f5119632688a10ac2119493e84c31b7d19362b084652859130e6a78afa88cb119430e811b2a4a36fa232cafb09863edc32682fd067e52a415a86ed08ca2284b2595291b7e317410594768ecb29e42b38a8889872bec32682fd067e52a415a8d031f6e1d940e688a1118246cc76d87cd06ee0d14a3286612c9619bca94885b069636fc02494c7098629e276dc765039a228476d8fb691831d940e688a11f6e1e9c76d47658c9a0bf419f94a91a063edca5f86ed23621e8c3d3879f107621e43e386cb27223ab41bb88a11b7e0d14abd87050b2223043198bba8c9b340c7db8afb052e07243b288a10b86188c847864d107e1e9c0e2d45305a20adc0e247659f6e2bec788886f0ec93c467db8afb1a06072414b86ed0f161e7c123945305a20adc0e28edb90f21d9675695291b7d07163e68c99239605840e285670ec9340e70d8341067a52a457d82b505fa3edca2987a30f4e20ec43c908f1d5a22846818dbe9da7141ca4b4eb3a60a2696a3989a498b723e44dc8702986b11342344bb782c2059c7884b75808e316c5f98347185126ce1108384847f128c11f49478d5a0cb4195888e91e30acc16f48cd83321612268c80709a11f0613490be8ce351b474180fd133e25dc2ef81e3060e06040d8898b11863632212c63507ae3b4c5ba88cc87eb031c8b942e5986a107a146c28d27c903e61728a8080cb17042ff40138d561ab407c4005890218440328eb30026001491483f486a30d442124483890610442098f7889073dbc2108f7086a310542118f6e869f251c47842e7a0d61044830416f818e032c76d414fa4024e4c112814f0c9e05bc34082ad13660b9a13dc27b09061f041a7416f889a053e19e9393044e0af45db8351029e0c240b7414f867a4e4c15e8225289248041a886530ce241e40a7887f0726230c764507986a20c2483c405580aa119a6c0c1db1b022e268e48b1f03922e2269ac02f006234d287ec6ef2a8646ea38cc5d10e320522869c2b303d6434c58050e183d6084658082970421435632e944ea18b140c11b50bb852e1e5a3a0c65d0e81381e2ee805c8f2f072470387972bb527864f084212c993f767d284131f5117b60eb85ec9de70fb47ee4de59bca3bca827cfe30412413a82cc913067541061a1969b067540f69e1867e9fbb3f741078207200d3f7682082091fb940e606380669f873ecc7f5905920d60814af14fc1819e126a75ac07108f21f6a101c26b04063ad27dfc6d90d093e6e3fd84048ef33bbc3bc4f51a1fa4c0c9834ccd999a2f7c0f58b14849f093c36b4355867e1ad410685d10ffa0884a5585d70b8e244c9ac84f921820d520e5c1cb15a5132e2b886850d0218742654f098c4a1b4276fce632b4a3c3275cc0a501460dc2731c47111111016202968288ff01bca25410b8e9a45e427b847f2d46042a704c03d00c259a40638f509a9755a40da42e585ca3ac410582071dbd2b860ba817728c50ec61d88ae085cb3ac427782e51dc52cf61a38b3c8ef344a43bc951a9a8f42d4841825e978b006c5e24d359a6a055485d4d17850244a2670c28b1dde44a2660d29d278e1c02160c2c12239325e8d082d0928325042704c6f887a213a62fc3ff278e3e6a60ec6c122452f6e4618264976f4fd4af783328bab584c01981d7120107562ea81d487cb1aac1f287dc973355dc3804b81939e267c43f858896eb022c00d804d12012db61eb909b12524c246a389688aa31ad4365866f26420e14380935306de0d9c9cc84870aa2164a4cdc99b2bad2cfe35e86bb19612cc62e893dc93ef12c49bf89f707a6246c67046459a2e455c2ff41e183c2317c3224abf83f655a42f04a3787a20f8c48d438f871e1bd463544e389c619f2519c6f313d2454a28dc56f0d6e146c89b838b2079194604380d885fb1944511429d8d921acc14e82fc9443267c2c9897693cf029c22685988bdf073c2f7454f8782153a2f7c6210bdd26fe28387ec90d71594413c4a10a0e4bca402c8c304c1153e1f686c1220a448c4028575108e153c38047ed89421b0445247859f7e10447e044ff8d9613fa3c0d47309bd1c3e15e8367264919ae2b984628ca3159c50e45638ac614345434643889a08b22a7c66118390f1e29485711c29079e1e381e68a7710f41dd8f688a27006401583e708d504761b7811c89ff0d9c8ba44c78a9e325a256c58f2c4d12ae245848d0e0d12166a58bb6876708644d042759e12195411380328433)))) (q (q (ReplayFast.packedGroup 6 0x13d427d815f019e01b4071917f0e1a0aec2e5886126021eac75782de827f466c7dc410f806e4aba04fc10f013e04c47a5409f813e3f947f5841b1fca3facb34872d0ff6031cb418fe721d2110204fc09f021f00947f690d718b9027e0129157158e01742978633250d00967f580251fda043c210809f14dd03de27680f6813f04fc7f3809f074e3fac0128fed021e166c07bd2951fdd027e7f580251fda043c09f8fe71fca4dfc07b96690e5a1fec731809e81e3489c07890ef1e96350c39e8f20827f00947f68feb081a043c53584ef1dda048c7a585a714dd043e0128fed1fd60f547f2937f086659a439687fb01ee398c0d340f78b4e166c7a591011fdd00962918feb09b63f9420d84bd007a59a439287d3004a0f0c7f3839d013f43a47f4400f801e1c92047d40b0765010e23b84751fe624ac7f7400f8fa60092000c08f1c8e03547ed800f1fde09bc7a58feb082e010c7ea800104a2571439d9038808701bc3e04001811e391c06a8fdb001e3fbc1378f4b02c63fac2cf847500021ab435486af017a02946c481bd0452336c1958f211fc601b41ba9170801f000420b8feb017a09bc7a580f7001e3f94704803d0e461c9439487590e621da40878f21008646ac0c78e470b2a035487c8fdb0a620dd40a28fe301c6027a087c00f1fca105c1378e090e461f3c0008feb014603d40aa8e7b021d03de0b0815f1fc6027e17a8eec801f09bc7a58feb014e027c776815f001e3fb42d380f11fce0e9c1fd842b01ee1ca43b4933481e313bc7ae400f84de3d2c04f8eed02be00047f580bd24823f9c239897101aa013c7ed813f2352394c7ea81bd01e201c40368fe91e4203d400740f184de3d2c9208fe712e203547ed809f1dda057c7f58473009e04fc8d480f10fa904fe0008feb069a03dc0d9939e81e309bc7a592411fce25c406a8fdb1fd611cc20b8d850e460d3407b842f0bfa017204fc26f1e96000420b8feb017a028c17a80f102423f8c15f809f1d2e04fc01c924100c23f9c391847312e203540078fdb1fd201c46c2409f8002028c0788121082e027c029891b15fa0f2c1e9805c84df029c05280a3118625c2087c5311e1a3fa207bc4171bba40e472380d5206101f62d3921f07ed00063fc8fe5021e3fb40478e4701a63d2c7f585a701aa3f6c03e8417017a028c04f8d89078a3f9c239885b1fe609bc83480f7257e1fc47768001007200ec6c287e920023a5c7c38fe302ba039c17d8f21075626842a9809690b73fac1e28fe708e6023c723810f1fda034c7a580d51fb601f420b885d07ee000442d86c99b0a1b2242ecfeb10ba0f163fc8fe5021e3fb40478e4701a63d2c7f585a701aa3f6c03e8417014e0e9c1fd842b1fe240c4702872b0e5a1e643fd888520d20f123fcc10f1fda023c72380d31e963fac2d3807d082e1fe4704872d0ff6398c7f483af253d043e4468e47021e3f9c7f58473082e02f493b8ddc92e3391c047c037011e1ccc05e807e911b043c7f3807d082e3fac05e80d51fb61fe47f2804f111a0d340308e0500723fc474b842f09b6021c4b8488d9fd6043c42ecfe708e6105c05e92768ff33f9c20b80bd007a0184391872d23521fec7f580d31e9603547ed8473082e02f4710849b1fd2165416a8f2100da05746c287d581260f167f186ff1fe507767cd872c821f01f47f592411fca043c1e28e4701aa07721e2c4171fd602f41e290f1088338847f443c5811e1fd20eed031088a069e8788fe8821f10b494e407d9fd6029c05180a51fde11d403e859f0b363d2c7f688c301ae391c7ed810f1fce069c21683fe834f105c7f580bd24ee3422087cfef021e3fa405180a5014e3fac2cf8f4b1186391c06b8fdb08ea069c118823b046a3e1c7ea8d23263a3fcc31e826f111a49cc3fc41a7814602940538feb0b3e3d2c4618e4708ea105c05e96ab10b9043e7f5859f1e96035c7ed80a3014a029c4618e4708ea105c1d1810f10ba1ccc39791970f9e24fc2bb8440821f3fac20b80bd014a08c411d82351f0e3f5498e863d1a9901f67f7807d1a06391a047c4172352377203ec07d1fce3fbc20b8feb01aa034c7ed8f4b021e3fa4038808f1fe609bc85f408f9fd20e8c0698f4b01aa3f6c7f58fef082e198404781a71fc9023e23a803d1cc64d1c3fa87f3011e083c10587d50fd609a41e2883522d1069e7f4807101a63d2c06a8fdb1fd6105c0d387c11fa9069e02780d51fd602940d3834d04a24c740ee85fd2ba50d36ae2834d1f0d043e08781a78e5a1fec0d3410f9fd611d420b80bd021e126a0d3c4171fd611d457d410f81a63d2c7f58417017a230406a8fdb04d23f541378ff3034e3faa03ecfeb1fde11d403e8beb1fd236b472380d51fb609bc134810f1fe63f543fa91a9034f021c22e8d231fca57140d34dad9fde340e7f58475082e02f495e84171bb92fae7f58475082e2fac3fa87f323521f543f58d031fb603546d1cddd1c8d340e13782691a0534267018dac9a07105c6818e051fe1340e7f984171fd6187408b8fe5007a069c1ce9169078a082c41a4beb882e3fac57dc0bd092901f67f58fef08ea01f472380d501a63f6c0878f4b1fd6105c05e88c18fea1fc48d4808d00020182087c4171a123faa03ecfeb1fde11d420b80bd00d601f4776816d21a101f60358feb1fde11d405e80a7014a027c57d8f4b23a2) (q (ReplayFast.packedGroup 6 0x3cf47f08025022a3e8c07c842b22ad000e7cf82d327ea0bbc1758f931dc63e840378715102a1fa40018e8b0e4604cc0978fa91e7a0fdc084c4211f4d03de58d8c5719b22e1485d8c2081e32b045918adf171257e2073c59d1f023212071c2171c5d0186054817d002600ca000c0c30806000474b80391fd6032c030872d0ff6004422040c39fd600447f480c31fca0e74065841b1c0e5262061d157158e000474b803900223fa47f384791fd6032c6fd4025883a031c8ae8024813f22146c2879281370774b3440119fd600448788fe6802300447f296690e5a1fec0658011080a3f92008c45d0022391a021c0df1d3a494a008c0011d2e00fc0468feb25263f942019157158d003e0669236800f03741f54001802203c40008eed01ce3fac00380430185001e2b781230b7d00067f58001001e3f9c0038fe5013611dc98d8ff28003001c7f280f11fda1074084800101e204f2000c0071fca03c400880011b12027c7f781770b623fac021809b1c8e11dc8c38ff3250226e48ea878100b5027e04f8f2101e23fb4008859509da40843ab90ef102e1ca428c84bd1bba030e8ea8e46813f001c7f2809f1fde3fac23a809a813f05f473d80971fd214c40038fe50022165476f8fea804b00f41fb400f800e3f940788fed002216542038025097a15bc26f80ed001e3bb42779345102645e43a6810b127e350c7f788a11fd1003e012800701e212f47f28fed080e048c7a5803d018e003c0304025813e391c06180251dd9030e0788fed000e3f9420383e909de10cc535409f8022165c003cfeb000e3f9c0788fed081a030c3fa91a9013e3fa422e8da28187001c7f380f11fda103423980110b2a032c24a409f81e23fb420680110b2a465c8d4893f09d613bc7f78eed024637747a581271c8d001e7f580071c8e027c021c0f11fda10846ee872d0ff61ca43b487250e6202fc0088595092a11d423b84711fde3fcc7f48e7b00f2030c7908fdb1a8a010c7a5400781e23fb4000918708ba3fac7f484710196108407187f50fe646a43f5947900c2019c7c38007233609442219031022e18fa04fc3a701e23fb4008859501b6039c0748eed1e42059404f8e471fd6043c07b81110eae1fec071cfeb01e23fb4008859501961084071410f880610ac7f880cb01c61fd48d48067027e56e204fc3a7021e10ac7f8809f1fd5043e0738eed01d23c840b280db01e23fb407b811121de1ca46ee84211fd503c6008857101e2043c231852921d1043e078842922ad03c600080110b2a3f9c0788feb158e11cc065809b1fca12543fa91a9034e3774a3c8e471f0e461c2b885fd04b649f431d40f18a52004204dc0110b2a026a071c45d0261027e01b8423011b377405f916c804b039c8ea40119fd602347f680110b4e3d2c0918eed1fd602347f680e31fde027c20180251fce13bc07892270a6243bc6a18f210aaa1f647f44093891e02ea012c0931fca038c0128fee8023038c7f780931fca02347f5809f0002043c0918eed002211dc23984711fe63f9c7f4842b00f208cc7f8804320621b843398625163500460718fef01263f940468fed002213bc7f38025874e4a7a008c10f01263f940298025028a3f9c008816527923c820a2c0e31fde05dc0498fe500a63fac04f8001074e10ac2458ff1113e032c05d826710663c8407492e328b6088c0194011811a3fb47f5809f080643cc0088723035500468bc874d07e60044088410f9fd63d2c0718fef01263f940468fed013e100c093810f1c8d04c643e8fe8824f033c0008073230e11747f4807108e212543fa87f323521fac1fb9479000e3e1c221919b04a2255c7ed88ad0d923f8a087c0cf021d038e7f58475011a3fb42cd809f01c63d2c0918eed0262100c093413189da05b43a688232042160479085310e79049e06584750b3648c2071cfeb011a3fb42cd809f0806221c0b180cf0fea1fdc46091a90ed2377403394790322391c14a8f8723363f6a049c08d1fda3fac0498fef0b3611d404dd6690e5a1fec4444093804a027c04683bb08663a1c94f408d9fd6027c20185030262049c7a58eed01263f9c214842d1fca3fc4b3487230f9e038c7f7809b011a3c82071d6690e5a1fec2cf84751111026e24582d502fa34b47f4408dacd21c943e987230e9a227c01e8fe702be033c0008d8b00da038c6a1917f0d8a026c04687e91fde11dc2388ff31fd222b498d83af1fc60b5c0a2870d034600cc02884191f0d05161cf83a12441026eb3487230e9a45fc39687fb007a0004133809b028a3f8c7e0859f1fde122c4d8414586924f7a049c1311e96049c776815f1fd6033c04f840308e63d7427b8fef028a10bc7f8889f031e3c8403681a70e661f6c0498fdb04524aec72340938002024c1368ff3115a3f8a114c1311e96049c776815f1fd6033c04f8f5d09ee3fbc0a2842f031e3c84036840301c63fc41dd84f509f614b428180251b1604fc81c872322f21d348bf919b1f0e00ec114845d1fd108a617e83a3261a242430382bb114a1c5c7128b02831f3fc404f840305aa05f47f4818f034f46a46ee80671c8e04fc818418f913e00043fa8eb504ce02ec24791a51fe505160938eed02623d2c7f58f5d09ee3fbc23983e9019e027c6c58fe5086a00f4b34839b201e1874391872523521d340a28f2105ee0b5423141459eba) (ReplayFast.packedGroup 6 0xf5431d4035810a11b2008c60b1305000e10b856d0006076ca1681d90022061477585570646214a008c56d0006085c0ed942d00224c1c2fe922b0d0900462b68003042e076ca1686b5286207648aa8d2519f200d42fc863300220af46094011808e408c03f8311155a02ac0f58010806b00d444a9040806b06c461b400383b215b400186b5286200d403e8151008e01d44808633155a0c4484d807f015607ac81f80c28157011c520407f808e284a03ec56d00061ad4a188035008e426c775807f06222ab405586ab0d4a174c03e897f252a00040e58a12815715b435a9431008e3bac03f8aad0622426c300860307a20f8c94a81471426072c06190b503fe0a2c0559058839708148b141479dde19ec000882d142501fe3ff950700fb1bfc83b40358ada000c35a942d2136085c29882d3057a00d45c1807f07be0f8c0a384690b3201f467180bd01aa161c1b386cb09fe455c342952918ba14bc18385f71502049435885530452072c80490031fee3d4c7ef807108f2027a0e5d2cb04d609dc81a4147800601fc1f18b830ada48cc35a8217030a349467c82bd06ce1b2c381952120b101fe0018b830ada48cca168217260e180c5cb844b030a3494352836500fe0294115968480ff2d4c05d9077241a46f203ed0a529ee156c2ab8033065251ca01ac00327ea5a14a6486b513d23a0c36585e0800701f43858003089e06146928cf9036e00d481f91bd06c6088a03dc76f1562073c5674035842e3c0c01a404b87ce11b201ac07d0e16000c0c2844f1a4a5a140258d550ada01f43858003030a113c69281b7286210f410b807b062614c423681cb0dfe0cec82c82c5006a0f64029821f122a20ac05e826704de01fc74781471d1109be78c8f15028f108c1048a0280ff037c0a391810e6a01fc71b8e3104123982133ce931e8a3c74720893724863a8a10fc0470c3a08cc08b867b0c3a1bfc330805d0242278436c95c50fae2b444278ace839715b4025846d00fa1c2c0018185089e34940db94311aaa1bdc67c844b042e01ec340867d0396035c0df86fd063e1ac4941821f0f6e10bc47691171d4d08ce5578aa91482540c509421f862244cc36c89e100b9072e05d93ab1816568a025cd5500fa1c2c0018185089e349410b81cb0096087c34080d521b2022a10fc6ff2bca0cea0e5c00300fa1c2c0c2844f1a4a5a12025c21700fa1c2c0018d550ada06142278d25036e50c403d804b01aa4eac415867b037f557c19d404b842e01f4385800308ba35542b68185089e34940db943100f61a1434086ff20b202140258189034216cc1e383fd13c229ac07c8a02831305e409b4003842e000c03dc56d1ce1013e5c48d70800701f410b856d0b320294001903f03f606e465d83670d964dcc519833a8007085c03e870b0ada11a42cc80d301aa3e2c340961b0cc2118c34281170c3a02f402783bb00f60c4c7598151039627a437c86ff037e1bcc19383ab0d6200cc2e081a3043e2d9c781849d000627ec5068a071422282c36087ef0bde284c968805c800719a4758800314c2299452d8a5f2a061fbc517834b14cd000e1198a8b153a289446a884107e2062414b8003147508ce3f388a31452287c5118da11aca0fc40c48a151052000a10fca0f14c62a943f38a26839715b42ab947315dd06fe37b86a3066506f60e58bec836f1bcc351833880fb06fc19286f300fa114c0de818519f206dc10b821f19e608ccaa2871127d108ce2298cf919e61a044f187110d61087e03e8453030a16440df86f300fa114c0de818519f206dc10b844f0896087c13e93ae843f01dc115801d005a4fa437c8107017615b434088fd01aa11b41f3842f0d96048409c41bf80fa114c2b681bd042e49f437b8d5b19be0c447818d70837b15540c241b7842e01f42298c37037e06f40c28cf90cfa1bfc37c83350de61ac203ecec90ada085c2cc807d0ada1bdc1949305096212e48ea8217096e1a9c19280770a62035406980850d0a00cc23187750c7206dc217906d1e06087c78082299e363a447308f42843f3794540407d9d921a8435b930502a2475410b832f0ada1acc03b859908c6029405e80d501a60214342807d044e08a4019407d8d0a1adc115803107ce100c2178f031ae634346a98d6f1af635f401c816106ea01f210bc56d067e087c10b8c730dee0394119826504ba021c4dc86808467085c2b6833f0dee50b410f823304a23b22119c0e50d460cfca1d8261223e021c456868084530f2431d422385f2178210bc21f067e15b42aa844b04461bdc19f86a301ca3964a38833911f2021c10b4223843e113c225855500f20cfc016801b058a25bc72c833911f2231c04382650ada50b4840421f8ada429410681850ada0cfc9bb8556842f0cfc130826508da087c4bc41dd838620d20d6cac50c522eb20d5ccb30846105483a41a787120f7c2b9851f020a0164273818f88da022ca72866a82cb0d9c15e908c828b07ac000413f95220fb453b413d85b211bcb2e41318d76179c30a4127898e3daa08ac45b0359044e3cf90ca8223262c0cc819312764c8a087c2a906820d744cf89770d963a0c3b0898b02ee19c4402410b8b921d02012c6332ca1000e0018f9f05a602743f490ef0e46009474581131dc60bcc174812d1ade578420187271fb900967cf82d3026604940978fa91dc6))) (q (ReplayFast.packedGroup 6 0xb82076c2e700b7140c02d85170a1a158c20e8a6a80b70bf42b085030c4a10a454486bd0a1e29bc3d783d503ee03b407d86d1294e21bc15a879f149a0b440e1846d03de016c651877f031910a617e85610a061894a0f936f26fe03ec1dd841d18c20de485794af083207bc4fb81c30d72325a20ed38105f91066a67805c882f5a3c5b64415aca24fdc21780d521b510362c689492c55101e49d80bb0e060a0434044058506345a1fec6c70c3d0fee538821887ef00b40138b5117890fd612d918687e730fc1ef92b9008d0fc634683eb82361b421f4c5c3219607343119434848f091c64c43d98bba07340ed8fc887a70734168844709a21e921e8c5070a9d0f26a9483c887974de488243c98c6e149417e86331406594450786c113fa281450882b309421b8c2e489bf0d360eec3d394f90c09023601b808c801f058400740c5818a4aea1e3d0231a8d0f162b889e687870b9c2f1428780060a1a17ad69105e90eceb488ce4875f15b425643a18ece245a1cfc4d31e1d0e2e0398f9486c71b8c323420380ee25f20f4c5090f85040601d81010405075e3e49142838f42040aa40618c6e2a7c1c58363038e0c4463d81d700c20e8417e8a7d03d21b043618bd083d329341cf8c7b2b6a071cb0981fd075e07a203fc07f26510ebe37396512a3619841d786950b92417c3848b18875f0ebc58386290ccd0ebe37384a1137e270c1dd879d1a0a18120f4ca4d073e1b9c4a18acd17a2406c314850709424264803909720be07a409681351086594476e8f7517ca259c1fa43a186c60e2c0e383110a4a139a1cfc6e717722bc45358c750d86343c3d5879f073e417a0ebca4d00c20d8c1c581c7062259440eb8bb915e229ac63a8c770d86343c2e487ab0f3e220c1cfd1b10942070c8928a7c83af0d8c1c581c706220184a8386ff035501861b1838b038e0c44b0981fd0d6a0d141d086050bfe070c0eb86ad0d4a174c36d95bd0e4e140c0968525026629f4a31857500c2563c2f68a4d14de46c43ce880b073e2f8c1a38c54873f0e7ca4b834717a10e861dd834506c60e2c0e3831105e618dcb2892fb28c60bf453e85030aea0e845f18cd519620acc37186c5220a128440488a50f4e1704a8481c30ffd0e861d086c305662a2489183ed010231dc1d1c5c90fd90e865e8901b18390e7e5748bab185e2c5c62141c7ac2607f400081c7250e0e721c5c3630c660c441c5439d99ae2f9a1c5d03f229200021b1d6390c662a8cb1c861d153e1aec1b1834514724524a04955486c718d41b182a9050a262c09a8a0b229229bc1c587431502145453e438b8c6a29bc2fe898e86c7408c85a8dae86a70f3408f8bba869b1a04a32836f118d0d2e990952f27ed0d263608629184d0c9e3378385285a4d4c22d93f727860522192c367057a54ac9758cde86471874ab38bfe864303ac35683df20990c7e35a90f485f72d54a2195fe85f329c42ea42f78d76325a17ac57309890bce29292fa85d32ce474a8b4c85cf226c33642df99f22e620dec1bd16710b5e0548a2112450afe00190bc8577174461c42958cea24ec2c88952829f053c00a427da992011c7c583570cf61c1a0e5d5fd0c01051e15e8352827f162c2c6887e8187051c06188ab2c6214d4b0d92fd03962e0474186cb23b6544409f41cb828e030cb1885352c3608a496a83e325fa072c33091af0d01072e0e5903f0186051cb1885352c3618cc11492d50bfa0eb42c585710d6a1bdc7a8962b1156165409f86fd0df21a042d58311008e00048318fc31f76418417385f4827f051cb1880c32c364bf42b8962b0b1614d4455813f0d021c0c43f80d5275504fe06181472c6214d4b0d81cb0c6608a496a83e30c6a0eb42c585710d6a1bdc7a888ab0cf619dc37f813e84530edc873413f8c3a140c2ba86b5077617f41ef83d10bee2afc13e82b1146e244c09f82670fa104fe27484bf027e1d9c367886f10da1e7c4008861101608a426693ed04de0fb42e48c6484fb2afc28185750d6257c424f813f0ece1b3c437887510da1e7c4008847101608a427e8267099a09bc1f68aed18ca15e45d9426f97922bfc5808b6484cf384426090171e6508a61148ce9099908a65e08af716022d7a09fc13f1559072e0a3961b0ae258acb1888ab018627e20a3c6b5028e072c2fe857121b6496437b4223980e320c5ae8af5043f172486a42178d7a3ef20e5c1cb23ba1a142da85b3028e1ad410b8d31224d085e12a942c8397051c35a87890b622454342838b0dee0954b034195922a1e220a3c1470c6614ac9bd415180060d0a0a3c19d032a066c06181470b66054433e8635253a085ca328047207e0c4455690650002072c57a4217833606540a381510d0206743a393aa82a322ac49d4147833a2614061c9d50186051c8158680828f1ad42b886f70ba2538406185710d6a0e2c2e8960d224d030e9fb85d10d6a15c437b80c304b2466c06a860307c6022a061c5d12c1a15c44ea8c35018658ac05d40c38ae258c41d690db24824fdc2e8892905221ad437b8595017a0aac15683850cde5944a83861d0bfa4fd433785030c7a0d0c842832906420c440618151028e0b9c7dd82051405051e13c8611028e2ab45318bb71cfd05468248fb11ec22edc83d4147929a1204308942e827f284c09f8eb0815716d42d8878880ff40f430d407d87be) (q (ReplayFast.packedGroup 6 0x90414b88fe861f228c3c5814f00d601bc18795df11fd0c3e40d806d00e20a1e98881958f3e05441438907098a2c0484288a882a304340a78373008e054443788790f6621343e688db084a0d141b38195061e19848a2442591b60544437884d021a053c1b9804728ca1984470830f80e201bc263414f884a0c3c08684e7002a251435f814f1e111096187810d09ce00544a286bf029e3204368430f829e043416a80c3061e0434036890712164c54481430f89ce10940a784db01860c3c0868a0311de242c35f936489b7043400a8425029e01744a286bf09b618c44874425829e22d4086806900da01bc001842509ce00544a2890f12d61afc38f84db03921874b1c892c89cf043408d814f116a1d8402d942311b510966808635125258e42e8842489b71b44086430f829e043416acead11b5053e45a886f05aa0c3c42687b309b64db40a7810d002a1ecc426936d0ec206520a7c10d029e238226dc00309a10c3e187886e89a754244a2430f909a206c3d9810d061e13449b681950ec20052268d26b12d5131640d87b300da01c4268926b098913463d9926b12a90c3e086806d00e20cf4187936d029e27749888faf13790c3e19e806d00e2275c9888faf13690b5626884db10de0b543cf88a929f2043435a943110ea211c437884d00e201bc38c8ffd1b1a236c23093230c0619842e08649061d0cc61db82be85ab043436680c3067a01c4037835720aa356c02d8faf1dca14bc198923f05aa409a198c33d0d6a50c406190551ab6000c038806b0662367469a8845057e134a26dc00320f1134e2308e6e88a7248440d879f0f1601b4038806b00de070c12282cb0dda197434c89750a8657a4229896089a3127c43744c78b921922262d31112c1127e3d984da861f55f448c421b85ea25520cad26b12e90546086862500b61b52086c49f11ce01ac03788a302a20654454830f113a072410d86932c6e0c3417e810d098d0c3e18788b5093e228c14b889c832b0c3c45a849f11462274159806b00de0a5c0e4821a82a305442b7849f1146239c034806b00de030c0ca88d51172236c32f8d9f039e18842e191110f19054626288c9061e127c0a89642898b233c47380710d8e148446d88b9118a12e62bb90b3094e1b041f6850b12b9127e03884c5093e12e446488cf118a42cc41087bb24d6534c45744b9893e0bf4262806d00e2232446788bf0dca4c4440e8821103e446c3dd888124d622bc0c684d0893f1314269849f1192159445f449f91ce134c2b0851d0b6e15d426286b3093e4cfc457449f91ce01b4038926b09721ee407d881f19da127c2a288c889a7239c262806d00e2134c2b7851d0b6e15d427388210a822322273c4d311ce1acc2b7933f0f76136e93588ae89a7131446488e700da01c4b1b88bf11522274988881d2236432c06188d4899b337c2a594c8898b239c26288af0d6602ca262c6e705ce233c93587b50f76446c26288bf05fa1bbc26684d19152542446281c310061284282958d220a17042f283bb0c062352266d26b0f6a200c473806d00de0c3438f88c50a0a44142f584c7a70e2352262c4b901f649ac3da911b05ea235436b889c8987412c7b18375205912b603480bb05a601b40378dab1e56230c06a82ed05d621a20cac5270c7206542df44a9839223fa187c30f0fca239a187c4a9095a0c3c47344b9a6b649aa187c8c900d20c3c822852d0a4a12e441087bb24d6262425c881d101e25544ad894f0aee3b4c46d44b980da01c498890b3134d12b6254806d00e227b44e99045138a129c256852505fa150ca828821149a1eec93544ad938a129c034806d00e215842a188210f7649ac4e48a4c8953239c25486c7095a22bc1878890895b49ac15a87b52236514c44e44a98d8e01a4451830f068214ca0fbc76103ed1256261801486b30d6445b44858ada43d2240c9e1040a0d3a227c5c711be0cda225c78508362b5a220c1fb27ca2e5a21acb1516061ef456f422384462ab2218c2ad27ed10a668986f6812705dc04941b3a12e082480141b1836606c46079102883b1acc36383b087bb1b94254438f927644a217bc5670f050b760e6841c85b31ce48ab841e81db23944ce405b8a0607dc02d841901da143c16e868905b10b760f7877681db140c02d83dd002a03b40f78a8a81db1064076834103ee0b6606181da81db016c8a581f680b7106417b813d03ee03b428483d70d7a016c31290e503ee1b3416c40ed83ee1b3420c80ed05b311bc45d40ed85ee106421481f70832067407682f700b6140c31282d9002a0c241ae82dd237d0b6616c89cb071e225c5e944298cb604f220cc04707bb43140fb438f86120e3a076c1f70dca1b8c17380ec87af0b9caac42f7818607de0fb82f72cba1b3462e850307ae24a431a84310ba6359a17bc1f7098e196c242418f8ae601641c483df020a4dfc0c741f783ee140c1ee41f783ee03ec02d862518c2431c32d850314ae07bc0e182f703cd07de0fb85170a1a3d0453541f780b6140c31281f7290a0e2463083bb21da106220ec1c916dd069e35e9338831b1b2c19f8cdf06ce32eca64817d1ffe1c0a076ccab0a12324202dc0ed031a15a40c685dd00b6069c287841c834f06346a78a06831b03b402d818d0852069c545442999d229e20c6c0ed00b6143c0c681a7083b31a402e418d8186) (ReplayFast.packedGroup 6 0x1ae0a382c900ba0a1c30e8639199e33245568b150cb601ac41f87a7061e0b3c88488bc859f333c29186b7162a07348d88c1f13be15bc99f8b7d059e16b2187cb15039a333c32d8aad00d620fc3d391b1183e551c197896d0f420c3c5ef432f962a196c17e888a859f1a9c36584df09c22f7c1dd80fb05660b3a143c14705920174a9c8cc91c320a1a194d4e91f150a1e6679547050e19f44b68661155a32b4360865b13be2c540e686230f4220d49c58bdf04260ad460f899519750a1e5568ccf0cb6551c17e886710760a1a16ac7a116290a1e0358b14842b197415a821484f72ab458a8311028a2f7a120c67704810916b0994c32b860906151867e828f051c53641c595c6043a0a3c1c50586090422b8a95002a1b2c1ae8e830ec209141a082a9021e31e40a34245892a43ac55d88bd16f50906061877680ff19bc03f41c5838a0b2422b827b1832306c35d8241048909ee15a8a95141207343be8a96838b0b240e2828704f6011a0e2c2c908ae0a1c0e2906705a90c3e1b394650cea3a0cb4382f58ae2265a16ac4652ce653cc5bd41c596ee31346628cc72afe2c3c35d865d1d5a07148dd42878d9a42140dd801506220a1a164ca6d0587383c772428797ba33140a28b0e84f70cfc365836719764fd40a34273aa121c6a122c6d110de1e7c8d88a4a8483073456d423b90f23ab211ac64f08cd086e11a823b1f2d07960f28207041e404a0f2cffb208d070680a900b08f6001a0cac15504e6053a003d0151dea3d5c8038e9f202205b42cf800682e754243d187a710761bbc9c886e319b9055e77a812d202505462c7859110fd053e34e912c82972ab45f68ad307f22e820a4caad199a0e742bb813197b20514586410d99522f3c0a28b0481df41c4306905c81d302946978584814b0ab48584071852a1c0a037c15702aa006c227406d810e5142035c62329e901a637382b513862294866879d0bd646c2010c02120b50026086800910de01a41f586bb11b501a603488ef021a002443786bf0da21874b28815080d30434004886f05a9005e0618a4c801300240e18017093e03840a84009801201ac00b879f02a204340348355002a134a035c0170e1e0542004c009021a01ac3d9879f24d601ba035c06b07d5005e40d806d00e2005c07480a5050e0902074c01701d212a449240e9914601c4036881b2622005c0ca40a580121e7c086950905960fc448f406faa1224c2035c79f2171005e24f8009021a228c24a88d511b61aec1f586d10c3a0fca004c30f0f661e2c0a8806b00de49ac00480171242367c26885d108a64d7200bc009061e1ecc0a880a50386005c26883df0291005e1878009014a1ecc9358016814b1ecc935810d097a206c3cf883702a201b403882d10596542407d86970d321a34498821b023613442f890c907761bb43c3854312c1005e0e688f280130bd41878009002e0f7c0ed4017861e1e7c0a7800903860b4407d82cb0d320bd43c5806b00de0df400b89272bba241a00bc81b0f1601b4038806b00de150c376824511450026187815105ea00241f081490f1601ac03788d51b3e228a004c30f02a2002422883cf0cd50026034879f061e0434212857305ea1ecc935881b106e054431e806d00e201ac07786970d320acc05282270fba03a4ac4801703820eec08d81730262002416485f11c7a389c4eb864f065e1514721827b1c7504c62b9806902a20294113801700da01c4194845d1d020b2478b40e980d21094052806902a2089c4cc40a585661a5c0a88069029607940528dab01d20dfc019935d026207020f2c15100d201b4038806f1e5a1964074837e814b0544034844d08ba05240e08131006603a4045915b0676029425641c183ca04320a5c2b30d2e15cc08680692b12052c0e0845d002e04c40f2c01512890706038806f1f320b24750414b80d601bc71c82c9001104c6086811b02a201a401682c30bb209d40f288db0cc204c2077c30f02a201a407786ab0fba089c447815081df0c3c3cf82cd01f6562403484250ae60bd40a8928d09ca052c11380ef08ba115419481c088ab053c03680711e62517c1978ed9098503be036806b01de38b4194c3291f5d03be0348151044e1e7c16680fb251a109407781c1825a27d2077c06902a2089c019879f084a0ca419780ef03821b2c84341c1821a005446a414b861e15cc3cf82cd01f613941ea82f510da11540a886b700d601c40378e55089a1e7c0a782cd01f64a342b984e500d2109498181731b56393c0a5837f006605540e0817b02e2322c7288e3306ea39320a5c06f00d636aca598e2310be395c727802d0296125c09a8e32892f01bc035879f059a03ec0348f5d09ee396c75f859288ab0544086806900da01c4037845d1b4e3cb432c902528be17041bf8f5911b63dcc07786bb203a3bdc38b84f51eb9109635782b1059a03ec6ff849712250bd60a7830f10f21f343cf815100d208842eb845502a20cfc034820d05ea08840e182cb05624d6467f81c685eb1c640e182d101f60bd2187c7b302a201a4187842524d6255410684c506aa26d2262c10d084a005408d830f10f21f344d6881b0f3e04340368071098a070c16585f30d321bb42a14425861e206c03680712622109446444c582a204340a784c521c60052212c15100d2083424f42418f16053c035806f124a))))) (q (q (q (ReplayFast.packedGroup 6 0xb9450182230c4a3f3a02bc1af03ae346c36580530d6a015c2ff842703cf0d0c896405783ce455402b9567004225a42fd804d0ee5079e02b890083af559c63180578292507402b8600835f030c36580212d0e53241b3836528ca24ec00190f8829306bc34141078186014c20b852e81df3a0c3658b5712ee42841848abf2b82288202bc6ad05fe0242029c03500420f7c7d7866b06620d0a008c6c7155a1b2c18890230022000437c814901dd00d61ef86b5006a507c2b5937f09620df4a188f2f076e428c3a18133036a11b48c380a10df60292028c0511e0d00d601080350cea4aa488740358d0200d438383811f5d00d601082290cd5008606185d1070a008401a905500a6180c8f093c112663672029c3df004100d601083df00420e142e8860323c224cc0eb8573044a00d415793f68043174401081f70c050086083866f2a0e53f41c280c30aa243c40f38021216a014c8f080c30ebe0c4422e8c5d00023994ae3906f20b6419402b41078186415403f93f70b4600740168107004107de458802183ce19bc1c285d10186008482a81f70c064f045988d9c83ef030c337950703ce53f4010905500fe18d462e83850aa242d487886b5185a4fdc22d92c320de416c00095c70c22283a0f3c66f2a0e030c707852e8043030c2a8866f2a0e0c441c290b5000253f487881e7155a004431a8c5d0041079e3379507070a174406181e718ba52dc31a876283cf0e140618551216a53f4878866f0ba218f436683111d56000482d906f0c2209e433288552352079cb0183da83cf467c81740b9816a02e41af86772889075e0618385064e4f046ce834281e703cc08d86d5072a1d8402d40f381e6046c0fb86d481e70fac35d86bd02361b540798c7d167d03ce08d86d507d61aec0f383eb0d72046c36a841926420d1435d86bd05762c2465b80f327ee07341bf81d6872b1b2cb128503083219bca0293210d0223941d6438f95be2b7424a8ab286ff446c43883f105950d8687e86870d26468a04fc6b520f90026004809e86ab00246c2433b80123aba185c0090af90bde0049140813b002404e42d58012457a164c0c30c7502c605881fa8123581c04842658b16316a121c0c3067e50b4266818c826304c45564197839257e20b2cc2306f9043632f88628213177413281db20ce065c5888265032e2aec32f810d021245bc03482f70522100c36385dd0d66170c1649391159620fc3c887a7048646c41098adb104a42140b2844b178a12d4160419784ca01a417b82d5136e065c36c89e0832f065c1ec42d580d2100c412410985aa0994833810900d21884185865f272220fc3d385dd03b6043420188252a162ea45658355179d0b5619d82d486ab0a5c1f68fa485ab01a4201826505aa419c084830b104a17740ed810d225e0d841aa8fc486c309942ee82d503b6419c8978069080604241858825021a1b647d8835587da2c1414b8c4086170b54084826500d21b1c185913d0db2235c39f82fd16c20f445b5433b8a0644f2185c2d504ca2aec83385dd03b604242e180690c4233845978113028a1b0c0f588430db2185c2098f8c85ab594403481090c4204341329067067620fc3d382d515ce2d24580952517510b56132906700d2042431085dd03b63eac20188251f920fb4582829716d5042616a810d04ca01a42ee8c4f16f2073c0ed8b11052e3eac084912e85ab0bdc03442c98cbe073ca1a9508821b099403484030d8e177482281db20ce0bdc08680a9014602dc570836112a644a40c0929d05920e5436c830b236e3b9c7d542c98cf63f240cbc4111f99043603482f704ca419c35987e51442338416482d5017219d4aa9957b0a6e065c086835507024dc41168561067620f441f88070f4e52e47d7826f15f205145e1435584ca1f9451082c905aa55ec0cb835485931f9416482ad06ab1b1c3f28a2119c201a417b826520ce4fdc8a7810d05fa0cec41e8807297229ea19dce6d19962dec8478b12861f41147df839485ab2794b3a838e8593065cac7426584ca0aa48eb86810cea19dc16a88cd05910b5657083611315099636388cb04ca0b5433793210306546a16ac27b152e2a6416a865b0bd20cfc52583f914110bde317862116210b560348a9715262a6453d862105ed05ee0bd817d28c5099603484030d8e177413280a72aa6161416a92b5049649f47d78561150e29ec1e88a9685ab1774034840304ca19d433e80a70b0a4bb4245955305aa0c3c197c6f508d10c3e191806924fa3ebc2b08a8714f6209c54c42d58d66525468c82cf8db23b12132c27b04ca0b2413d86c72b463a0c1fe42c9918e194405d4265918e27ac46193f7062a3ebc13282192a4e1dca13dc6c72c4a14d43a383c300da22ac570962d017509ce3638ae10b1a16f436c8910845f355cab4822e832f411436c83830d09051e00086d9200d01ae31490e080d3051c164805d00d63f446648273059e01a4842827a80d33f440cb82fd19862ab460f8c930b8632b44b686c10a0a01a2167c1971fa22ab43b0905517be27044b682d4832f50147e88197162a2ab413d8493210a2df43478c1e84e70b2402e94051fa2332413991370a364fdc06b8bb504f509ce7e88b15039a09cc628827b0d96421460f91b10f3e1f1c1a5427b837609ea139cfd1162a073455686190ec241545be864b04e5) (ReplayFast.packedGroup 6 0x33dc0fb834d140619ec68c89e1154228dc2fb83e31356068c3b68b3b010e16141b782038b224dca0fbc6cb19ee48cc1a6867b1502410c9fa82eb04be4dcc04385910b0907a637a8633018618d40f78c5d1d061b2c35a8abf150219ec12582590e020e1417841e78c66030c31a81ef18ba0bf43658cc11d06009430e86b5283644b41938e8d045e097413182910cf6525404494650c0634644b483450d5629ac2d280fb14ee39fc0f48a5883cb2ab40f58a40838b19ec49a411186821c72012c6b5090a21cc0124065953612e4548402581861ad430c80b90552475c3408675022224f41ab86fb045e4e6a00bca3d14c62a340e195090f3a1ec400b8ed7216e084c1c28047155a18ccad34017838654243d288070f3a1b141598017155a00945ea80c30c660bccb2c82fd181a300c88384a10776019438b40258386005c0128aac802f54243d388790fbe005a0d7c2e704f506b60e28028834f046c1b041498dca4aca0a3ce6704123922098cff92c223fd2086c1cf0219044e32d94068217170c31486c302261eac421912b224255f204ec633010300840148057008e052402980c30122042c04e8081068a00840618057034e0eec68d81490052014c17e8147035a1e7c4009105035e2e945958131179506be0f5800106221074b2c8b1716022d3a0d6c147013a042c3608081068a00840148057008e069c1dd8d1b0292014c3d587c70fc620340d7912b03ca4a1c97d841d2cb204d40f38ba3174a06b41f68ed32156167c7ba41e786ee32641488ef31651079659c8c99176106be42187ab013a042c3608081068a00840148057008e030c8958be50b922f9c06196591772541c3308348828f0274010802900ae011c0d383bb0186014c17e81b3020e4bea085c09d01020d14010802900ae011c06181a70776014c17e8aad25f65964281810b0f561f1c1e48147175a326459a414785fa1b140a3822311e1051e1bb8c9904160f2c5b2410b8f3e2004882826e813b015c01481490042011c0859659013a29aa098c2970cba16ba085c3110261020600980030186014c014814900ae008402380910026069c1dd8d1b05fa02040d992fb225219840a3810716122c2c55c8ad915ca2b0c085414781860f245644081808e024429882fd035e1b1c94392fb083a5964a31912903c604cc2ba8661026a079c0a380810b9e07dc10181e517262c94aec8b9484072f5c5de83ef1795079615a90bb03c907de5ce8b3521762fba040c2fd01022f541078225040607da112c3470355083e5ac8c7f2176300a040c2b3041e2c5c040822503ee0e8c5fe4225868e3ca47a6895f1d31083e535862900d62cf47fc4147828e08945a5964518b22fe43cb820f1fb108961598bfb044a2fd45a3821f1891089658b8c33074630aa0a3cba3035a2eb45d383ed028d079e894866105fa079c1118bad164e2e3c10f8bae844707ac1598c31188e2d2c61d8ebd28a5079ea31857505fa079c0fb822317262e745c883ef1729088e37181eb040723d45a041f7980a2e7c60a8b171849079ea31857505fa079c0fb82970392576c3ce880b1dae2ef45f78bd71da62f2a0fbcb5b16e22e2c58b8b3683cf0ad437390bb03ca07ac1a381ab16b107965958b3507462cb20d7c04706222ab4827800116ea0ba40f58bb121762e82048c50325f60c4478081af0001004e02b814900a6030c04886010d4a559c38187050cee43e42c982af02fa3f8400985030db63c02048c0210052015c02381a71a36014c06186b5261245542fd8427002212ac2004013804200a402b8047034e0eec0a480c300a60bf430080910d4a559c38187050cee43e42c982af03023f840d992870db604cc009890080af229c20b805683672ab45868ad316062c8c15986e3074506be556839d03d602367b38bd880af014c0d7814900520084061864514d6280c62e852f036602340408625155a2d745df860d0c0e18240e48056811b06bc50181491f9e07948cd808d1ce906be45384030c8a014c06184030a5e1ce20d3c605283a17fc9848969009a559c8aa827882c3559c05d893b0cfe0a04381410781860f2204eca3514b6281c50f806b1519003e0b0826d001e1da404e40ef83d6015e36082b32a121e8c3ce88470f5213ca014d529020e014c36586b503ee015c01485f90d62455498484bb1d064f9417f81af03cd00a60618e8300a6105c62e81f700521ad407780210d9606bc0f18057044607dc0618e8300a6105c62e8029040633040d384411a322a0450141a7835e1ad40d383431e09069e11180c31d06014c20b8c5d03ee00a43658057004206bc0f182030d02187435a8c9d1c7e061c1128abf139a2a041a28a2b1572069c55a42258d6a079a101c225014e3a0c06186cb00421ad433d887f23b61c042c98b831d921dcc1da8436805300a4a0e81fb05fe581c10141f7882e1b2c061805703ee17f435a86af1e0e01348aa822300a631740d78e830bc208a411280a704f300843b941f78186014c20b8c5d035e1abc35686b50d963a0c2f081f70453030c03a8079283a4c1410182d72c0d089674180bb0b0a267cafd42238d96014c74186b501520dbc9b9859102ee060455f830706f6088c028955684471ab40fbca370c05015e36581491a36015c0ebc36f23d1015e20b81af0cfa19840a480c300a6317401080572612)) (q (ReplayFast.packedGroup 6 0xfca0f81510d1500fe013856d002e000c2c7859103b2020c738805b007e0b9c17e8b57002a2fa47604083868250ec92b8035127619dc9cd917b023d00d601a870280e346c43e58b9a806b028449e4027804e3cec01386a726a1009e00180270ada43d485286a10d3a0ebc2ac8705127a4f449cd40278ada009c01a86610e0e1c0405086a7075e2792013c00312ee005400b88fb0c4a0b9c2ac8b67004d00d64bb8003002a005c17381410ada2d9c312805b17d21b3c437884d0f6623ec013855714762a9c527843d05722e1c320402789620bf42d44017806a009c35a8017067a0d5cb4a9431029e1c142a580710332344200bc05b0c3a0b9c00b82fd007e0444014807790b2018602d87670d9e21bc3cf806114a6197450b4061856a0184a29865d142101865148a1f143a41fc513403f8dce1b8c529403582220082013c1110101005e2b5831f0069001e04e80070ba2008c35286dd0022005cb0986830db6018409a855f020d005e00385fb0ba21ad435686a5002e541cabb80230d0a095c23340178d6a44b400380230d4a174435580250dea0cfc05f90a50ab20be40a695290eb9001e01186011e921ad48968027007e009401186010bfe0eec0e18061018608c4a94863724fa118422d95070d0a477477793c325360044a3186fb06e21d5497d8e8d22ae027c0bf8503020e01dc1a8899b2116001c3148016800f07a40fb800680ef030c17e8a6b148a29a415a81b280e71b0484a4061807e030ca948060807f1ad499f803f0ba2002a01fc0230bfe045400540278046397a00cc0110016008cb09802501860064013802b015a1d3c05884012d1e020c059889f00f201cc013801900ee01d4b4881e715fa00fa041c023018618140e18083083e02ceb48852e8107227c4a88a6b1346264c2868216807f404c84b8e7520523cdc8548f7f213e3b2c060803f04e206a40b480df0ea10106011961303fa0712008c0110046030c07380bf0e390046011800b2c261a0c12280bf285a02cc01280a9016e16440bb817d0302060c0eb94c5008e031406780110bf6119a008c0232c261a0c01280c30d6a08c42ff926d0022260435880db2b7e0f9404882c300824bec943808300c1033e01182570d090316b09860508c2583a05fc0231ebe180435280c30dea1aacab386850556096405f8591062902feab3961902c102ce01186ad0c023d2406780b30046559c0c08bba8167008c35685ff019e245433e86ff001603f4075832100461ab42ff956724da584c12081fb285a030c35a8231026e04e428184d90a5e0c3403082c701b603d47828083820e02fc05980831e4e3a7c0ab8f571c964a5c06381428107020c46c80e31cb9020e01b80830e661cbc8c7875925ca3b549558ef8817f051c0d58a3114e607ac09840b38166236405f820902de21ec73c8ef11d9a12448bb40bf84123ba2059c185017e08240598fd71c8a3c7c0a180c4830b08240c2831723ca29145288b17145906167928f23081e38a2075c0232c2609040fd9567004a0d4cb2c83cd17760c440758177026d033e011956701861ad4054912d0b2502fe7ad82091e8d02ce06780bf1cad0106188852f18ba0e94556400b867e008c059800b0d5a1a9480c956700821c141b58bba80830cfc0618040801702cc0128243008e008c06181cb06d6039c0c2800a81cf559c2c9400b804617fc06180250486011c05986010396559c936836b0482584c100833f04621a1419182ab1df6231c8e08369024201d419081a1001623440e0831101ce041c0f481f71eaa0d447bb8539050d07de0fb909d1e16424c7398479113107de2cf899b187907a679c8f130b3e3cd20e5c0230bfe180401280c303961c1c382867524da00420e5c33f2a9e008c0e58601018643e40ea83fb121907560be882a81671ad405941b3a6ea4412083c107140d008e0ea81b3004617f40f4824904a208d434041e98366008c2fc86b50caa4a6c33d86f708be09820eac0230bfa1bd412d846c836706cc01185fd0bf21ad40ea81e90d963a0c22081f70ada382c67b92810ee507de079886f0f3e070c0fb82b1059507de36586b103ae0e2c16f846683af1b2c0eb41e9848606ca0eac1b3048618cc52a863301862a8c15a81d483cf140c5798c5c83ab18cc55686350d6a062c53b8aaf0b9244b454d8819152106ce0ea81b3004a005c01141b3804607540d981c30c3a1aec368886f2d021e7c0efd1b1145906ce0118025204618cc18881b283ab26cc01190230c6607160128311008e06ce5568a13028a2902020ce590b25008e020833f0e3218d4319802501861ad40d981d50c0624e435686a50486079c1d88faf0622077c0238c5d038a008c55641e583ca284a0d9c0c307be0bf4020833f077618cc01287190c6a1ad412181e71e0a0c4402383c718ba571c0d9411f855659ba020c11f03be18cc0f381ef0c6a030c08f8c5d004a0c442ee8231078e39947da8001034a0104ae3873683bf18cc0f381ef0c6a030c62e80250622021c0ef80b5016e07fc1ff95c720ca280a0efc31103bd079e31a86330186079a08fc6350c66030c08f81e78e8614ba08fc1e70dea48cc0f786cb0c6a030c6608e83004a1ad40fb8abf03d2280c68c8a370bee109c04f94e1023e57341178c8901da212a0fbd2330c66030c31a81ef18ba1b2c66086b50bba) (q (ReplayFast.packedGroup 6 0xc4451d8aa514c228347c281eb0c4e08440a28a4f144a0a2c0fe81b92649022e07988790f9a01dc009808300820d2c5304083802a03cc437879f092a020c5078a270dae1c3c528408380821aec00a80f310f21f340099321210a4fdc1a2829106ee28043168a4280e31b3416596810f4e31c4742406d8dd2069a032c6790c85010e17380130082010c032811b01e621bc43c87cd018601b452c834b00e22d8c1eb883080db030c032804305ce03cc437811b008201b45b38071203e20c2038ce112ce60b82036c0f310f21f3443780130696421447b8bf714c24edc50c406580821b3402288ab00860f14030c5710cde19f4340840d080e03b41d684150591010e45580431d060104b128493139e0b9c03680ba80870104022866f0e8e1c02020c6c7008200fc352866f0ca619f4226960d0592501417a40418d8e1b2c022803f0d3a01040c590c280831b1c365803f00820b9c022896d00862ab403f95470d7215ec030805d15520f043109167056628fc5ec886b17bd018601f82e70a5216e2022c013008d010e061803e808300fc061803f05ce1b1c3658041155a25b45e68c9f00c22c0a020c6cb002a29fa01fc6cb0d7200fc0208013008e00540418a7d14b21b4c437886d10ee1e7c40d87a9105e01c45e38c9b190e3b84a84804500ca323c2bb8e9b0a7e0f7425388110086183c4b240838d96010400a8013008e00fc17e86b90d4a020c37284a300e21b4c437886d10f2200440d87a90f9a133c3378653087a150c29e81690aea471c1a2808b19a22f846578c532a4644ac3e59555295a15fc1bb81ed019a08f416a408ba1662f4c622831b05664794a00407180821b2c0098071008d020e3658013008e020c038c02100e201ea041c6cb0026011c0328a9480af1a94354805680ff170c2e48cdc80cb1a9435393dd0df24d4202bd3250df64caa020c05700ca010403bc66f00421ff403d40418d8e2ab43658bcd160607ac35c8041194a2da404085c91602187431a87a318ce10ea032c0570d8e2ab401f86cb0d721a9c032807b00821dc4040861d0c6a01dc159807f16362c345608b2314062b7c25085c906c6206490d843d162a15d4b23407f80fe305c5b98cbf21a61e5c0cb821f05260a64331883280ff0acc3b884a100fe2d0c6149053160101fe25081eb00fe2d745c683ed0b92220c421861680ff1284aed879d13861724557407795a62f6403b8ba080f70084011807e80ef2fcc02085c9167201cc3ce95da80cb1b2c3638a4100ca015a038c6cb0d8e1dec02040658d8e2ab401f82c3000625b45518a9105662a6c53b86e50aee486c03285c9087a53f455740578d8e2aa402b80710d8e284a038c6c7155a01844b686910c4607342e186a500e21284a8180ef194a19849ee40718d8e2ab431186a52a060c6465f40618f421ba41f440578d8e1b2c520403f8d8e3174365803f00b60054707965c807f1b1c78086cb00ae023455686a50d4e0184093888f0376084c0a28311007e4154224831d039a1b9c38f87a1028240dc4b640618d8e3174365863d00c218d4020808080c31b8c3638f01155a0bf422481cd0c4653c202bc6c718ba015c66986350d9646dc04080250121015e53e86c7196a12843658be7155a1774030805709da13bc3d081eb039a40fc6b58d911b36086494f40618bba1b1c3658be7155a317420189a905fa1ae402b87a121a6073431186e50dd21b9c5c2817300d2083452640578d8e2c6a028c2cf0e9100fe0128020804f0e0c2e64013807e009400940178912009a009c03f005200fc00b807100261d0c03d862504ce016c25f8076802701c401f80130d6a015c1c4805109aa063a02bc07b007e004c35a8017010601842fc8056810706b401f407b80e200fc00986b5002e0cf41ab95171ab60e7c3814071804200fa030d3091a9619344714013807e030c009402d816e07c2009c03f0042005c05c86a9007e018419e83571ab63e74009822b005a0654a748e5904f90186312803f00a60bf43658017097e01844d7406f8e0a123c381403f807e1d84038403f80de020c11c8017002a01ec6518071007e100c0348be908ae19bc21880b9045a190c21e803513ca1a9c8e3857529a204f4367886f1036384a041c61900e300fc0388523007e3ebc1ea871280e301ec0378017007e100c03486e505fa01c4079810f10de2d9c418407180de00545f48923010601c478183412646047c33a893b127a3dea041c06f002a2fa40e180718c4a016c367886f0f3e01c203dc46f007d01be03d8357067a00fc00b80831ab6022c0378155005a08ac2378d9c8117005c03d808300b6356c312803f080601a4372817102fa25dcb18801519462d9c42c4083833e415203dc357002e0aa4991821d131623a4194867521be0c0c84084f0807f00fc23e9638807f01ec474807b007e11f411c8083027e1a12041c03f047201ec23e8083137619fc9de8706810758c403dc03f002a295c5f4805d01061b4c437879f10e235443df8017002a2f740a48b3320aa01ec0384083802a2fa43158b7f17c21b3c437879f277100fe01f858908fa005c041801d0062267c02e8761055a1164045859908ce0b6426c83e68107428401f899f10fe57241ad403f807e005c0548a20807f11f401f8079182100fe4bb813f08fa1a12013d0a708b1005e3668017004e) (ReplayFast.packedGroup 6 0x2b469e8d3f085a10bc69c809b1a6d02b600286850142100c056842f025a04ac6e18dcd1b92356439d9668815b00146d980a1080600346fb8dcb1bfa11d40948125271e347c24d91fb2bc1028601c800d000a1a049e380450de21acc35b82a10a5e16ec0958d3d082234e2033cddf0822378202dc0051b7211146db4039800a1a0433086850c3a1ad401c81c303b64204033805b016219bc35986b519721bc435186a1197e387c4278835182e10f410981b709f2401202dc6b30d6e016a033c0050d021ad401c82192d62076c118828d00ce37e46de8ded1b3209ac2088473040e1e6a033c16d09ee00146f48db51b1e019c23a826b040e0b5201cc0050d021ad437986b30d6e00e4050808327ea046412e808d1afe13dc6bb40a1800a1a0433086850c3a1bc435a86b30c76100c05080b1155a1b042e193f7164612bc4218e6b0c26259c27b8df91b7a35fc13581cf0f35028635a86b30d6e010c58f40398d661adc01c805b80862c3201cc0050d0a1acc35a863b001a1a04379808327ea046412e8039085e016c6bd8d7f1ade35b46bb8d751b6605b423a8e53232e380202dc6b505b900e60028dba801b001434086f10d661adc28185b7007231742018f01015a016c6b88d7f1ade020c0b684ed207e4fd41758119093a35ec23a80d1001a35da02dc50300721adc37885b70d6600143428c5d1e021ad402d861d0d020864b5884332caa0eec546829b0609019e0028db2807300140338db30071019e37885030b6e001434086b51a7a37e40338d1d053613ac6f4848d0802573c10c8d7a80cf04946e4403980ce00143428421008a00e42cd80a10fea1fdc8d487692cd2578405980bd017e04bc0928d28817f342c0948d06817b058c0c840b38de21bcc35b8d330852370c0918f888073350437885030b6e02cc6e680051b7a04941848d21207e00e414f8d988167140c35986b71b9a04a49c78efe80cf0014359837300ce36f46a08dcd062204a41768d6306ea376a033c6f10a0616dc00286850c3a166c05087f52352108435b8a7d05fa1ad4359806728f259a4af082d107a61e9c669823b221502862cd847509310276378874a812339f469940838106082c1038d68810700146b782051b0d013e2648d7a804f00146da8dd31aba1e5467d4005800a009c01bd0e90de200dcaf64027804e001402286b50d661adc0418de9084610846f78deb0a5e039433d859503b637c46bb804f08ee00ec0fc4083800a011435a86b30d6e104407281db011a35ea02ec03d007635d2027c005008a1bc40278cfd082257b467d404f800a1bc402e804f01aa00140228de908163b1c6f0405d81aa0014022841100ba3b1c7b6405d800a1bc4027d0e9006f48242314027804e0014b5640278462009c35b80430105009e00286b50d662c82002c0050de248ca002c6f3006e2634002804f03fd001602e80370de21ad46358027085a03940ed867b080602740008dc51ba235c41028004804f1ad407281db0cf61a7404880270e05027601b805d0cf61a741c1870281230c246e580ad1ae1016eb2e8448809f0a9401bc6b700ba00dc13f86b3013a100c35a80e50cf6076c04882af23b602f40468d531ae235ec6778d8305de0bac6ee8d2b1ae646a40af833a806f1acc04e805d08061ad435b805b00860284072867b0122476c5c48d8305a6354c6bd8cef08ee013c01b8d7d0b4e4afa050c6b501ca076a02dc09d00ba187420186f10d6a1a7c34e86a30d661adc140960301ca076c04882d32be21d2c17e8073015a016c65e409d81660284140827f013a02e634e86a3242502ce1c684030d6a02cc6b887ad03b635e467a40b3833a0e1c1c6805d08061bc434e86a30de61acc35b80ad1b9640342168e170256370c6e28dc9085234cc180839b019603741859083000102b635a86b30d6e3c0464a81cd2cba32e2050c0e5224d017620180a1016202b406b8439055a027416980e5009f1ad435981db1712013c6a98133025a0172056c0b1016602e405880a10d6a1acc07281db171235dc05f80b7015a1acc55691b70ea502fe34e8160817302c405086b3143602cc07295fb2562488cb578aac8167039404140b18d6e010a056c6f30612013c153894b06b2064c1c840a1815a028437890f124da118a056c6b700861bc435a869d0d461bcc35980ad01ca0ab463581db0af62e24ab3898d02c2279433e870521ee35cc08c8e591a5635a416d814a815b02b406a90f10de211a2056cd1514361a7405d828105061c0a050c0b7014e138a039cd611b2e37646be80c704ee01ca027c6b50d66076c027409d81ca024635983110d6a1adc0ed8d71011b010c5c4408b81ae0682041c6b50d663602039c1a5040a4b24928405d9a5614046864045808a001c02e4045810601740148a7700e60112041c05d00460ecc0218a7680e701dc02e406d9506010c55785dd05fa010489a8aab0f1e2a3c2a7805c8087010c0398083008a0bf404586e3221a01b2045c04300e61774041804501e621bc3cf82fd008220c432d8b671422073436b82cb14a60ac41b38003067e33aa039c08300e6006602286cd0052008c00880192ace4dcc1b78bba80e7020c02280f310da21bc02182fd14fe2a9c55286e30b921aec4188ca10116000c52780731515022e54a84a313860634527408380ee004c04186cd0116)))) (q (q (ReplayFast.packedGroup 6 0x7440628efd07760324065837d02ca03ec21e82cd056e07d2065c0c9018a0054079886f106e02b4022951f148d0326062801501e621bc08d88371dfa0eec060879f236603ec1be8042818f031c062c0c5002a03cc437879f14a644348d840c7802a03cc889886e818303140568045002a03cc437879f10da003425f80c72362032406580c10bca5332065c0c9002a03cc43780c7018a044c54740c9802a03cc437879f018e46c40e6800d018a21b437680c9018213044c88a8c8193171450840c7818e07344ff40c7802a046c079886f018a20dc7368a52818b02b42ee84a4802719bc01781f28013004c00440c18d7a4222004c0431896177400440bf82ea23945ed40bd89ae271a05cc52b075a031ca478789035e02f489e90d704e6011497d8eef0cf6030405f86c70336120476380b9018a23ac49d40c7a5f618e40d780bf017a44f406091292a3616342c5804519c20eb40cd92cd11f23b1c24089fb018b38fc21084131cd2086c81d40c1817a4bec08b83a7253e546a05ed2fb0c72209405e40bf835e001c0ed40bd9a3210cc02240b98b1a099200dc01d0036007c01382c70976013a059c839150102c60af815d1da1005e3638a8d0216005a056c02f0085005e89a8044800b001400b40a1800a44b204ec005045d026e0028324813300141d84091800a0b02047c0050bc102360028abe81070014047407b800a2fc203cc005084d01d6002839e80e700144d04071800a38aa035c00523b101a6002905680cf00149504063800a4b0a02fc00522a5017600290c280b700141d54059800a06d2027c0050d6100ae2918059005615cc1ea852309be1aac7a08105020659f43378274808f001437b4039800a31b2017c3d50a4615cc70a402b857e5452013c01d003e176a006c039018600ac017804719922c3cb1b852b004e0acc66281eb0d8601a43638ce12c4a100c314806b07fe2ddc00683c307da55fc66390030b92185c421884910c21c84171404782122a6c017c043005e005401c851f046d00be01c80c3007200bc4ec8ce6807b001499f40398072001c54a8109007100ae0158a5c80732a6c01c803d00ee00e40158047009e292c0058028809f00e401eca4b0056002201cc03903862a6c8d887a710f20c4c01580f3008e01ec0174039856a00ac01e91b10f4e21e454d80f3008e00bc3af8ffd007201c201eca9b1c6a010c01ccffd03de451cac44037800a54d2017c015152900ae0098a9b000e042454a4027800e2f72006c007194d002602180090d9642141b3937306ca5a1ca3286750006339c2c940098012005451d400985a6011cb28804305a6011c3668c8106f203ec31d80050ae61bdcb2889db12824fdc355960320a1001600680050d021bfc01b86f10d4200ac013855d001a0014340848f001200bc35186f30d660e4c3a585930302075c1888db11b8200040488d58806f1bc4013800d000a1a0424781770cee230c2344027801a0014340848f00f200dc33b86ff0b2202ec01c88c3000a00ac01780270d6602e40cc83111b9236c46e08d490002371467a826d02ce081c2398ab6807300140048681001a1bfc03c848f006e164433b80bb005e009c34e86a30de61acc06c839308ba10ccaf883111b8636c46e0888d1ab200f41ba829e806f10f400680050d02123c33086850c3a00ac01786b50d461bcc35986b700864fdc37f8459066a0864969808304ba2c7c5918b89109d00ae00680050d3a01d40be802b090e15549fb94dd080d00ae53a803700561bc4027802f01060eec01b8213000a1adc30e86810cc2016c021803880b700149fb404fa3c611a201cc6b50d662c8c6b28b1e806f1a7c0068659006e1bfc0be80390de61a8c19980050de60974017808302821ad435986b7008603c201cc6f30d460ccc37886b50d42420475b8158806f0014340402f804e002420180050de61a04146903f27ea09740178d7b1ade35dc9ea8d6d1ae211cc13482ef05d634ac6b9816b05ed00be35a86b30d6e0232015c0050d09009e00480050d0a10ac2168db30d02009c006848b08061ad435986b72d620464878802b0432017404180630e5a1fec0178f01000a36cc004840300ba020c031872d0ff61a0437885950b7e061c01b803910fa378201cc009080600146d9808300c61cb43fd872322fa1a1430e86b50d66016c7108d951af634f41358ec31b8e040401c82312cc22e2201bcd3b1b26102404c8dd4805f00242018df71c4237d2013c00d0916002420180050d6a1acc35b81810d0a1a0421696b102320864015802f0106048416980270dfe3c0405c8072804f027404c80b8801300dc0048045082610846f44009806e0114004802708365ada013c067008900260048deb0d6e1acc29780050d0236d435b86b50de2144c022800d0b66017c6f383a908ba549c06c804f115a082c013405f801a16cc6ae85951bd200143408db5019211c486e87f106aa1bfc6e940098d6a1adc3788513008a003400284111bee017c2d9868101362b546f98031073211e405080091af5028635a82188013357c0028db91b660034105895900121c8c3958dd70f9e1e64456828f0886373c328863d045636a204dcd5f000a36e400686b50d6e0ea422e952701b235ec456875b1bad017e35b80450822224c6fb40398192017a006c039001a001434280a11b66) (q (ReplayFast.packedGroup 6 0x4b3cabd848b0b0a4ef4762806b138e2f14753403580321b1c4918063208a1b6431c804b000e00d433780050cf603a41cb893d08d2118c042807180d60f9a031c8a70031018688b804e80bf017c2d04059904a3f2a025c56d00b2012c0ec80190d8e33dc003923300c61a0433b8ce103b601ec14a80a300c2230c042830f134a1bfc038855880c3018c34080190d8e15b4919807b052a028c34290450db20184705800703b211b4476807d00e2156437f80a480fb028ca2c80fe80f701641a180a080c715b491980190d8e33dc20280630cf600d43b24063803215b436380a100b21b74031834280c354e400c4059803215b4a6d86c70096076467b800724660174670867700f61a1403080bb0eba021c234846d04be33e4840805912f101862b694db0d8e2b8436f817b1e9e1644646855900c2097c04489a480f719842b6923301421b1c67b8007002a03b4463867b04b2095436f859108d20bf421e806528aa01b2032ca0d0abe2a72030cfc70311017600c93230d020a8c3b2405580a23462025c1d900321b1c03d84b103c6177c00e84b7000e15b4050824b04a64b44025404d9cee349c79d402f839e46c43d1879d10a21ec415a82fa803340fc00c804d00430c4408980008033042400a8019004219bc0ed810700aa1a9401f8653005e43a4590863b1f923e443088fd280ab50143378f3b2642060c9fb8281275a019401a4019821202442e48055005e014c5908115020e0404a1a801880ab04242e4801505fa010402a80cf042a032202ac04101ce04242e481c90cba015406c821f11ba19844f9405582121b0c58083e90f461e7408a88470f520204895861d068a50f4abe4019803246c40674019aa0646c406c4015802a02e406181150032015408486230191015600a80b90032032c02e88ab0ae2030c08a80610122171417380550d0a19f43308675021212bc18a86c110860354309893b07da163420680451812010202ac2e7001a005405c80190196018402a85030122030c08a807d018a0eec77e883d100e3a9428f80e2818b031445585710186436c06a87112c4a103420340c585ce0184294805480fb0b9c0308055002a02e406181150122171426586811086198408486c10c260fb4022842f25aa041c6374019803202e40618115039e0174455857100c20244173807d008258942068315080e035434280c50c3a368203ec2e700c2147c02a40198172030c08a81cf00ba22ac173806100aa005404886cb1d06273cb1280bb062a021406a86850d0218743308da5109e0ac421e92d5003201f4033407580ea1c0a00ac0b90a6a1d1c00a8b45018301043824061818219bc061802f0cfa1c44a0280b900c10306a0280b900820186b12806080ab1e243a385b8806f534c060803700670cfc005943b0006420410c81b1057e00cc0448054806f0304048800b022a196c19f804d00060034372803701a6097414882fd068a433c06840c181c20cfc06080d3006e251c19f8e0f000633fc0e383388183034c0608115070a002a060c0450006003401b80c70122042431085c301ca030407081c30be220f44038511022d03961e080c0818f00dc31e80c681a7088401b80910016045400180fd0426034c30e85830cf9034e110800b06ce042a063c003001a03f404886e30016534c08a865b10ca200c08b81150a220302056d0cf018d00560ba8015015a013401b808a815b00541558175009a4eb436580ad0186124cb1281150122231c37580d7017f387c07240ad809a05d4045801481571ecc3cf91b10fc24a42049c2fd012500563428023022a01340ba80ab015a1a1430e801527ee0db434080910342322433086ff01a602fc12f903304260efc23640bf838645ec42782612c8210f44598314803f007400f8963126902b61b886770d0102ae00a8175009a0cfca1c89eb0342322406980bf04c242440e182130122002c08a85c50cb61b8c05594ef0e8a18748da40aba9a60bf200ac04d02ea02b434093f70df602ac00a40ad815600f2026c04d05520094a6b404d809a1864048409390c625cc31180ce809b009408a834105521a14340861d0cc201349cd8119023d013685682a90d0200bc8eb893d1316013414480930082254a026c025022a0d0415486850c3a475c49e828502a61e8c6d782610386013410c85c7061202b208cc21303b90026004967e822f0024551411580122aa203fc00900fd044e00481e48223002421a410f801206f207bc00901ed042e004823282130024556410780122e22082c00912d9040e0048770820300242bd40fd80124422079c00913a103c6004898681df00245ec40eb8012284a073c00914550396004891c81c700245b440df80122e1206ec009125d036e0048be681b300245d040d7801225ea068c00914cd033e0048ade819700245b940c980122b02063c00915d503160048a4081830024542409180122aba021c6cb06ce4dcc1b282bd067e51c4005803d13d21334048815480270024014857a80130024366804300ee004a056d50903bd0066608842f25a90056b1282e7008e22ac18a8343010e101a004c01900120052024cf7d040602ea004c00900861b34545802f008a2a9431d934b00910056553800980860054a698008802b02b4022801501e621bc426879f106e046c00482310182031c37683bd0be6) (ReplayFast.packedGroup 6 0x84c00f834306ce53248de8365000600ea00fc013001618e40048029003a011c33d86cb067a00bc2c4401d80260024014800b0c3a158400e86390122006e00d8114803b002c00480290c761b2c00e86d903b633040228f03136d0076004802900160066365913b0c75005e741800b0db20a72009c00900523a0c365800b0c3a19bc84287611e7608b41a180470ac2116c2a4800d002618e402289ef00a9004e3728109022a041c2e194ef0cbe039a004c009002e006402380131e76501433793f7069a092c24392b48033002400b8761210a004c79d932103060d14a02866f0016008c30e80150dea15840ec93f71f5e43e42c982910116113401686570b82084c12684670776006431c842f022a300407d8447022100661dd800d0dca01142748019003a292452783d1148d007615a92910f6a215c3608a8b049e281a00cca5114c602ac9424017801200543bd800480271b2c02b80048013002c011861d00121b2c363810a801300240028019007a0cfc0058023002a000c7d780130e061c041b58037007618e4340803306d633042c99553002e43ec1268467178a019c0138078802f0cfc195802504c602241dc40138016008c0048005067e3ebc0018019007a198433d803304ba3b3c08f821308c2022422f805907720ac46608639009900260098017001233dc0058023022a010c00e856d00161874018834d010e1984236853b08d1002600a8017002603f40058023022a187400440178092010c9ab800b0c72008c289804b19ee005c0188e0b069a021c00f87730276019a025c00b26ae18e4011851324fa0c34741808d023a012c04382590b09012e234955306290126021830d21ae4d5c00586391982011474180230dea028404e8051004b1bd4230928b04c5004e0058023002a0244553935700d9004600a859280171a14b288013001a002c00282910092001c0148011004a559c084809105564dcc2e483451efa03c406b80f306ee129c36089c30f890126b28800b000a1b2c00a80132a3a045404880fd1f1e002600494f28027002c00286cb19ee004c2b5941f0062028c342887f055600e2018c6cb19ee3a0c024402f8122045406e802f01ad007644f80d7012202fc08a40138016001436596511d061a14b4c804b0b22058406a8013011e33e42a384688027002c002801d2ca2005401480310212040c0098115020e024a018c00b000a1b2cb28868505220074014830d0061012e00580050d9633dc342969901da00740149651002a25dc9b9804f05d6012a027c1db0dba03dc08388d280971a1400580050d9633dcb4c801d005203b4b288291002a0bf4018830d0016001401481db26e60d1400a89770206004c07b855f015900c60ed86dd1f720e3c048810711ba032200ec68500160014b4c801785561b2c67b8f7d0406231a005c01d007a006433e86850cea231c1b5800b0ad61644060400b803a0cfc7d7801d003219f433a8685118e012c281800d0dca00540c6836b05561984b28800b067e010402c8031056215d40ea833704260134b2c804509d2005c027806d154d013ea4f8a0f154a18bc70e40179516281c00b8a34803b007400a803f1d52005400e803f00a6559c1ff8fcb0006007436380150776042401f8053022a0114310965101221b8c08080fd2821012e33a805c803b0054b2880612b460074357805f0d0a013c025912722de476cab3867d0102076c16282b11f960eec0018155062a3ebc70686ff00ca3c0ca45806c809f1a14b2883571ab6545c156966303a9012e010965918bd007604c95a32ca2007461b8f9d0d0a476c0408fcb00b60afc2ed804f065e012a02cc0311cb224ea018c7010e0a0dac49d401d80620074ad1806103fe0204031951700d20c4436d8525226a0f9c02c406983b61b747dc80ea80c7225438180630062007419980691219018e34295a32ca200c415f86f5067a476c2344061aca21b2c1b394c928ca0d9404d86f50d0a0184b438e830d960d9c037965129920d9405d80d500620afc23440618d960d9c03794651d060af40fd84ff060e04b402eccf105ca0112025c04700960ce42a6803a809b024400686e50212045403f83a1020a528ca9f404b86d602d4706817d247d00ee0aa90c101ea018200dc10729e50066a02800b067e50ea002c03b00321b1c003804b000a013400d953900e2016201dc0190d8e012c0038005009a006c31c8045104a01c402a4035940a2844506823f1415001601a804b00321b1c00a8005139a2b844f8875c800b006439f80190a4a0064363804b002a013402e958f1e9e056c054946321f244a400286610a42209401a800d000e1b6c3bc867b007601ec482403b8c3a01141dd806b07ee05e41a784dd017a26642cc8073034608c44f0848100762842026c0350096006436380150099017600c86c700c61b6c01a87791d721484003805d096a12cc8fe807b017a05e203dc5e90ae611aca42846d06862d441fa825328e50176031890500960064363803500c63a3436d87790c3a14844128045001a001c1dd83f723fa05e404185e9068608c403d805d069e278424184810cc202c450881a50077378c01d91f30e461c943b581d31ed2359421f847e80f700d400c82a30cf61d92031c525003100d600c90450a4a006436390451246001c03186390db2011401a80a7016e))) (q (ReplayFast.packedGroup 4 0x82007c0090016187400a800f238e1c14a318011007d003e007801d0012002c00c8639104a1b640ed804500373c0c4f04019802e004c188400f8032003400980050012005400780770cde4c840dd832d037e44a435386a5007e1bd411381090ca6078421e84870b26060400d802b0089006e08a85c3003e1f5c06d84b901dd003e004800b0c3a0054007803f0d8e0046029801a801f006400980050e0641dc0088f4f02ee00940078023013e04da007c00b0cf600240038639104a076c7818f3f1f5a3ecc7cf8fb1019a11cc00740258012014c39f80238012002c30e80150037024407e801a803f045408781cf0566037c40c80ca802301bc0084019803e00640be80972966005c00a90f92305007e00a866f26421a940574019803a05f401d86f90031007600b8013000e0c4200cc013002e44a41884017802a004c00290550012356c1ab833d00063ebc02080752a2d004e004800b0052007c011867b00260d7431d9045061e04ac00b401380160074023801f001200a41a1863b29920af41b3800b003e004c00480291d061b2c00c86d909fe02544f4808e80470074004946521420d9c01c401f801200a400586390212045400f946521420d1407380d1048e03aa00fc00b001200a431c8107022a004c048801d0d9618743308047106a) (q (ReplayFast.packedGroup 3 0x5400880070032003400480130022001c005800f0db2338400081db002e20b2007c015001618740048011000e0064007800d801a1b9475d8abd021a2c72007c0110d8e004c00c800b0c720114004800703b63384002800f06d63304546801701f202cc1fb8120802f002c00886c7001e005c00480150cf63e0c9d540198016004431c86c7198200440038013003219bc005867b0c7201140048ce1001a187400a801b0db214940ed95c50069006e008800b0c720114004800703b6006a00cc011000e002478180110d8e002c31c8cc10022002c31c8009000e076c0098ce122ca1b644f080448023003c00980170516) (ReplayFast.packedGroup 0 0x13000a000c004800b0c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38143 : (runProg 6 (evenMask 217) (s38143,get4 s38143 0) p38143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6439 := (m.poolC false [18, 46] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h4 h14 h26 h28 h30 h64 h68 h76 h78 h84 h90 h102 h104 h107 h115 h120 h127 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38143 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,(R Z7613 u104 104),(R u1 Z4 1)⟩,⟨(R Z969 u115 115),(R (R (R Z4908 u14 14) u78 78) u84 84),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1817 u107 107) u115 115),Z5524,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R Z2608 u118 118),Z6885,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R Z270 u38 38),Z3874,Z7799,(R Z270 u38 38)⟩,⟨(R u71 Z1163 71),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1996 7),(R Z5700 u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7062,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z4154 u84 84) u107 107),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1390,(R Z5153 u84 84),Z1390,Z1390⟩,⟨Z2213,Z6090,Z2213,Z2213⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7255 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4434 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1634,(R Z5293 u115 115),Z1634,Z1634⟩,⟨Z2423,Z6394,Z2423,Z2423⟩,⟨Z3521,Z7486,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,Z7671,(R u65 Z25 65)⟩,⟨Z1058,(R (R Z4929 u14 14) u78 78),Z1058,Z1058⟩,⟨(R u4 Z1836 4),Z5570,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2669,Z6904,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4054 u14 14) u78 78),(R Z7843 u104 104),(R u71 Z319 71)⟩,⟨Z1210,(R (R Z5038 u14 14) u78 78),Z1210,Z1210⟩,⟨(R u57 Z2086 57),(R Z5779 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2952 121),Z7112,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4199,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1475,(R (R Z5185 u84 84) u115 115),Z1475,Z1475⟩,⟨Z2282,Z6158,Z2282,Z2282⟩,⟨Z3339,(R Z7322 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z808 u78 78),Z4506,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u1 Z1669 1),Z5429,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2465,(R Z6454 u28 28),Z2465,Z2465⟩,⟨Z3566,Z7513,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,Z7716,(R u1 Z41 1)⟩,⟨(R Z1097 u30 30),(R (R Z4964 u14 14) u78 78),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1893 u38 38),(R Z5617 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2740,Z6957,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4084 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5071 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,Z5819,Z2141,Z2141⟩,⟨(R u57 Z3032 57),(R Z7158 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,Z4342,Z599,Z599⟩,⟨(R u126 Z1541 126),(R Z5230 u115 115),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2319,Z6222,Z2319,Z2319⟩,⟨Z3386,Z7404,Z3386,Z3386⟩⟩,⟨⟨Z859,Z4584,Z859,Z859⟩,⟨Z1726,(R Z5464 u107 107),Z1726,Z1726⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,⟨Z3612,(R Z7541 u104 104),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3835,(R Z7753 u28 28),(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨(R Z1126 u118 118),(R (R Z4985 u14 14) u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u102 Z1968 102),Z5666,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2825,Z6990,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4107 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),(R Z5115 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2185,Z5883,Z2185,Z2185⟩,⟨(R Z3123 u128 128),Z7203,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4391,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1589 127),Z5269,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2348,Z6334,Z2348,Z2348⟩,⟨Z3449,(R Z7446 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R Z915 u90 90),Z4650,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1756 102),Z5488,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2564,(R Z6610 u104 104),Z2564,Z2564⟩,⟨Z3651,Z7586,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3715,Z7619,(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1821,(R Z5542 u107 107),Z1821,Z1821⟩,⟨Z2619,Z6889,Z2619,Z2619⟩⟩,⟨⟨(R u102 Z292 102),Z3878,Z7813,(R u102 Z292 102)⟩,⟨(R u71 Z1171 71),(R (R (R Z5022 u14 14) u78 78) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2019 71),(R (R Z5756 u107 107) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z7082,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4162 u84 84),Z493,Z493⟩,⟨(R u76 Z1426 76),(R (R (R Z5160 u84 84) u107 107) u115 115),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2245,Z6106,Z2245,Z2245⟩,⟨Z3317,(R Z7283 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z768,Z4474,Z768,Z768⟩,⟨Z1643,Z5301,Z1643,Z1643⟩,⟨Z2431,(R Z6410 u28 28),Z2431,Z2431⟩,⟨Z3527,Z7494,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,Z7683,(R u65 Z29 65)⟩,⟨Z1070,(R (R Z4933 u14 14) u78 78),Z1070,Z1070⟩,⟨Z1846,Z5582,Z1846,Z1846⟩,⟨Z2676,Z6919,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4063 u14 14) u78 78),Z7849,(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R (R Z5045 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2097 57),(R (R Z5791 u107 107) u115 115),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2957 121),(R (R Z7132 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z578 76),Z4226,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1481,Z5210,Z1481,Z1481⟩,⟨(R u76 Z2286 76),Z6174,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3355,Z7332,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z823 1),(R Z4556 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),Z5435,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2475 u64 64),(R Z6474 u104 104),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,Z7518,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3792,(R Z7734 u28 28),(R u1 Z45 1)⟩,⟨Z1103,(R (R (R Z4970 u14 14) u78 78) u107 107),Z1103,Z1103⟩,⟨(R u102 Z1898 102),(R Z5621 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2745,Z6962,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R Z4091 u14 14) u78 78),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u26 Z1296 26),(R (R Z5093 u84 84) u107 107),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2151,Z5826,Z2151,Z2151⟩,⟨(R u121 Z3048 121),(R Z7166 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z625,(R Z4350 u115 115),Z625,Z625⟩,⟨Z1558,Z5239,Z1558,Z1558⟩,⟨Z2323,(R Z6254 u28 28),Z2323,Z2323⟩,⟨Z3415,Z7412,Z3415,Z3415⟩⟩,⟨⟨(R u26 Z875 26),(R Z4598 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1739 102),(R Z5468 u115 115),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u57 Z2518 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,Z7550,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3841,(R (R Z7761 u28 28) u104 104),Z194⟩,⟨(R u7 Z1132 7),(R (R Z4992 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),(R Z5673 u107 107),(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7017 u104 104),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4116 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,(R Z5120 u84 84),Z1370,Z1370⟩,⟨Z2193,Z6034,Z2193,Z2193⟩,⟨(R u62 Z3181 62),Z7215,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4398,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u127 Z1594 127),Z5275,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2377 126),Z6350,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z7451 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z924,Z4659,Z924,Z924⟩,⟨Z1765,(R Z5494 u115 115),Z1765,Z1765⟩,⟨Z2576,(R Z6634 u104 104),Z2576,Z2576⟩,⟨Z3661,(R Z7591 u28 28),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R Z7625 u104 104),(R u1 Z16 1)⟩,⟨(R Z992 u28 28),(R (R (R Z4917 u14 14) u78 78) u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u4 Z1825 4),(R Z5553 u107 107),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2632,Z6893,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z305 7),(R Z3903 u84 84),(R Z7824 u104 104),(R u7 Z305 7)⟩,⟨Z1182,(R (R (R Z5027 u14 14) u78 78) u107 107),Z1182,Z1182⟩,⟨Z2035,Z5764,Z2035,Z2035⟩,⟨(R u57 Z2943 57),Z7091,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z4168 u84 84),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5167 u84 84) u115 115),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2253,Z6122,Z2253,Z2253⟩,⟨Z3322,(R Z7297 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z783 u12 12),Z4486,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1655 u128 128),Z5419,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u127 Z2443 127),Z6423,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3534,Z7499,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3763,(R Z7695 u28 28),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z4954 u14 14) u78 78),Z1076,Z1076⟩,⟨(R Z1865 u104 104),(R Z5593 u115 115),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2686,Z6932,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4068 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5058 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R (R Z5797 u107 107) u115 115),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7145,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 Z585 76),Z4315,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1490,Z5215,Z1490,Z1490⟩,⟨Z2295,Z6190,Z2295,Z2295⟩,⟨Z3373,(R Z7356 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),Z4564,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z5441,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2484,(R Z6494 u28 28),Z2484,Z2484⟩,⟨Z3589,(R Z7524 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3806,(R Z7741 u28 28),(R u65 Z69 65)⟩,⟨Z1108,(R (R (R Z4974 u14 14) u78 78) u115 115),Z1108,Z1108⟩,⟨(R u102 Z1903 102),Z5630,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2764,Z6973,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4096 u14 14) u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5098 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2161 u58 58),(R Z5838 u115 115),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7181,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z644,Z4376,Z644,Z644⟩,⟨Z1580,(R Z5249 u107 107),Z1580,Z1580⟩,⟨Z2332,Z6278,Z2332,Z2332⟩,⟨Z3425,(R Z7418 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u26 Z884 26),(R Z4616 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R u102 Z1744 102),(R Z5474 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2538 121),(R Z6566 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3632,Z7564,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R Z7766 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z4996 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1981 7),(R Z5678 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2854 120),(R Z7027 u104 104),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4134 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,(R Z5131 u84 84),Z1376,Z1376⟩,⟨Z2200,Z6050,Z2200,Z2200⟩,⟨(R u126 Z3205 126),(R Z7222 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4404 u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1600,(R Z5281 u107 107),Z1600,Z1600⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6362 u28 28),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3498,Z7470,Z3498,Z3498⟩⟩,⟨⟨(R Z940 u3 3),(R Z4674 u115 115),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1782,(R Z5501 u115 115),Z1782,Z1782⟩,⟨(R Z2584 u58 58),Z6650,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3689,(R Z7595 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7639,(R u65 Z20 65)⟩,⟨Z1046,(R (R Z4924 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1830,Z5560,Z1830,Z1830⟩,⟨Z2638,Z6897,Z2638,Z2638⟩⟩,⟨⟨(R u7 Z315 7),Z3947,Z7830,(R u7 Z315 7)⟩,⟨Z1194,(R (R Z5032 u14 14) u78 78),Z1194,Z1194⟩,⟨(R (R Z2054 u38 38) u56 56),Z5772,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z2947 57),Z7098,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4175 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1469 u30 30),(R Z5174 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2264 u12 12),Z6142,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3326,(R Z7315 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z801 76),(R Z4494 u115 115),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1659,Z5424,Z1659,Z1659⟩,⟨Z2458,Z6438,Z2458,Z2458⟩,⟨Z3550,Z7506,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3778,Z7708,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1083,(R (R Z4959 u14 14) u78 78),Z1083,Z1083⟩,⟨(R (R Z1869 u68 68) u104 104),Z5611,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u120 Z2709 120),Z6947,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4075 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R (R Z5064 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),(R Z5805 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3018,Z7154,Z3018,Z3018⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4324,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R Z1498 u125 125),Z5220,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2310,Z6206,Z2310,Z2310⟩,⟨Z3380,Z7395,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),(R Z4570 u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,Z5447,Z1706,Z1706⟩,⟨(R Z2503 u128 128),(R Z6514 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3595,(R Z7529 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R (R Z7749 u28 28) u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R (R Z4981 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1923,(R Z5643 u115 115),Z1923,Z1923⟩,⟨(R (R Z2770 u118 118) u125 125),Z6978,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4102 u14 14) u78 78) u115 115),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1355,(R (R Z5106 u84 84) u107 107),Z1355,Z1355⟩,⟨Z2173,Z5848,Z2173,Z2173⟩,⟨Z3117,Z7195,Z3117,Z3117⟩⟩,⟨⟨Z651,(R Z4386 u107 107),Z651,Z651⟩,⟨Z1584,(R Z5253 u115 115),Z1584,Z1584⟩,⟨(R Z2344 u125 125),(R Z6310 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3441,Z7428,Z3441,Z3441⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4628,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1751 102),(R Z5479 u107 107),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u121 Z2551 121),Z6586,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,Z7576,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,Z7780,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5012 u14 14) u78 78) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2865 127),Z7040,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z436,(R Z4142 u84 84),Z436,Z436⟩,⟨Z1385,(R Z5149 u84 84),Z1385,Z1385⟩,⟨Z2208,Z6070,Z2208,Z2208⟩,⟨(R u127 Z3254 127),Z7236,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4414,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5287 u115 115),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6378,Z2403,Z2403⟩,⟨Z3506,(R Z7479 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z964 u84 84),(R Z4702 u115 115),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1791 u3 3),(R Z5516 u115 115),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2590,(R Z6678 u104 104),Z2590,Z2590⟩,⟨Z3694,Z7603,Z3694,Z3694⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7614,(R u1 Z5 1)⟩,⟨Z971,(R (R (R Z4909 u14 14) u78 78) u84 84),Z971,Z971⟩,⟨Z1818,(R Z5527 u115 115),Z1818,Z1818⟩,⟨(R Z2611 u118 118),Z6886,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3875,Z7801,(R (R Z272 u14 14) u38 38)⟩,⟨(R u71 Z1165 71),(R (R Z5017 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1997 7),Z5703,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7063 u104 104),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4155 u84 84) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1391,(R Z5155 u84 84),Z1391,Z1391⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7273 u104 104),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4442,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1637,Z5294,Z1637,Z1637⟩,⟨(R Z2426 u63 63),Z6398,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3522,Z7489,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,Z7672,(R u65 Z26 65)⟩,⟨Z1060,(R (R Z4930 u14 14) u78 78),Z1060,Z1060⟩,⟨(R u4 Z1837 4),Z5573,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2670,Z6905,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4055 u14 14) u78 78),(R Z7844 u104 104),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R (R Z5040 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),(R Z5781 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2953 121),Z7121,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4200,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1476,(R Z5188 u84 84),Z1476,Z1476⟩,⟨(R u76 Z2283 76),Z6162,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3351,Z7325,Z3351,Z3351⟩⟩,⟨⟨Z811,Z4508,Z811,Z811⟩,⟨(R u1 Z1672 1),Z5431,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2467,Z6462,Z2467,Z2467⟩,⟨Z3568,Z7514,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,(R Z7723 u104 104),(R u1 Z42 1)⟩,⟨(R Z1098 u30 30),(R (R Z4966 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1894 u38 38),(R Z5618 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2741,Z6958,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4086 u14 14) u78 78) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),(R Z5088 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2143,Z5821,Z2143,Z2143⟩,⟨(R u57 Z3033 57),(R Z7163 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4343,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5233,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2320,Z6226,Z2320,Z2320⟩,⟨Z3388,Z7407,Z3388,Z3388⟩⟩,⟨⟨Z864,(R Z4594 u107 107),Z864,Z864⟩,⟨(R Z1734 u38 38),Z5465,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 Z2509 57),(R Z6538 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7547 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3837,(R Z7758 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1127 u118 118),(R (R (R Z4986 u14 14) u78 78) u115 115),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5667 u115 115),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2837,(R Z6994 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4108 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),(R Z5117 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2186,(R Z5915 u28 28),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7204,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z714 7),Z4392,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1590,Z5271,Z1590,Z1590⟩,⟨(R u62 Z2351 62),Z6338,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,(R Z7447 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4651,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u102 Z1757 102),(R Z5489 u115 115),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2566,Z6614,Z2566,Z2566⟩,⟨Z3653,(R Z7588 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7621,(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5545,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2620,Z6890,Z2620,Z2620⟩⟩,⟨⟨(R Z294 u78 78),Z3879,(R Z7818 u104 104),(R Z294 u78 78)⟩,⟨(R u71 Z1172 71),(R (R (R Z5023 u14 14) u78 78) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2021 71),(R Z5757 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),Z7084,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z509,(R Z4163 u84 84),Z509,Z509⟩,⟨Z1427,(R (R Z5161 u84 84) u107 107),Z1427,Z1427⟩,⟨Z2247,Z6110,Z2247,Z2247⟩,⟨Z3318,(R Z7285 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z778,(R Z4478 u107 107),Z778,Z778⟩,⟨Z1646,(R Z5303 u115 115),Z1646,Z1646⟩,⟨(R u127 Z2435 127),(R Z6411 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3528,(R Z7496 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R Z7690 u28 28),(R u65 Z30 65)⟩,⟨Z1072,(R (R Z4935 u14 14) u78 78),Z1072,Z1072⟩,⟨Z1847,Z5588,Z1847,Z1847⟩,⟨Z2680,Z6920,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4064 u14 14) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5047 u14 14) u78 78) u115 115),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2099 57),(R Z5792 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2961 121),(R Z7133 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z579 76),Z4227,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1484,Z5212,Z1484,Z1484⟩,⟨(R u76 Z2287 76),Z6178,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,(R Z7333 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u1 Z825 1),Z4558,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),Z5436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2477 u64 64),Z6478,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3574,Z7520,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3801,(R Z7735 u28 28),(R u65 Z66 65)⟩,⟨Z1104,(R (R Z4971 u14 14) u78 78),Z1104,Z1104⟩,⟨(R u102 Z1899 102),(R Z5623 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2757,Z6969,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4092 u14 14) u78 78),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5094 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2154,(R Z5828 u115 115),Z2154,Z2154⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7168,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z637,Z4362,Z637,Z637⟩,⟨Z1559,(R Z5242 u115 115),Z1559,Z1559⟩,⟨Z2325,Z6258,Z2325,Z2325⟩,⟨Z3417,(R Z7413 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z877,(R Z4600 u107 107),Z877,Z877⟩,⟨Z1740,Z5469,Z1740,Z1740⟩,⟨(R u57 Z2522 57),(R Z6554 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3618,(R Z7557 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z4993 u14 14) u78 78) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5674 u107 107),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7018,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4124 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,(R Z5125 u84 84),Z1372,Z1372⟩,⟨Z2194,Z6038,Z2194,Z2194⟩,⟨(R u62 Z3182 62),Z7216,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4399,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u127 Z1595 127),(R Z5277 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2380 126),Z6351,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z7461,Z3489,Z3489⟩⟩,⟨⟨Z926,Z4666,Z926,Z926⟩,⟨Z1771,Z5495,Z1771,Z1771⟩,⟨Z2579,Z6638,Z2579,Z2579⟩,⟨Z3663,(R (R Z7592 u28 28) u104 104),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3725,Z7628,(R u1 Z17 1)⟩,⟨Z1023,(R (R (R Z4919 u14 14) u78 78) u84 84),Z1023,Z1023⟩,⟨(R u4 Z1827 4),(R (R Z5554 u107 107) u115 115),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,Z6894,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z308 7),Z3915,(R Z7825 u104 104),(R u7 Z308 7)⟩,⟨Z1183,(R (R Z5029 u14 14) u78 78),Z1183,Z1183⟩,⟨Z2048,Z5766,Z2048,Z2048⟩,⟨(R u57 Z2944 57),Z7093,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4170 u84 84) u115 115),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1447,(R Z5168 u84 84),Z1447,Z1447⟩,⟨Z2254,(R Z6130 u28 28),Z2254,Z2254⟩,⟨Z3323,Z7305,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z790 76),Z4488,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1656 u128 128),Z5421,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2449 u107 107),Z6426,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,Z7501,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7696 u28 28),(R u65 Z34 65)⟩,⟨Z1077,(R (R Z4956 u14 14) u78 78),Z1077,Z1077⟩,⟨(R (R Z1866 u68 68) u104 104),Z5594,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u120 Z2703 120),Z6934,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4070 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5059 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u121 Z2117 121),(R Z5798 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7147 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4316,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1495 u125 125),Z5216,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2300,(R Z6194 u28 28),Z2300,Z2300⟩,⟨Z3375,(R Z7378 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),Z4566,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),Z5444,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2487,Z6498,Z2487,Z2487⟩,⟨Z3591,(R (R Z7526 u28 28) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3809,(R (R Z7743 u28 28) u104 104),(R u65 Z70 65)⟩,⟨Z1110,(R (R Z4975 u14 14) u78 78),Z1110,Z1110⟩,⟨(R u102 Z1905 102),Z5632,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6975,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4098 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,(R Z5100 u84 84),Z1341,Z1341⟩,⟨(R Z2162 u58 58),Z5841,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7184,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u78 78),Z4382,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1581,Z5250,Z1581,Z1581⟩,⟨Z2334,Z6294,Z2334,Z2334⟩,⟨Z3427,Z7419,Z3427,Z3427⟩⟩,⟨⟨Z887,Z4623,Z887,Z887⟩,⟨Z1746,(R Z5475 u107 107),Z1746,Z1746⟩,⟨(R u121 Z2541 121),Z6574,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7566,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R Z7768 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4997 u14 14) u78 78) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1984 7),(R Z5682 u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 Z2855 120),(R Z7029 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4135 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,(R Z5132 u84 84),Z1377,Z1377⟩,⟨Z2202,Z6054,Z2202,Z2202⟩,⟨(R u126 Z3206 126),Z7224,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4406,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1606,(R Z5283 u107 107),Z1606,Z1606⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6366,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3501,Z7471,Z3501,Z3501⟩⟩,⟨⟨(R Z941 u3 3),(R Z4676 u115 115),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1787 u3 3),Z5504,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R Z2585 u58 58),(R Z6654 u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3690,(R Z7596 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7641,(R u65 Z21 65)⟩,⟨Z1049,(R (R Z4925 u14 14) u78 78),Z1049,Z1049⟩,⟨(R u4 Z1831 4),(R Z5561 u115 115),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6898,Z2639,Z2639⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4050 u14 14) u78 78) u84 84),(R Z7834 u104 104),(R u7 Z316 7)⟩,⟨Z1203,(R (R Z5034 u14 14) u78 78),Z1203,Z1203⟩,⟨(R Z2055 u56 56),(R Z5774 u115 115),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7100,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4182 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1470 u30 30),(R Z5176 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2279,Z6146,Z2279,Z2279⟩,⟨Z3328,Z7316,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z802 76),(R Z4496 u115 115),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1663 1),Z5425,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2459,Z6439,Z2459,Z2459⟩,⟨Z3551,Z7508,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3780,(R Z7713 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1088,(R (R Z4960 u14 14) u78 78),Z1088,Z1088⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5612 u115 115),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R Z2716 u84 84) u115 115),Z6950,(R (R Z2716 u84 84) u115 115),(R (R Z2716 u84 84) u115 115)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4076 u14 14) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1250 57),(R Z5065 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2131 u107 107),(R (R Z5807 u107 107) u115 115),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3020 57),Z7155,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4330,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R Z1499 u125 125),Z5223,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2313,Z6210,Z2313,Z2313⟩,⟨Z3382,Z7398,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),Z4574,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5449 u115 115),Z1712,Z1712⟩,⟨(R (R Z2504 u104 104) u128 128),Z6518,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R Z7750 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R (R (R Z4982 u14 14) u78 78) u107 107),Z1119,Z1119⟩,⟨(R u102 Z1955 102),Z5648,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u62 Z2777 62),Z6979,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z387,(R (R (R Z4103 u14 14) u78 78) u115 115),Z387,Z387⟩,⟨Z1358,(R Z5107 u84 84),Z1358,Z1358⟩,⟨Z2177,(R Z5855 u115 115),Z2177,Z2177⟩,⟨(R Z3118 u128 128),(R Z7197 u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z705,(R Z4387 u107 107),Z705,Z705⟩,⟨Z1585,Z5254,Z1585,Z1585⟩,⟨(R Z2345 u125 125),Z6314,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3443,Z7432,Z3443,Z3443⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4630 u115 115),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1752,Z5481,Z1752,Z1752⟩,⟨(R Z2556 u115 115),Z6590,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3645,(R Z7578 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,Z3866,(R Z7787 u104 104),Z247⟩,⟨(R u7 Z1149 7),(R (R Z5013 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z5694,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2911 120),Z7046,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z440,(R Z4144 u84 84),Z440,Z440⟩,⟨Z1386,(R Z5150 u84 84),Z1386,Z1386⟩,⟨Z2209,Z6074,Z2209,Z2209⟩,⟨(R u127 Z3255 127),Z7241,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4416,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5288,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2406,(R Z6382 u104 104),Z2406,Z2406⟩,⟨Z3512,(R Z7480 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R (R Z966 u84 84) u115 115),(R (R (R Z4904 u14 14) u78 78) u84 84),(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨(R Z1813 u107 107),Z5517,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2596,(R Z6682 u104 104),Z2596,Z2596⟩,⟨Z3696,Z7605,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7615,(R u1 Z6 1)⟩,⟨(R u4 Z973 4),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1819,Z5528,Z1819,Z1819⟩,⟨(R Z2612 u118 118),Z6887,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u102 Z286 102),Z3876,(R Z7808 u104 104),(R u102 Z286 102)⟩,⟨(R u71 Z1167 71),(R (R Z5019 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2016 71),(R Z5754 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z7075,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4158 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1392,(R (R Z5157 u84 84) u107 107),Z1392,Z1392⟩,⟨Z2243,Z6098,Z2243,Z2243⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7274,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z754,(R Z4450 u115 115),Z754,Z754⟩,⟨Z1638,Z5296,Z1638,Z1638⟩,⟨Z2429,Z6402,Z2429,Z2429⟩,⟨Z3524,Z7490,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R Z7673 u104 104),(R u65 Z27 65)⟩,⟨Z1064,(R (R Z4931 u14 14) u78 78),Z1064,Z1064⟩,⟨(R u4 Z1838 4),(R Z5577 u115 115),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2674,Z6915,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4056 u14 14) u78 78),(R Z7845 u104 104),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R (R (R Z5042 u14 14) u78 78) u115 115),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2093 57),Z5784,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2955 121),(R Z7123 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z575 76),Z4215,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1478,Z5208,Z1478,Z1478⟩,⟨(R u76 Z2284 76),Z6166,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3352,(R Z7327 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z814 1),(R Z4554 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z5433,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2469,Z6466,Z2469,Z2469⟩,⟨Z3569,Z7515,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R Z7724 u104 104),(R u1 Z43 1)⟩,⟨(R Z1101 u30 30),(R (R Z4967 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1895 u38 38),(R Z5619 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2743,Z6959,Z2743,Z2743⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4087 u14 14) u78 78) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),(R Z5089 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R Z5823 u115 115),Z2145,Z2145⟩,⟨(R u57 Z3034 57),(R Z7164 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4347,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1553,Z5237,Z1553,Z1553⟩,⟨Z2321,Z6230,Z2321,Z2321⟩,⟨Z3390,Z7409,Z3390,Z3390⟩⟩,⟨⟨(R u26 Z866 26),(R Z4595 u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1735 u38 38),Z5466,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2512 57),(R Z6542 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,Z7548,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3839,(R (R Z7759 u28 28) u104 104),(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨(R Z1128 u118 118),(R (R Z4987 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5668,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R Z2847 u56 56) u63 63),(R Z6997 u28 28),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4114 u14 14) u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1368,(R (R Z5118 u84 84) u107 107),Z1368,Z1368⟩,⟨Z2187,Z5939,Z2187,Z2187⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7205 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z716 7),Z4394,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1591,(R Z5272 u115 115),Z1591,Z1591⟩,⟨(R u62 Z2354 62),Z6342,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3470,(R (R Z7448 u28 28) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z917,(R Z4654 u115 115),Z917,Z917⟩,⟨Z1758,Z5490,Z1758,Z1758⟩,⟨Z2567,Z6622,Z2567,Z2567⟩,⟨Z3656,(R Z7589 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R Z7623 u104 104),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1823,(R Z5546 u115 115),Z1823,Z1823⟩,⟨Z2623,(R Z6891 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7820,(R u7 Z302 7)⟩,⟨(R u71 Z1174 71),(R (R (R (R Z5024 u14 14) u78 78) u107 107) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),(R Z5759 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z7088,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z512,(R Z4166 u84 84),Z512,Z512⟩,⟨(R u76 Z1430 76),(R (R Z5163 u84 84) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2248,Z6114,Z2248,Z2248⟩,⟨Z3319,Z7290,Z3319,Z3319⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z4482,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1649,Z5308,Z1649,Z1649⟩,⟨(R u127 Z2437 127),Z6414,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3530,Z7497,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R Z7691 u28 28),(R u65 Z31 65)⟩,⟨Z1073,(R (R Z4952 u14 14) u78 78),Z1073,Z1073⟩,⟨Z1852,(R Z5589 u107 107),Z1852,Z1852⟩,⟨Z2681,(R Z6922 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4066 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5049 u14 14) u78 78) u115 115),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u57 Z2100 57),(R Z5794 u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2962 121),Z7138,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z582 76),Z4231,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1485,(R Z5213 u107 107),Z1485,Z1485⟩,⟨(R u76 Z2288 76),Z6182,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3359,Z7337,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z827 1),Z4559,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),(R Z5438 u115 115),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2479 u64 64),Z6486,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3575,(R Z7522 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3803,(R Z7737 u28 28),(R u65 Z67 65)⟩,⟨Z1105,(R (R Z4972 u14 14) u78 78),Z1105,Z1105⟩,⟨(R u102 Z1900 102),Z5626,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2758,Z6971,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4094 u14 14) u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5095 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2157 u58 58),(R Z5830 u115 115),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3071,Z7175,Z3071,Z3071⟩⟩,⟨⟨Z638,Z4374,Z638,Z638⟩,⟨(R Z1577 u63 63),Z5245,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2328,Z6262,Z2328,Z2328⟩,⟨Z3422,Z7414,Z3422,Z3422⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4602 u107 107) u115 115),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1741,Z5471,Z1741,Z1741⟩,⟨(R u57 Z2524 57),(R Z6558 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3619,(R Z7559 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R Z7764 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z4994 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R Z5675 u107 107) u115 115),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R Z2851 u63 63),Z7019,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4130 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1373,(R Z5128 u84 84),Z1373,Z1373⟩,⟨Z2196,Z6042,Z2196,Z2196⟩,⟨(R u62 Z3191 62),(R Z7217 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4400,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u127 Z1597 127),(R Z5278 u107 107),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6354,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3491,(R Z7463 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z935,Z4667,Z935,Z935⟩,⟨Z1773,Z5497,Z1773,Z1773⟩,⟨(R Z2581 u58 58),Z6642,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3665,(R Z7593 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3729,Z7630,(R (R u1 Z18 1) u3 3)⟩,⟨Z1032,(R (R Z4922 u14 14) u78 78),Z1032,Z1032⟩,⟨(R u4 Z1828 4),(R Z5555 u107 107),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,Z6895,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),Z3927,Z7827,(R u7 Z309 7)⟩,⟨Z1187,(R (R Z5030 u14 14) u78 78),Z1187,Z1187⟩,⟨(R Z2052 u38 38),Z5768,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z2945 57),Z7096,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z4172 u84 84) u115 115),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1458,(R Z5170 u84 84),Z1458,Z1458⟩,⟨Z2256,Z6134,Z2256,Z2256⟩,⟨Z3324,Z7307,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z791 76),Z4490,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1657 u128 128),(R Z5422 u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2454,(R Z6430 u104 104),Z2454,Z2454⟩,⟨Z3546,Z7503,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3775,Z7701,Z35⟩,⟨Z1079,(R (R (R Z4957 u14 14) u78 78) u107 107),Z1079,Z1079⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5608 u107 107),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u120 Z2704 120),Z6939,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4071 u14 14) u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5060 u84 84),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u121 Z2119 121),(R Z5800 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7152,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u76 Z591 76),Z4318,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R Z1496 u125 125),(R Z5217 u115 115),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2302,Z6198,Z2302,Z2302⟩,⟨Z3376,(R Z7390 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z847 65),Z4567,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5445 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2493,Z6506,Z2493,Z2493⟩,⟨Z3593,(R Z7527 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7744 u28 28),(R u65 Z71 65)⟩,⟨Z1113,(R (R Z4977 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1911,(R Z5633 u115 115),Z1911,Z1911⟩,⟨(R (R Z2767 u118 118) u125 125),Z6976,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4099 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,(R Z5103 u84 84),Z1352,Z1352⟩,⟨Z2166,(R Z5843 u115 115),Z2166,Z2166⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7186,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4383,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1582,Z5251,Z1582,Z1582⟩,⟨Z2336,Z6298,Z2336,Z2336⟩,⟨Z3428,Z7420,Z3428,Z3428⟩⟩,⟨⟨Z897,Z4626,Z897,Z897⟩,⟨(R u102 Z1749 102),(R (R Z5476 u107 107) u115 115),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u121 Z2542 121),Z6578,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,(R Z7568 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R Z7777 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z4998 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1986 7),(R Z5688 u115 115),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7032,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4136 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1379,(R Z5136 u84 84),Z1379,Z1379⟩,⟨Z2204,(R Z6062 u28 28),Z2204,Z2204⟩,⟨(R u126 Z3209 126),Z7225,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4407,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1614,Z5285,Z1614,Z1614⟩,⟨Z2401,Z6370,Z2401,Z2401⟩,⟨Z3503,Z7472,Z3503,Z3503⟩⟩,⟨⟨(R Z942 u3 3),Z4678,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z1788 u3 3),(R Z5512 u107 107),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R Z2586 u58 58),Z6658,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3691,Z7598,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,Z7667,(R u65 Z22 65)⟩,⟨Z1051,(R (R Z4927 u14 14) u78 78),Z1051,Z1051⟩,⟨(R u4 Z1833 4),Z5562,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2666,Z6899,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4051 u14 14) u78 78) u84 84),(R Z7835 u104 104),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1205 u56 56),(R (R Z5036 u14 14) u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5775,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u121 Z2949 121),(R Z7102 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4184 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1472 u30 30),(R (R Z5178 u84 84) u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2280,(R Z6150 u104 104),Z2280,Z2280⟩,⟨Z3333,Z7318,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z803 76),Z4498,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1666 1),(R Z5426 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2461,Z6442,Z2461,Z2461⟩,⟨Z3563,Z7510,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3782,Z7714,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1089,(R (R (R Z4961 u14 14) u78 78) u115 115),Z1089,Z1089⟩,⟨Z1871,Z5613,Z1871,Z1871⟩,⟨Z2719,Z6953,Z2719,Z2719⟩⟩,⟨⟨Z334,(R (R Z4082 u14 14) u78 78),Z334,Z334⟩,⟨(R u121 Z1274 121),(R (R Z5068 u84 84) u115 115),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2136,(R (R Z5809 u107 107) u115 115),Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7156,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z4334 u107 107),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u126 Z1530 126),(R Z5226 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2316,(R Z6214 u104 104),Z2316,Z2316⟩,⟨Z3384,Z7400,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),Z4575,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,Z5450,Z1715,Z1715⟩,⟨(R (R Z2505 u104 104) u128 128),Z6522,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3609,Z7537,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,(R Z7751 u28 28),(R u4 Z157 4)⟩,⟨(R Z1124 u118 118),(R (R Z4983 u14 14) u78 78),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u102 Z1957 102),(R Z5663 u107 107),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u62 Z2781 62),Z6980,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4104 u14 14) u78 78) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1359,(R Z5109 u84 84),Z1359,Z1359⟩,⟨Z2180,Z5858,Z2180,Z2180⟩,⟨(R Z3119 u128 128),Z7200,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4388 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1586 127),Z5256,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2346 u125 125),Z6322,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3445,Z7437,Z3445,Z3445⟩⟩,⟨⟨(R Z913 u84 84),Z4635,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1754,Z5482,Z1754,Z1754⟩,⟨Z2560,Z6594,Z2560,Z2560⟩,⟨Z3647,Z7581,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3868,(R Z7789 u104 104),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R (R Z5014 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z7048 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4150 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1388,(R Z5151 u84 84),Z1388,Z1388⟩,⟨Z2210,(R Z6082 u104 104),Z2210,Z2210⟩,⟨(R u127 Z3256 127),(R Z7250 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4422,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2408,Z6386,Z2408,Z2408⟩,⟨Z3517,(R Z7481 u104 104),Z3517,Z3517⟩⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R (R (R Z4906 u14 14) u78 78) u84 84),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨(R (R Z1815 u107 107) u115 115),Z5522,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2602,Z6690,Z2602,Z2602⟩,⟨Z3703,(R Z7607 u104 104),Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3713,Z7616,(R u1 Z7 1)⟩,⟨(R u4 Z976 4),(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1820,Z5530,Z1820,Z1820⟩,⟨Z2616,Z6888,Z2616,Z2616⟩⟩,⟨⟨(R u102 Z289 102),Z3877,(R Z7810 u104 104),(R u102 Z289 102)⟩,⟨(R u71 Z1169 71),(R (R (R Z5021 u14 14) u78 78) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2018 71),(R Z5755 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2938 57),(R Z7077 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4159 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1393,(R (R Z5158 u84 84) u107 107),Z1393,Z1393⟩,⟨Z2244,Z6102,Z2244,Z2244⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7275,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z758,Z4464,Z758,Z758⟩,⟨Z1640,(R Z5298 u115 115),Z1640,Z1640⟩,⟨(R u127 Z2430 127),Z6406,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3525,(R Z7491 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,Z7674,(R u65 Z28 65)⟩,⟨Z1067,(R (R (R Z4932 u14 14) u78 78) u115 115),Z1067,Z1067⟩,⟨Z1839,(R Z5579 u115 115),Z1839,Z1839⟩,⟨Z2675,Z6918,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4062 u14 14) u78 78),(R Z7846 u104 104),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5043 u14 14) u78 78),Z1222,Z1222⟩,⟨(R u57 Z2095 57),(R Z5790 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4223,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1479,Z5209,Z1479,Z1479⟩,⟨Z2285,Z6170,Z2285,Z2285⟩,⟨Z3353,Z7330,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z817 1),(R Z4555 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),(R Z5434 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,Z6471,Z2472,Z2472⟩,⟨Z3570,(R Z7517 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,Z7728,(R u1 Z44 1)⟩,⟨(R Z1102 u30 30),(R (R Z4969 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1897,(R (R Z5620 u107 107) u115 115),Z1897,Z1897⟩,⟨Z2744,(R Z6961 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4090 u14 14) u78 78),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1282 u90 90),(R Z5092 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2149,Z5824,Z2149,Z2149⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7165 u104 104),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z624 u14 14),Z4348,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1554,(R Z5238 u107 107),Z1554,Z1554⟩,⟨Z2322,Z6238,Z2322,Z2322⟩,⟨Z3413,Z7411,Z3413,Z3413⟩⟩,⟨⟨(R u26 Z873 26),(R Z4596 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1737 u38 38),Z5467,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u57 Z2515 57),(R Z6546 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,Z7549,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3840,(R (R Z7760 u28 28) u104 104),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨Z1129,(R (R Z4989 u14 14) u78 78),Z1129,Z1129⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5670,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2848 u56 56),Z7007,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4115 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,(R Z5119 u84 84),Z1369,Z1369⟩,⟨Z2188,Z6030,Z2188,Z2188⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7213,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z719 7),Z4396,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u127 Z1592 127),Z5273,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 Z2360 62),Z6346,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3471,(R Z7449 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z922,Z4658,Z922,Z922⟩,⟨Z1762,Z5492,Z1762,Z1762⟩,⟨Z2570,Z6630,Z2570,Z2570⟩,⟨Z3658,(R Z7590 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R Z7624 u104 104),(R u1 Z15 1)⟩,⟨(R u4 Z989 4),(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1824,Z5549,Z1824,Z1824⟩,⟨Z2629,Z6892,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3899 u14 14) u78 78),(R Z7823 u104 104),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5025 u14 14) u78 78) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2023 71),Z5762,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2942 57),(R Z7090 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4167 u84 84),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u76 Z1439 76),(R Z5166 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2250,Z6118,Z2250,Z2250⟩,⟨Z3321,Z7295,Z3321,Z3321⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z4484,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨(R Z1654 u128 128),Z5418,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u127 Z2441 127),Z6422,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3531,Z7498,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3762,(R Z7693 u28 28),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z4953 u14 14) u78 78),Z1075,Z1075⟩,⟨Z1858,Z5591,Z1858,Z1858⟩,⟨Z2682,Z6930,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4067 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R Z5052 u14 14) u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2105,(R Z5796 u107 107),Z2105,Z2105⟩,⟨(R u121 Z2963 121),(R Z7140 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z584 76),Z4248,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1487,Z5214,Z1487,Z1487⟩,⟨(R Z2289 u107 107),Z6186,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,(R Z7355 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),Z4562,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z5439,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2480 u64 64),Z6490,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3579,(R Z7523 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3805,(R Z7739 u28 28),(R u65 Z68 65)⟩,⟨Z1107,(R (R Z4973 u14 14) u78 78),Z1107,Z1107⟩,⟨(R u102 Z1902 102),(R Z5627 u115 115),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2761,(R Z6972 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4095 u14 14) u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5096 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2159 u58 58),Z5833,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7176,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z641,Z4375,Z641,Z641⟩,⟨(R Z1579 u63 63),Z5248,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2330,(R Z6274 u104 104),Z2330,Z2330⟩,⟨Z3424,Z7416,Z3424,Z3424⟩⟩,⟨⟨(R u26 Z882 26),(R Z4614 u107 107),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u102 Z1743 102),(R Z5473 u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u57 Z2525 57),(R Z6562 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3620,Z7562,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R Z7765 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z4995 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z5676 u107 107),Z1977,Z1977⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7023,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4131 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R (R Z5129 u84 84) u107 107),Z1375,Z1375⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z7220,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4402 u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u127 Z1598 127),(R Z5279 u107 107),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2386 126),Z6358,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3495,(R Z7469 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z938 u3 3),Z4668,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1779,(R Z5499 u115 115),Z1779,Z1779⟩,⟨(R Z2582 u58 58),Z6646,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3670,(R Z7594 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R Z7633 u28 28),(R u65 Z19 65)⟩,⟨Z1044,(R (R Z4923 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1829,(R Z5557 u107 107),Z1829,Z1829⟩,⟨Z2637,(R Z6896 u104 104),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z314 7),(R Z3939 u107 107),Z7828,(R u7 Z314 7)⟩,⟨Z1193,(R (R (R Z5031 u14 14) u78 78) u115 115),Z1193,Z1193⟩,⟨(R (R Z2053 u38 38) u56 56),Z5770,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z519 u3 3),(R Z4174 u84 84),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1461,(R Z5172 u84 84),Z1461,Z1461⟩,⟨Z2259,Z6138,Z2259,Z2259⟩,⟨Z3325,Z7314,Z3325,Z3325⟩⟩,⟨⟨Z794,Z4492,Z794,Z794⟩,⟨(R Z1658 u128 128),Z5423,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2455,Z6434,Z2455,Z2455⟩,⟨Z3547,Z7505,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3776,Z7705,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1082,(R (R Z4958 u14 14) u78 78),Z1082,Z1082⟩,⟨(R Z1868 u68 68),Z5610,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2706,Z6946,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4074 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5061 u84 84),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 Z2126 121),(R (R Z5802 u107 107) u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7153 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4322,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1497 u125 125),Z5218,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2304,Z6202,Z2304,Z2304⟩,⟨Z3378,Z7393,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z849 65),Z4568,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z5446,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6510,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3594,(R Z7528 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R Z7747 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R (R Z4979 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1914,Z5636,Z1914,Z1914⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6977 u104 104),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4100 u14 14) u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1353,(R Z5105 u84 84),Z1353,Z1353⟩,⟨Z2171,(R Z5845 u115 115),Z2171,Z2171⟩,⟨Z3105,Z7189,Z3105,Z3105⟩⟩,⟨⟨(R Z649 u78 78),Z4384,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u127 Z1583 127),Z5252,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2342 u125 125),Z6302,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,Z7421,Z3430,Z3430⟩⟩,⟨⟨Z909,Z4627,Z909,Z909⟩,⟨(R u102 Z1750 102),(R Z5477 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u121 Z2550 121),(R Z6582 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,(R Z7573 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,Z7778,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5000 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1987 7),Z5689,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7034,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4140 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R (R Z5148 u84 84) u107 107),Z1384,Z1384⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7232,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4408,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5286,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z6374,Z2402,Z2402⟩,⟨Z3505,Z7477,Z3505,Z3505⟩⟩,⟨⟨(R Z943 u3 3),Z4686,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1790 u3 3),Z5513,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2589,(R Z6674 u104 104),Z2589,Z2589⟩,⟨Z3692,Z7601,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R Z7668 u104 104),(R u65 Z23 65)⟩,⟨Z1054,(R (R (R Z4928 u14 14) u78 78) u107 107),Z1054,Z1054⟩,⟨(R u4 Z1834 4),Z5564,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2668,Z6900,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4052 u14 14) u78 78) u84 84),Z7838,(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5037 u14 14) u78 78) u115 115),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,⟨(R u121 Z2951 121),Z7105,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z531,Z4195,Z531,Z531⟩,⟨Z1474,(R Z5181 u84 84),Z1474,Z1474⟩,⟨(R u76 Z2281 76),Z6154,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3337,Z7320,Z3337,Z3337⟩⟩,⟨⟨Z804,Z4500,Z804,Z804⟩,⟨(R u1 Z1668 1),Z5427,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2463,Z6446,Z2463,Z2463⟩,⟨Z3564,(R Z7512 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,Z7715,(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4962 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1885,Z5615,Z1885,Z1885⟩,⟨Z2735,Z6955,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z4083 u14 14) u78 78),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u121 Z1276 121),(R Z5069 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2140,(R Z5812 u107 107),Z2140,Z2140⟩,⟨(R u57 Z3022 57),Z7157,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4338,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u126 Z1535 126),Z5227,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2318,Z6218,Z2318,Z2318⟩,⟨Z3385,(R Z7401 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1720,Z5452,Z1720,Z1720⟩,⟨(R (R Z2506 u104 104) u128 128),Z6526,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3610,Z7539,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3833,(R Z7752 u28 28),(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨(R Z1125 u118 118),(R (R Z4984 u14 14) u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u102 Z1959 102),Z5665,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u62 Z2790 62),Z6988,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4106 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R Z5113 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2183,(R Z5864 u115 115),Z2183,Z2183⟩,⟨(R Z3120 u128 128),Z7202,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1588 127),(R Z5268 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2347 u125 125),(R Z6330 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3446,(R Z7439 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4644,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1755 102),Z5486,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2563,Z6602,Z2563,Z2563⟩,⟨Z3649,Z7584,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),Z3873,(R Z7798 u104 104),(R (R Z269 u14 14) u38 38)⟩,⟨(R u71 Z1161 71),(R (R Z5015 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1995 7),(R Z5698 u115 115),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7061,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4151 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1389,(R (R Z5152 u84 84) u115 115),Z1389,Z1389⟩,⟨Z2212,Z6086,Z2212,Z2212⟩,⟨(R u127 Z3257 127),(R (R Z7252 u28 28) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4430,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1633,Z5292,Z1633,Z1633⟩,⟨Z2412,Z6390,Z2412,Z2412⟩,⟨Z3519,Z7484,Z3519,Z3519⟩⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R (R (R Z4907 u14 14) u78 78) u84 84),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5523 u107 107),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R Z2607 u118 118),Z6884,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3707,Z7608,Z3707,Z3707⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38143 ok38143)
