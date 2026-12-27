import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s39714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391851) (lf 720660608143589402) (lf 90117)) (node (lf 53330676293661) (lf 1117012564825030684) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 136353132920908) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 16845176912) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 614411) (lf 1008900880973791243) (lf 999889283538534436) (lf 614411)) (node (lf 12416589991) (lf 136351925567546) (lf 12416589991) (lf 12416589991)) (node (lf 981897982156300482) (lf 1130491476527284232) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507124990128) (lf 747672309632122888) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 1144024264971190283) (lf 12348883014) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 102261695397942) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 137998776270870) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 7010456379322219577356) (lf 3219847) (lf 3219847))) (node (node (lf 101715631349897) (lf 136351522684952) (lf 101715631349897) (lf 101715631349897)) (node (lf 105015911276715) (lf 8855419042361449857082) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 1130500274902138922) (lf 15101305051) (lf 15101305051)) (node (lf 3326251) (lf 6272631656766815633428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1335431) (lf 3449251) (lf 7453340374375221149722) (lf 1335431)) (node (lf 1008894837687255184) (lf 116560313548844) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8412670172895966150788) (lf 139654621462654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 199018987479082) (lf 7453115184498247565320) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 774704907479523460) (lf 131953475846155) (lf 999890383050244134) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 1080973873812209736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 1130484879725854732) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130791) (lf 101164197134344) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136316053) (lf 131955623329803) (lf 104458973921342) (lf 117110136316053)) (node (lf 12953460911) (lf 136353132675126) (lf 12953460911) (lf 12953460911)) (node (lf 16577716441) (lf 1130514567479771162) (lf 16577716441) (lf 16577716441)) (node (lf 3244301) (lf 747674509326467084) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897477251082) (lf 8855337958876459368472) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 1144050657277231162) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321435) (lf 138000521101360) (lf 15101321435) (lf 15101321435)) (node (lf 3522875) (lf 81370840350740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 98966248153112) (lf 882806692772347936) (lf 9463472261)) (node (lf 15235113123) (lf 1116998272247398444) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 126459138883686) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833871) (lf 6124994647185017716744) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695879) (lf 1035930175722176523) (lf 8191264189316566958122) (lf 1695879)) (node (lf 26941055082509) (lf 139652205281406) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 137998105182220) (lf 7449747535) (lf 7449747535)) (node (lf 2105595) (lf 909801896486158344) (lf 2105595) (lf 2105595))) (node (node (lf 10268893331) (lf 136354475335776) (lf 972885277557702724) (lf 10268893331)) (node (lf 12148170899) (lf 131948912394294) (lf 12148170899) (lf 12148170899)) (node (lf 15101272265) (lf 137999447277600) (lf 15101272265) (lf 15101272265)) (node (lf 3227927) (lf 7453367388276404027404) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 136349643259928) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 1144039662563606592) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457315872) (lf 138001460543550) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 747680008495218710) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1237127) (lf 1143997876691730443) (lf 87966299504672) (lf 1237127)) (node (lf 125906229502117) (lf 1144008871808679980) (lf 125906229502117) (lf 125906229502117)) (node (lf 14497161352) (lf 16845586458) (lf 14497161352) (lf 14497161352)) (node (lf 1080995317645164718) (lf 7231817306008113594376) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456909) (lf 1080969471201902603) (lf 1071953475720249392) (lf 11879456909)) (node (lf 3288719399) (lf 126455917658214) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 111060607123476) (lf 62128917192781) (lf 62128917192781)) (node (lf 9445881521099734106302) (lf 6124985642184786214924) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88520954929301) (lf 1144046255204073483) (lf 118754235842630) (lf 88520954929301)) (node (lf 106115288703129) (lf 8486403096093294919738) (lf 106115288703129) (lf 106115288703129)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 7969669061156398088212) (lf 3178785) (lf 3178785))) (node (node (lf 990878240020267148) (lf 8043618171436002656284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027619828400288) (lf 1035937872572366920) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504023779) (lf 16844980294) (lf 15504023779) (lf 15504023779)) (node (lf 3473755) (lf 882787997316579350) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 155659) (lf 3539307) (lf 747682207518474266) (lf 155659)) (node (lf 87046200935750735069642768) (lf 9371954881531346681884) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713432342661) (lf 125358957035610) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407143526567) (lf 138003608305758) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81000833945388945089052676) (lf 105565196386315) (lf 8781415882289246978086) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 1008911881727639616) (lf 11879620745) (lf 11879620745)) (node (lf 119860459299010) (lf 1130500272620437512) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056439) (lf 7010528434717234380808) (lf 2056439) (lf 2056439))) (node (node (lf 1243006692703223812) (lf 112157300195339) (lf 122058139484240) (lf 1243006692703223812)) (node (lf 1450033) (lf 918839882200645686) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1130534358420930582) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293443) (lf 693631313797922828) (lf 3293443) (lf 3293443))) (node (node (lf 7969714099905612644488) (lf 136349642833944) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126004372998078634) (lf 125356808683578) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101305045) (lf 1130511270018580522) (lf 15101305045) (lf 15101305045)) (node (lf 3522861) (lf 7010528441314304147476) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597603) (lf 3359103) (lf 999883785980395546) (lf 1597603)) (node (lf 1335331) (lf 837764092583657516) (lf 1335331) (lf 1335331)) (node (lf 12027736546106405347334) (lf 136354744451162) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175177957) (lf 5534689829625983565832) (lf 16175177957) (lf 16175177957))) (node (node (lf 918828892453707908) (lf 102258474139659) (lf 792726997603581994) (lf 918828892453707908)) (node (lf 102816082665643) (lf 1008918478797406284) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793800333) (lf 87970325725196) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023655) (lf 1071957875511640072) (lf 2023655) (lf 2023655))) (node (node (lf 117110136283269) (lf 125358956036107) (lf 1071961172301365310) (lf 117110136283269)) (node (lf 11879686289) (lf 139652204838966) (lf 11879686289) (lf 11879686289)) (node (lf 135254830153938) (lf 137999044902938) (lf 135254830153938) (lf 135254830153938)) (node (lf 3162383) (lf 765688907835981836) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 8855355973274968883224) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117051) (lf 1117004870659440704) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202833862863) (lf 1130534360165761072) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 693636811356061718) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 918817895927611416) (lf 999900283084193824) (lf 10000375941)) (node (lf 11611185315) (lf 1117004869317263404) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 136355549839472) (lf 57730333745221) (lf 57730333745221)) (node (lf 110620845065368920025317422) (lf 7010438362724686807048) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 1080966172666970119) (lf 972878686393663536) (lf 1140957193)) (node (lf 95119232770189) (lf 1144034164200161370) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1130534357749841932) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 74773770584072) (lf 2105565) (lf 2105565))) (node (node (lf 13745439023113) (lf 131956697071627) (lf 999906875724660804) (lf 13745439023113)) (node (lf 101716973740181) (lf 1144046255204073526) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564270233) (lf 118757993938976) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 909804095912099852) (lf 3424537) (lf 3424537))) (node (node (lf 88521223397525) (lf 864790094971142172) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389089) (lf 1080969471202246720) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025212065) (lf 138001460625470) (lf 123710025212065) (lf 123710025212065)) (node (lf 3375437) (lf 792716002487304214) (lf 3375437) (lf 3375437)))) (node (node (node (lf 79791760533807327459983364) (lf 864776894657298439) (lf 999887084515360800) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 102266661453878) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 16845717546) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 693629116385280008) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 918844280247222283) (lf 104465953325118) (lf 1204243)) (node (lf 4228243499) (lf 139650057355370) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1130534358286712852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249067233) (lf 666609715362562060) (lf 17249067233) (lf 17249067233))) (node (node (lf 88520954929289) (lf 1116978479695626264) (lf 118754235842640) (lf 88520954929289)) (node (lf 136901614280857) (lf 8043699252721969889338) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558297154224209946) (lf 1130500274633703462) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178789) (lf 7231817312605183361044) (lf 3178789) (lf 3178789))) (node (node (lf 4228128799) (lf 1026926278626246684) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 136352864485448) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 138004682096710) (lf 15504007331) (lf 15504007331)) (node (lf 3277151) (lf 82470351978518) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3342703) (lf 765696604417376282) (lf 548883)) (node (lf 123705863938201) (lf 1117019161894895644) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377247941) (lf 15302557802) (lf 125908377247941) (lf 125908377247941)) (node (lf 130857387704486) (lf 5460866824533992112136) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 95117487743109) (lf 14228553863) (lf 101166210678822) (lf 95117487743109)) (node (lf 101166882275492) (lf 1080969475765698624) (lf 101166882275492) (lf 101166882275492)) (node (lf 44535388921869) (lf 1130514566271811592) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056419) (lf 765686708812726280) (lf 2056419) (lf 2056419))) (node (node (lf 99516339626131) (lf 1144026463994478603) (lf 118759604682840) (lf 99516339626131)) (node (lf 62125695672337) (lf 125357210992694) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330671253) (lf 93468823470106) (lf 121510330671253) (lf 121510330671253)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795))) (node (node (lf 7969822190145161560200) (lf 8043618169236979400728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224227823600260169882) (lf 8855473085556978401338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832803997) (lf 1130522265135022122) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 8781442893991406600212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 8781559990880253329434) (lf 1409359877)) (node (lf 11208532131) (lf 94565113970732) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1080983764853407834) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 6493920521460625080328) (lf 15906676909) (lf 15906676909))) (node (node (lf 647185) (lf 123151745204235) (lf 855777393057972266) (lf 647185)) (node (lf 95669055742114) (lf 136353133527116) (lf 95669055742114) (lf 95669055742114)) (node (lf 1062962225558880396) (lf 1130496974353940492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140754200477912) (lf 7969849198544423469064) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 7822230218758660702340) (lf 1080983764853276683) (lf 972881979022901310) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 136354475016246) (lf 132503030833297) (lf 132503030833297)) (node (lf 135254830153878) (lf 1130494776672829472) (lf 135254830153878) (lf 135254830153878)) (node (lf 3293455) (lf 882806691430170636) (lf 3293455) (lf 3293455))) (node (node (lf 119857237680274) (lf 1117012564556595224) (lf 119857237680274) (lf 119857237680274)) (node (lf 139650863194298) (lf 8265123235300205346880) (lf 139650863194298) (lf 139650863194298)) (node (lf 17114587343) (lf 1507408) (lf 17114587343) (lf 17114587343)) (node (lf 3473729) (lf 720658409120333846) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221666949) (lf 981868287690473483) (lf 7453340377673756033056) (lf 13221666949)) (node (lf 125906229436579) (lf 1117012565898772524) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852041) (lf 1117024664419172454) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192058063) (lf 7969669054559328321544) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731785) (lf 918839882200645643) (lf 96764003139632) (lf 2214731785)) (node (lf 130303739076749) (lf 1080987067951743072) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714443) (lf 1130493676355878932) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 972852292208951304) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346057) (lf 1080990361923141643) (lf 111056043720774) (lf 48929945346057)) (node (lf 101167217918100) (lf 8043645209526441345082) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709622493337) (lf 1130534359092019232) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244315) (lf 8781559983183671934988) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230805) (lf 136351522717724) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115288670369) (lf 9372026958916594040896) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890961569) (lf 130854635290686) (lf 123709890961569) (lf 123709890961569)) (node (lf 3539277) (lf 101165136740374) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13490004101) (lf 116558701756427) (lf 8781650066171335786528) (lf 13490004101)) (node (lf 88859811120685952352403462) (lf 119858847760438) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 2056262) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 7231844327605877866504) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659219) (lf 125357748445256) (lf 1071961177267748926) (lf 10134659219)) (node (lf 7449600047) (lf 864793387331960886) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461164236816) (lf 1130496975025029142) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17249018049) (lf 6124994649384040972300) (lf 17249018049) (lf 17249018049))) (node (node (lf 119307280507017) (lf 864790094702706712) (lf 130849266532432) (lf 119307280507017)) (node (lf 16711622809) (lf 1117004870256787514) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 1130511269750145062) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227943) (lf 828750302298767380) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 8043681221830785957916) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 1144050658216755272) (lf 15235375299) (lf 15235375299)) (node (lf 129757741859012) (lf 1130525565817438282) (lf 129757741859012) (lf 129757741859012)) (node (lf 3408225) (lf 1071939182068891670) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8781442897289941483546) (lf 1204357)) (node (lf 106113677861009) (lf 1117024659453116444) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172896167502018) (lf 136354878619750) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454243913) (lf 6051162634893771505672) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95118293049477) (lf 15302295563) (lf 91264834388006) (lf 95118293049477)) (node (lf 101166882259080) (lf 116561655791688) (lf 101166882259080) (lf 101166882259080)) (node (lf 12248998395249496195084) (lf 9127657480) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1859763) (lf 792708306576998408) (lf 1859763) (lf 1859763))) (node (node (lf 99516339658901) (lf 126458065379430) (lf 882809985938522174) (lf 99516339658901)) (node (lf 11216124835161333678096) (lf 1144024264971190326) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 990909030104334484) (lf 1130507970409906202) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3227913) (lf 720652911562194956) (lf 3227913) (lf 3227913))) (node (node (lf 50031738740763) (lf 1116998270905221144) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956087) (lf 136351924961338) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 138001058758704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 855765297758978068) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 112159246352395) (lf 1071941381092343834) (lf 2483134469)) (node (lf 11476983971) (lf 7527109346167288709164) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 136354744500320) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856929895) (lf 7969660047360073564168) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187975) (lf 864793387331960843) (lf 8781505956480817807402) (lf 1187975)) (node (lf 1417261) (lf 126458065748070) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 137998105100300) (lf 1695823) (lf 1695823)) (node (lf 140754200232120) (lf 882780298453483528) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 84022336846697872777953286) (lf 1035951066443415563) (lf 8191327250706466537534) (lf 84022336846697872777953286)) (node (lf 132504104607889) (lf 126450951569462) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101272277) (lf 138001058627616) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 101164465848332) (lf 3227925) (lf 3227925))) (node (node (lf 1286173) (lf 9371954879332323426328) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 1026943873228472384) (lf 1581121) (lf 1581121)) (node (lf 53332690018337) (lf 15973417070) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342661) (lf 6272631657866327261206) (lf 3342661) (lf 3342661)))) (node (node (node (lf 188423) (lf 83569997447179) (lf 855771897110446112) (lf 188423)) (node (lf 12148056197) (lf 1117019162968637484) (lf 12148056197) (lf 12148056197)) (node (lf 14497161412) (lf 139654620758122) (lf 14497161412) (lf 14497161412)) (node (lf 140203773452495) (lf 6051225685288554807304) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 1008911876090232843) (lf 96764003221552) (lf 5436088337)) (node (lf 1062944631225090188) (lf 15302295658) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 138001058529300) (lf 53331750412361) (lf 53331750412361)) (node (lf 141304358887615) (lf 8191327221019652587528) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 48930482233353) (lf 131948912394251) (lf 122052099571782) (lf 48930482233353)) (node (lf 34638307581975) (lf 8855301948771138011194) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930377) (lf 1130507971080994852) (lf 136904298930377) (lf 136904298930377)) (node (lf 3375389) (lf 5903633724897170210836) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682637) (lf 136349911269404) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194036617376) (lf 136353670561864) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445746397716005191840) (lf 1130522266879852612) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293521) (lf 855766397941694486) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7379382255801213173892) (lf 85769020735499) (lf 855774094523088932) (lf 7379382255801213173892)) (node (lf 1035923583015338118) (lf 864793395116638266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 113813212455107) (lf 1130480481410842632) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192107185) (lf 720650714149552136) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10403111059) (lf 109958276907019) (lf 107764488405060) (lf 10403111059)) (node (lf 16040468655) (lf 981886979388424246) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130511268676403222) (lf 14295916691) (lf 14295916691)) (node (lf 9482770504547611443392) (lf 675616915288408076) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 119307817394325) (lf 125356406407192) (lf 119307817394325) (lf 119307817394325)) (node (lf 172627486793770) (lf 1144030866067931194) (lf 172627486793770) (lf 172627486793770)) (node (lf 9224371956933029675162) (lf 1130522264866586662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 720657309608706068) (lf 3195179) (lf 3195179))) (node (node (lf 53328528793625) (lf 8265060165114212745244) (lf 53328528793625) (lf 53328528793625)) (node (lf 112713432342723) (lf 9371927886321861476428) (lf 112713432342723) (lf 112713432342723)) (node (lf 129757741613220) (lf 14496235600) (lf 129757741613220) (lf 129757741613220)) (node (lf 3539297) (lf 828750302701420570) (lf 3539297) (lf 3539297)))))) (node (node (node (node (node (lf 155653) (lf 3441003) (lf 6494001596149522546714) (lf 155653)) (node (lf 53328528744465) (lf 1026943870812553244) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182403) (lf 1117024662674341964) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 15972810832) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1155085) (lf 1035922479140667403) (lf 90166933372964) (lf 1155085)) (node (lf 11879637129) (lf 900825490670551104) (lf 11879637129) (lf 11879637129)) (node (lf 981897982156300482) (lf 1130493675550572552) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1153054011731837104) (lf 747672310303211528) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 981896874993221643) (lf 111063023091786) (lf 1220629)) (node (lf 16040452263) (lf 1080966172666970166) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 1130522263792844822) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 7231817308207136849932) (lf 3227907) (lf 3227907))) (node (node (lf 119307817394313) (lf 837753097467379736) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276699) (lf 9371927876426256826426) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 138001058709546) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 6493992585651732906004) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597575) (lf 3187075) (lf 855768596964950042) (lf 1597575)) (node (lf 1008911880453062808) (lf 1008905284121002028) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8412670172896167501956) (lf 1008926170412744794) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545428901930) (lf 630578719991365640) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 918820095555379332) (lf 16644472967) (lf 91266445082662) (lf 918820095555379332)) (node (lf 90068884478223274941366282) (lf 136352865091656) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1130485979237498892) (lf 130305886871749) (lf 130305886871749)) (node (lf 2040055) (lf 101164197216264) (lf 2040055) (lf 2040055))) (node (node (lf 99516339626117) (lf 16644735111) (lf 972881979022819390) (lf 99516339626117)) (node (lf 16174686383) (lf 1144026463994478646) (lf 16174686383) (lf 16174686383)) (node (lf 14967054487) (lf 137999044706330) (lf 14967054487) (lf 14967054487)) (node (lf 3260685) (lf 828755799320117260) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957988797898440714) (lf 1117002668951797784) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 96114251527134608856825886) (lf 1117002671636152384) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862875) (lf 1130522265537675312) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162431) (lf 972858889278717972) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000343173) (lf 83571943850008) (lf 101165807747104) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 9371810775139363586092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1080990369707851878) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324303) (lf 6272568599774962565128) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695919) (lf 102261695397895) (lf 972870983906623530) (lf 1695919)) (node (lf 1351106279510458380) (lf 125358956773466) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 1130525561656688652) (lf 5302214727) (lf 5302214727)) (node (lf 2056429) (lf 74772159971336) (lf 2056429) (lf 2056429))) (node (node (lf 83573018345606) (lf 1144037459110920203) (lf 999906875724578884) (lf 83573018345606)) (node (lf 12550824099) (lf 16643866678) (lf 12550824099) (lf 12550824099)) (node (lf 16711950553) (lf 111061412429856) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 909804095509413900) (lf 3277079) (lf 3277079))) (node (node (lf 1279039888305635348) (lf 1117024659184680984) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1441187619047604256) (lf 1035933474525855808) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457250336) (lf 111063425695806) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293511) (lf 6494019608349008805910) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1368199) (lf 98966515712011) (lf 972865486348402720) (lf 1368199)) (node (lf 125905692565637) (lf 1117024660526858284) (lf 125905692565637) (lf 125905692565637)) (node (lf 118760746287240) (lf 16845635616) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788145326) (lf 693629114103578632) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10805715081) (lf 136352327852096) (lf 882809992917844030) (lf 10805715081)) (node (lf 4228259887) (lf 136354878357606) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 1130514567077117972) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445881521099733975230) (lf 6272559594774731063308) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84122774184073) (lf 810733705034432536) (lf 122052770775110) (lf 84122774184073)) (node (lf 136902151184565) (lf 900822187169611834) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909840411) (lf 137999715991588) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 675621314945531924) (lf 3211553) (lf 3211553))) (node (node (lf 990879889489035404) (lf 1116994972638724124) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 8855473093253559795784) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 138003205521478) (lf 15369789635) (lf 15369789635)) (node (lf 3490139) (lf 82468741365782) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286731) (lf 3244399) (lf 8781397861293667696666) (lf 286731)) (node (lf 87046201075363972919820304) (lf 136354743943196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 136354073313370) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 1130534363252768862) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81000834017446539126980612) (lf 109963243479112) (lf 792724799251415078) (lf 81000834017446539126980612)) (node (lf 12416491657) (lf 125357211942976) (lf 12416491657) (lf 12416491657)) (node (lf 119860593516738) (lf 138001058430984) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023651) (lf 7231889363602151653384) (lf 2023651) (lf 2023651))) (node (node (lf 86321931657363) (lf 1080976069815566412) (lf 12348883024) (lf 86321931657363)) (node (lf 35737416622125) (lf 116561117970486) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237829) (lf 1130491477735243802) (lf 121510599237829) (lf 121510599237829)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 7969822190145161576596) (lf 1143997876691976216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1126004372998078618) (lf 136354744188986) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305037) (lf 138000118366250) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 765693305882492948) (lf 3178801) (lf 3178801)))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 84669375234074) (lf 873787397950718084)) (node (lf 2617548835) (lf 864785690750533676) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 1035947768177016922) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177933) (lf 5682263782215928414216) (lf 16175177933) (lf 16175177933))) (node (node (lf 139275) (lf 105557411676171) (lf 792726998274670634) (lf 139275)) (node (lf 102815948431523) (lf 125358017249356) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 1130491476795719692) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956299993) (lf 7231979435594699227144) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 6641530511650192507012) (lf 1035947770123173978) (lf 909831583702794302) (lf 6641530511650192507012)) (node (lf 16174686381) (lf 125358956036150) (lf 16174686381) (lf 16174686381)) (node (lf 122060287918230) (lf 130852219371546) (lf 122060287918230) (lf 122060287918230)) (node (lf 3211535) (lf 8781415867995595816972) (lf 3211535) (lf 3211535))) (node (node (lf 120409073885339) (lf 1117004867975086104) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200686117039) (lf 125358554218560) (lf 140200686117039) (lf 140200686117039)) (node (lf 14967070927) (lf 138001461477438) (lf 14967070927) (lf 14967070927)) (node (lf 3375425) (lf 6493974572352735019030) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074117765) (lf 918817891967762443) (lf 101165808025632) (lf 11074117765)) (node (lf 12148056227) (lf 125358554054700) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 139654621593726) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361578709332567638062) (lf 675614715594063880) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 2214731789) (lf 1080966172666970123) (lf 101166881767472) (lf 2214731789)) (node (lf 130303739125901) (lf 125359359426656) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 1130485979774369812) (lf 7449731143) (lf 7449731143)) (node (lf 1941725) (lf 1071931485487415304) (lf 1941725) (lf 1941725))) (node (node (lf 48929945346069) (lf 16644866183) (lf 107759119499332) (lf 48929945346069)) (node (lf 99517816152213) (lf 139654620758070) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711884953) (lf 1130525562998865952) (lf 16711884953) (lf 16711884953)) (node (lf 3522841) (lf 7969903243938975268876) (lf 3522841) (lf 3522841))) (node (node (lf 88521223397517) (lf 900818891990171676) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744825) (lf 136352327614528) (lf 141300197744825) (lf 141300197744825)) (node (lf 141302345490649) (lf 118760007204926) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391821) (lf 792716003158392854) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9740205138888510980100) (lf 864776894657298443) (lf 87967910199328) (lf 9740205138888510980100)) (node (lf 10846928735012479320070) (lf 105565196386358) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174300739) (lf 16845766704) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856913489) (lf 6493974564656153624584) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 116561655423048) (lf 972881985465417790) (lf 1543675923)) (node (lf 7449468971) (lf 136355549446256) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 1130491477466808342) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249067201) (lf 7453151215494289850380) (lf 17249067201) (lf 17249067201))) (node (node (lf 101715631349911) (lf 9371648634557661675544) (lf 1071975465952673872) (lf 101715631349911)) (node (lf 12953526425) (lf 8486421110491804434490) (lf 12953526425) (lf 12953526425)) (node (lf 190221619118106) (lf 12349390886) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227941) (lf 693635711173345300) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 864776897476165660) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1144024264971468872) (lf 14161584323) (lf 14161584323)) (node (lf 1035953273856082082) (lf 13556645962) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3318163) (lf 972859988790345750) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 792718201510559770) (lf 548899)) (node (lf 106113677893777) (lf 9371981903129110954012) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289221) (lf 131956697890928) (lf 117111747289221) (lf 117111747289221)) (node (lf 135255434215590) (lf 5534653800828964536328) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 95118293082253) (lf 14228553739) (lf 8781505954281794551846) (lf 95118293082253)) (node (lf 96768164659336) (lf 136352328220736) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 137997836746760) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056403) (lf 7231916385199915925512) (lf 2056403) (lf 2056403))) (node (node (lf 117108525670547) (lf 119860995244043) (lf 1071975470918910040) (lf 117108525670547)) (node (lf 11215908654132681342992) (lf 105560230330422) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990910679573217476) (lf 1130496975293464602) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3383707) (lf 7231844329804901122060) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 1116994972370288664) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 1117019163908161594) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130525563669954602) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 855785094202769428) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 999883785980477466) (lf 2483101701)) (node (lf 11476967587) (lf 136350985011244) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 136354072445018) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906480301) (lf 828743704423596040) (lf 15906480301) (lf 15906480301))) (node (node (lf 253963) (lf 7113981963) (lf 7969849217236121141290) (lf 253963)) (node (lf 102266259734699) (lf 119860995981402) (lf 102266259734699) (lf 102266259734699)) (node (lf 1062970472097464460) (lf 1130500272888872972) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140754200477880) (lf 8191210127429340741640) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 7822230220957885309060) (lf 1144034161180262490) (lf 999903577189777470) (lf 7822230220957885309060)) (node (lf 12953460881) (lf 1144037459110920246) (lf 12953460881) (lf 12953460881)) (node (lf 135254830104726) (lf 1130496975696117792) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326223) (lf 909828289194442764) (lf 3326223) (lf 3326223))) (node (node (lf 119859250954395) (lf 1026943870544117784) (lf 119859250954395) (lf 119859250954395)) (node (lf 1144019871287689390) (lf 8486484164185122619456) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144037465621479630) (lf 16845832272) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506497) (lf 7969714098252183502870) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221798021) (lf 1008889888475185176) (lf 855771895499833376) (lf 13221798021)) (node (lf 12148121765) (lf 136354744074284) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 9372026979807314968678) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192058031) (lf 8191029983444245594120) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473609) (lf 116561118552128) (lf 909823887121399856) (lf 3288473609)) (node (lf 792728653582860428) (lf 136354475704416) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1130494775867523092) (lf 16040845519) (lf 16040845519)) (node (lf 210015244632158) (lf 999873890375827464) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 18143619751945) (lf 136354877988966) (lf 111057654333510) (lf 18143619751945)) (node (lf 828761849185206420) (lf 8265006138411358617658) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762026697) (lf 1130496975964553252) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277083) (lf 1071933684510752780) (lf 3277083) (lf 3277083))) (node (node (lf 121506572230797) (lf 837755296490635292) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695665) (lf 1144050657679884352) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441441) (lf 1130534361105285182) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178833) (lf 972878684648833046) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10268844169) (lf 1008892084880637963) (lf 1071944679627227168) (lf 10268844169)) (node (lf 11745419427) (lf 123157382692918) (lf 11745419427) (lf 11745419427)) (node (lf 99740291179273090748661770) (lf 16845979722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662138960) (lf 720650711867850760) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10403094675) (lf 1035937874518523976) (lf 107764488126532) (lf 10403094675)) (node (lf 11879702699) (lf 900822184887795766) (lf 11879702699) (lf 11879702699)) (node (lf 1745107) (lf 1130500273559961622) (lf 1745107) (lf 1745107)) (node (lf 17248952545) (lf 6272568601973985820684) (lf 17248952545) (lf 17248952545))) (node (node (lf 119309428007063) (lf 900818891721736216) (lf 1071975465952804952) (lf 119309428007063)) (node (lf 1116998273120764056) (lf 9371864826031473524794) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 122610245001371) (lf 137999849930790) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7010483405318030360596) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 8265042150715703230492) (lf 6375596055) (lf 6375596055)) (node (lf 1017928978064244931) (lf 125358554316876) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 129757741858980) (lf 138002266128458) (lf 129757741858980) (lf 129757741858980)) (node (lf 3440993) (lf 8781623039076013375510) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 855785094605422618) (lf 1335429)) (node (lf 123708011454617) (lf 9372026939125384740892) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 16644735082) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 197919610052680) (lf 6272523563778688778248) (lf 197919610052680) (lf 197919610052680))) (node (node (lf 112710479093893) (lf 126455917895782) (lf 999890383050162214) (lf 112710479093893)) (node (lf 1400875) (lf 1008916279774150728) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104460) (lf 137997836943368) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1728691) (lf 8781442887394336833544) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 126458065109003) (lf 7969876249829001691198) (lf 117108525703317)) (node (lf 11879702701) (lf 981896874993221686) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573102740) (lf 1130511268944838682) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3293449) (lf 8781388846397831544844) (lf 3293449) (lf 3293449))) (node (node (lf 50031738707987) (lf 9371810764144247308312) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 1144016568390074426) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913153249393756454942) (lf 1130507971886301232) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440955) (lf 855765298430066708) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 123154362793995) (lf 7010528447911373914144) (lf 4630618117)) (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 136354475098208) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574827) (lf 666607518621007880) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1433745) (lf 900822189115768890) (lf 909820588183830570) (lf 1433745)) (node (lf 26941055131685) (lf 14228553834) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 111060070252556) (lf 5436465227) (lf 5436465227)) (node (lf 2089211) (lf 882780299124572168) (lf 2089211) (lf 2089211))) (node (node (lf 10256524826167014998022) (lf 123152416636939) (lf 8781623061066245931070) (lf 10256524826167014998022)) (node (lf 8855301943827497320592) (lf 1080990361923141686) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14564368585) (lf 104464342564896) (lf 14564368585) (lf 14564368585)) (node (lf 3326229) (lf 1071957875780075532) (lf 3326229) (lf 3326229))) (node (node (lf 18143888236565) (lf 136354743910424) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 1117015865775882304) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332689952801) (lf 138004682702958) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 6493992586751244533782) (lf 3162439) (lf 3162439)))) (node (node (node (lf 319495) (lf 1080947482513244184) (lf 882793492593016864) (lf 319495)) (node (lf 15369412773) (lf 9371981911925203976236) (lf 15369412773) (lf 15369412773)) (node (lf 118760746287240) (lf 1144050660901109872) (lf 118760746287240) (lf 118760746287240)) (node (lf 140203773452463) (lf 6125012661583527231496) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 125357210992651) (lf 1071953475720052784) (lf 5436219409)) (node (lf 1062946280693858444) (lf 131956697628784) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62127843434569) (lf 104463537258516) (lf 62127843434569) (lf 62127843434569)) (node (lf 141304358756543) (lf 972852293282758664) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10330573015638421454868) (lf 139646433312779) (lf 6979977286) (lf 10330573015638421454868)) (node (lf 170428463505446) (lf 1116998273186922554) (lf 170428463505446) (lf 170428463505446)) (node (lf 123709622395033) (lf 137999715713060) (lf 123709622395033) (lf 123709622395033)) (node (lf 3473693) (lf 6493929535256949604372) (lf 3473693) (lf 3473693))) (node (node (lf 720662262378037388) (lf 1144000075715231772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119024) (lf 1117012567777820744) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1153045214564941984) (lf 13154189380) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3342673) (lf 7969849206241004863510) (lf 3342673) (lf 3342673)))) (node (node (node (lf 106507) (lf 1080949679992307723) (lf 882795691616272420) (lf 106507)) (node (lf 11879637157) (lf 900822192135667770) (lf 11879637157) (lf 11879637157)) (node (lf 120410416455883) (lf 1130484879457419272) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303419363505) (lf 6272631650169745866760) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013723795) (lf 1080973870792310856) (lf 12348686406) (lf 12013723795)) (node (lf 11745452199) (lf 1008908577555300406) (lf 11745452199) (lf 11745452199)) (node (lf 1794259) (lf 137998776188950) (lf 1794259) (lf 1794259)) (node (lf 3162371) (lf 8781325796003048243212) (lf 3162371) (lf 3162371))) (node (node (lf 101715094446217) (lf 1035926880543096856) (lf 101715094446217) (lf 101715094446217)) (node (lf 172627486793754) (lf 8265123232001670463546) (lf 172627486793754) (lf 172627486793754)) (node (lf 9224371956933029609626) (lf 1130525563401519142) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 7969714097152671875092) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732825) (lf 8486421093999130017820) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111478853827) (lf 1117015866581188684) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 138003205521488) (lf 1892455) (lf 1892455)) (node (lf 3424615) (lf 7010483408616565243930) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 747682205236772890) (lf 286725)) (node (lf 53330676293657) (lf 8486511165991677591580) (lf 53330676293657) (lf 53330676293657)) (node (lf 117111747322053) (lf 9372026965513663807564) (lf 117111747322053) (lf 117111747322053)) (node (lf 1612349146718330950) (lf 138004682096720) (lf 1612349146718330950) (lf 1612349146718330950))) (node (node (lf 42334217805837) (lf 1144008871808172043) (lf 90166933454884) (lf 42334217805837)) (node (lf 12416508041) (lf 116561118920768) (lf 12416508041) (lf 12416508041)) (node (lf 113263389532354) (lf 1130494775062216712) (lf 113263389532354) (lf 113263389532354)) (node (lf 140753663541424) (lf 747672311913824264) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10182728842672787832836) (lf 1008918473160097803) (lf 972888582535184458) (lf 10182728842672787832836)) (node (lf 16040583343) (lf 136351924568118) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 1130525562327777302) (lf 119311307530437) (lf 119311307530437)) (node (lf 3252619) (lf 693631313126834188) (lf 3252619) (lf 3252619))) (node (node (lf 119309428072601) (lf 864774695634255896) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015911211163) (lf 1008908578226700346) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 104465013653546) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 6494001592850987663380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3219847) (lf 882790194058133530) (lf 1335443)) (node (lf 1008911880453062800) (lf 125356406571052) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027628456416746422278) (lf 1117015867520712794) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 199018785882154) (lf 8190984947447971807240) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 918828891648401540) (lf 16644472843) (lf 972868785957175334) (lf 918828891648401540)) (node (lf 90068884532267570048622602) (lf 1144024268595511368) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 84671790792716) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114783975) (lf 972878683709308936) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108525670533) (lf 139652204838923) (lf 999903577189695550) (lf 117108525670533)) (node (lf 132504104607919) (lf 15302557750) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577667223) (lf 1130522264061280282) (lf 16577667223) (lf 16577667223)) (node (lf 3293453) (lf 7010528436916257636364) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 9371846792941266337816) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251527134608588390430) (lf 9371846814931498893376) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321423) (lf 1130525564072607792) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 999880487445594132) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074084997) (lf 864774700399067160) (lf 101165807829024) (lf 11074084997)) (node (lf 1315075282931302404) (lf 1117002670293975084) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874309) (lf 136354878750822) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 6493929528659879837704) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 113261375783046) (lf 102263641948218) (lf 999892582073499690) (lf 113261375783046)) (node (lf 97318390292645) (lf 1080983769416859738) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 137998105378828) (lf 6375989323) (lf 6375989323)) (node (lf 2056413) (lf 972852292208869384) (lf 2056413) (lf 2056413))) (node (node (lf 1253401) (lf 126459138850827) (lf 107759119417412) (lf 1253401)) (node (lf 12550824083) (lf 139646433312822) (lf 12550824083) (lf 12550824083)) (node (lf 15101272217) (lf 1130514567882424352) (lf 15101272217) (lf 15101272217)) (node (lf 3293463) (lf 76971183226892) (lf 3293463) (lf 3293463))) (node (node (lf 1279039888305635340) (lf 1144050654995529752) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 8855473088855513284672) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401054597152) (lf 1130514569895690302) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3342663) (lf 7010528442413815775254) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 85765531074571) (lf 999887084515278880) (lf 1122313)) (node (lf 125906229436549) (lf 9372026947921477763116) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 16845668388) (lf 1663051) (lf 1663051)) (node (lf 9372026984762097385646) (lf 7453178234893030866952) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456905) (lf 1144019867529101376) (lf 104465953243198) (lf 11879456905)) (node (lf 7449485359) (lf 131953475846250) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 137998642053140) (lf 53331750363153) (lf 53331750363153)) (node (lf 17249067257) (lf 828743704692031500) (lf 17249067257) (lf 17249067257))) (node (node (lf 101715094462613) (lf 954848893110288408) (lf 130849266532422) (lf 101715094462613)) (node (lf 12416622745) (lf 1117002671233499194) (lf 12416622745) (lf 12416622745)) (node (lf 190221820584010) (lf 1130534359360454692) (lf 190221820584010) (lf 190221820584010)) (node (lf 3244321) (lf 828747003763834900) (lf 3244321) (lf 3244321))) (node (node (lf 2214846491) (lf 9371783744745506291740) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 9371981927318366765128) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 138003608223814) (lf 15369789603) (lf 15369789603)) (node (lf 3539291) (lf 972859988790263830) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548875) (lf 3285391) (lf 7010528444612839030810) (lf 548875)) (node (lf 88521223381137) (lf 1035913683316555804) (lf 88521223381137) (lf 88521223381137)) (node (lf 117111478853765) (lf 125359359688800) (lf 117111478853765) (lf 117111478853765)) (node (lf 135255904018658) (lf 15972810856) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 81000834017453136398098442) (lf 109963242962955) (lf 855785095410728998) (lf 81000834017453136398098442)) (node (lf 12416589961) (lf 1035933479491911744) (lf 12416589961) (lf 12416589961)) (node (lf 1679437) (lf 1130507969201946632) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 765686708141637640) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190675) (lf 1080976068271767563) (lf 130854232637520) (lf 99516071190675)) (node (lf 35737416605713) (lf 981890277923356726) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237781) (lf 1130493676758532122) (lf 121510599237781) (lf 121510599237781)) (node (lf 3350935) (lf 8781343810401557757964) (lf 3350935) (lf 3350935))) (node (node (lf 7969822186296669536392) (lf 7084387477402337886232) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1126004372998013082) (lf 1144039662160953402) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101304989) (lf 1130514568553513002) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 792714902975676436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3408255) (lf 1071941381092065306) (lf 1089541)) (node (lf 2885984291) (lf 981879282806997036) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 8855473103149164445786) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 5903624711100845686792) (lf 16175177901) (lf 16175177901))) (node (node (lf 139271) (lf 109960223064118) (lf 855785095679164458) (lf 139271)) (node (lf 102816082649251) (lf 112162266497100) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062970472097464516) (lf 1130493675819008012) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136905775325369) (lf 855758700689211400) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7822122132367603810436) (lf 1035947767908483083) (lf 7969903271426765963326) (lf 7822122132367603810436)) (node (lf 106114751766673) (lf 1035947767908483126) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568621060246) (lf 1130534358689366042) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3244303) (lf 7453277316283856453644) (lf 3244303) (lf 3244303))) (node (node (lf 120409073868947) (lf 125358553890840) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 136353670496320) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587355) (lf 16845832262) (lf 17114587355) (lf 17114587355)) (node (lf 3408193) (lf 828750302432985110) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221601413) (lf 116558434197528) (lf 1071957877122252832) (lf 13221601413)) (node (lf 15369281699) (lf 136353670332460) (lf 15369281699) (lf 15369281699)) (node (lf 57729259970569) (lf 1080990361923174502) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332299202606) (lf 7453160220494521352200) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 1144016568389681163) (lf 855780690921766960) (lf 3288473613)) (node (lf 97318390243469) (lf 1035951071677956192) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1130488178797658132) (lf 7449862223) (lf 7449862223)) (node (lf 140754267504860) (lf 909801896888844296) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 18143619768329) (lf 139653278580747) (lf 972885278631592004) (lf 18143619768329)) (node (lf 101716973625493) (lf 7379562422871689527354) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622493385) (lf 10738270240) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162395) (lf 8191264172823892541452) (lf 3162395) (lf 3162395))) (node (node (lf 121506840682651) (lf 116560313417756) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691323553) (lf 1144019866924957760) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179297) (lf 1130525565012131902) (lf 123710025179297) (lf 123710025179297)) (node (lf 3457357) (lf 8781442895090918227990) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9740205143287027277830) (lf 900805692213133323) (lf 972865487422292000) (lf 9740205143287027277830)) (node (lf 10847144907794593103878) (lf 109963242962998) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 2056376) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 828750301493461000) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1812111379) (lf 1008916276754251848) (lf 999903583229689918) (lf 1812111379)) (node (lf 4228243495) (lf 1144046258828066928) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 1130493676490096662) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018097) (lf 8781316788803793485836) (lf 17249018097) (lf 17249018097))) (node (node (lf 119307817394327) (lf 810742501127585816) (lf 122052770775120) (lf 119307817394327)) (node (lf 16711688377) (lf 918836585679126586) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 138001058676774) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 693635711844433940) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 1116998271173656604) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 1117024662405906504) (lf 15235326147) (lf 15235326147)) (node (lf 125909316706469) (lf 138002265931850) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342687) (lf 999881586957221910) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 792718202181648410) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 136349911695388) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907840311429) (lf 16644866260) (lf 125907840311429) (lf 125907840311429)) (node (lf 135255904018598) (lf 5682227753418909384712) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 112710479126669) (lf 119858847760395) (lf 882796791127900198) (lf 112710479126669)) (node (lf 101166211170440) (lf 1144019870549000256) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 1130522262853320712) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056371) (lf 792708305905909768) (lf 2056371) (lf 2056371))) (node (node (lf 117110136283283) (lf 123159530496096) (lf 130854232637544) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 136352327270454) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990910679573217428) (lf 1130500273828397082) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178761) (lf 720652910891106316) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 9371783742546483036184) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244535) (lf 9371981919621785370682) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 138000118644778) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3424567) (lf 101165002522644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630585349) (lf 83571943604235) (lf 84669375315994) (lf 4630585349)) (node (lf 12013838499) (lf 1144008871808253996) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1144034160576118874) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994217999302828) (lf 666607516339306504) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647199) (lf 131948911968267) (lf 8191210146121038413866) (lf 647199)) (node (lf 102266125508770) (lf 123159530864736) (lf 102266125508770) (lf 102266125508770)) (node (lf 8707854107422429315212) (lf 138001058463756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153058410315055288) (lf 855758702970912776) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237015) (lf 1144034160575987723) (lf 104460584615998) (lf 1237015)) (node (lf 16174817457) (lf 16644866102) (lf 16174817457) (lf 16174817457)) (node (lf 1777753) (lf 1130500274231050272) (lf 1777753) (lf 1777753)) (node (lf 3178773) (lf 101164465651724) (lf 3178773) (lf 3178773))) (node (node (lf 981886983818403986) (lf 8855446045267516456984) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139650863194286) (lf 1117012567240949824) (lf 139650863194286) (lf 139650863194286)) (node (lf 1843297) (lf 138003206307928) (lf 1843297) (lf 1843297)) (node (lf 3522881) (lf 8191075027137100775446) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 1008889885857349643) (lf 7969849211738563002400) (lf 1105927)) (node (lf 11611185285) (lf 1035922479409578028) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745161) (lf 1144050660230021222) (lf 57730333745161) (lf 57730333745161)) (node (lf 140203907735759) (lf 675614717875765256) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5435957257) (lf 116561117970443) (lf 972874282441506864) (lf 5435957257)) (node (lf 1062946280693907620) (lf 1144037462735044704) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130856783569098) (lf 1130496974890811412) (lf 130856783569098) (lf 130856783569098)) (node (lf 210015244632126) (lf 74773770665992) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 48930482233365) (lf 136354877718539) (lf 1071967769371164742) (lf 48930482233365)) (node (lf 99517749035156) (lf 1026926280639512634) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311307448473) (lf 1130500274499485732) (lf 119311307448473) (lf 119311307448473)) (node (lf 3293467) (lf 972854492306014220) (lf 3293467) (lf 3293467))) (node (node (lf 88521223348365) (lf 864776894657511452) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197695649) (lf 1117004871196311624) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564942040) (lf 138001863196740) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211601) (lf 101165136936982) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13490069641) (lf 125354794778635) (lf 828755800930730020) (lf 13490069641)) (node (lf 15503515811) (lf 12080463926) (lf 15503515811) (lf 15503515811)) (node (lf 99740291233317385855918090) (lf 2056272) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1657386792662138928) (lf 720650712538939400) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12013707411) (lf 1035937872303685643) (lf 909834889216999492) (lf 12013707411)) (node (lf 11879702695) (lf 918836583665713206) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 138001058545686) (lf 14698586323) (lf 14698586323)) (node (lf 17248952513) (lf 6493929530858903093260) (lf 17248952513) (lf 17248952513))) (node (node (lf 88520954912905) (lf 116560313384984) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 125358554169402) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 1130514568285077542) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 7231844334202947633172) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 1117002669220233244) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 136353670594636) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 130855440597066) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490145) (lf 999881587628425238) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 101165405175834) (lf 1597573)) (node (lf 123708011454609) (lf 1144050655263965212) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 139652204839018) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 6493884492663606050824) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 126455917625355) (lf 91266445000742) (lf 112711552835717)) (node (lf 58827831877675) (lf 125357748813896) (lf 58827831877675) (lf 58827831877675)) (node (lf 1495237412451287052) (lf 1130534357481406472) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1126035161941164210) (lf 855785093397463048) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 99516071190661) (lf 14227947531) (lf 882809987549134910) (lf 99516071190661)) (node (lf 106114751783085) (lf 1035940071326974006) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967054547) (lf 137999044624410) (lf 14967054547) (lf 14967054547)) (node (lf 3178765) (lf 6272640659568023879692) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 7527172385566955733016) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705583) (lf 1117024661466382394) (lf 69823216705583) (lf 69823216705583)) (node (lf 105785658228184424664121374) (lf 138000521019440) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3473723) (lf 8191210134026410508308) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 131950455947275) (lf 7010555469509138186272) (lf 2483200005)) (node (lf 15235080355) (lf 837764095804915756) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 1117024664016519264) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826572574823) (lf 5903633718300100444168) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1695889) (lf 918836583665713163) (lf 93463857643562) (lf 1695889)) (node (lf 26941055131661) (lf 131955623886960) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1130514566540247052) (lf 5436465223) (lf 5436465223)) (node (lf 2056411) (lf 7969876220142187741192) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 1080987064931844192) (lf 1071961172301643838) (lf 10256632912558071889926)) (node (lf 12550840499) (lf 136354877718582) (lf 12550840499) (lf 12550840499)) (node (lf 16711885013) (lf 1130507970812559392) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 7453340366678639755276) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236557) (lf 8855473066865280729112) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 9371954901322555981888) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332287299617) (lf 1130511271360757822) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211591) (lf 6494001593950499291158) (lf 3211591) (lf 3211591)))) (node (node (node (lf 581639) (lf 136349643497496) (lf 882793493264105504) (lf 581639)) (node (lf 15369281669) (lf 1080958476085968940) (lf 15369281669) (lf 15369281669)) (node (lf 13490487432) (lf 16845438984) (lf 13490487432) (lf 13490487432)) (node (lf 1144046262788341966) (lf 6272586614173472079880) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9731940489) (lf 1035933474257109003) (lf 972874283515314224) (lf 9731940489)) (node (lf 1433647) (lf 16644866228) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 1130507970007253012) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773386943) (lf 999873891047030792) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10330573011789929414664) (lf 136355549077616) (lf 130849266335814) (lf 10330573011789929414664)) (node (lf 170428463505430) (lf 9371810782835944980538) (lf 170428463505430) (lf 170428463505430)) (node (lf 136904298930329) (lf 1130514568150859812) (lf 136904298930329) (lf 136904298930329)) (node (lf 3490077) (lf 828744804740546580) (lf 3490077) (lf 3490077))) (node (node (lf 990879889489084564) (lf 7084387479601361141788) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 1117015866312753224) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1153045214564909216) (lf 1130534361507938372) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3359067) (lf 882787995034877974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 221195) (lf 98967589584907) (lf 882795692287361060) (lf 221195)) (node (lf 12416508069) (lf 116560716267578) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 1130485978969063432) (lf 120410282221763) (lf 120410282221763)) (node (lf 140753663541484) (lf 6493992579054663139336) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013756563) (lf 136352864723016) (lf 118759604551750) (lf 12013756563)) (node (lf 12819226795) (lf 125356808290358) (lf 12819226795) (lf 12819226795)) (node (lf 1728707) (lf 111060741341206) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 6272586616372495335436) (lf 3187075) (lf 3187075))) (node (node (lf 119307280490633) (lf 98966247915544) (lf 119307280490633) (lf 119307280490633)) (node (lf 1414164371814563866) (lf 8486484160886587736122) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224362949183415074970) (lf 137999850209318) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 8191075026037589147668) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777241) (lf 1117004868243521564) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571876035) (lf 136354744336460) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 138003608223824) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309929) (lf 7231844337501482516506) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 747682205907861530) (lf 548869)) (node (lf 87045020344130017658339344) (lf 1117015863359963164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840344261) (lf 1144050658485190732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1612349146718330918) (lf 130856380121176) (lf 1612349146718330918) (lf 1612349146718330918))) (node (node (lf 80999653353768227677749252) (lf 102266661453835) (lf 972867686445547556) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 981890283963367488) (lf 12416589989) (lf 12416589989)) (node (lf 119860593524939) (lf 1130496974085505032) (lf 119860593524939) (lf 119860593524939)) (node (lf 140753663525040) (lf 6494019600652427411464) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10182728842672787832836) (lf 1035940071326973963) (lf 118759604551760) (lf 10182728842672787832836)) (node (lf 8781505959783715651750) (lf 900825483422728246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307530389) (lf 137998776467478) (lf 119311307530389) (lf 119311307530389)) (node (lf 3285391) (lf 7453178237092054122508) (lf 3285391) (lf 3285391))) (node (node (lf 6789122479188201341064) (lf 900803493190090776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 102816351084699) (lf 9371954898024021098554) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853149) (lf 1130507971483648042) (lf 14832853149) (lf 14832853149)) (node (lf 3506477) (lf 6494019607249497178132) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597587) (lf 3416479) (lf 84667764621338) (lf 1597587)) (node (lf 1008911880453030032) (lf 136351522848812) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217785703672605851654) (lf 9371954915616207143002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545428901930) (lf 8781280757807751200776) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 918828892453732493) (lf 139650057355275) (lf 828759099868315690) (lf 918828892453732493)) (node (lf 90068884532267569981440010) (lf 116561924227148) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 1130488178260787212) (lf 130305886871693) (lf 130305886871693)) (node (lf 2089207) (lf 101164197412872) (lf 2089207) (lf 2089207))) (node (node (lf 117110136348821) (lf 1008926169741606923) (lf 104460584534078) (lf 117110136348821)) (node (lf 12953460909) (lf 16644735030) (lf 12953460909) (lf 12953460909)) (node (lf 16577716375) (lf 1130525562596212762) (lf 16577716375) (lf 16577716375)) (node (lf 3326221) (lf 7453250294686092181516) (lf 3326221) (lf 3326221))) (node (node (lf 102814874558611) (lf 8265060162915189489688) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 8265060184905422045248) (lf 106115691405487) (lf 106115691405487)) (node (lf 17114603743) (lf 138000521297968) (lf 17114603743) (lf 17114603743)) (node (lf 3309887) (lf 81370840432660) (lf 3309887) (lf 3309887)))) (node (node (node (lf 13221568645) (lf 900803497418096664) (lf 972878685319921696) (lf 13221568645)) (node (lf 1315075282931302404) (lf 954875282731925548) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 44535120437257) (lf 16644866154) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 828744803935240200) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1187857) (lf 102261695397899) (lf 855785096081817648) (lf 1187857)) (node (lf 97318390292621) (lf 136354073051226) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 130851279847436) (lf 7449731147) (lf 7449731147)) (node (lf 2105581) (lf 999873890375745544) (lf 2105581) (lf 2105581))) (node (node (lf 18143619768341) (lf 15301689355) (lf 972885277557784644) (lf 18143619768341)) (node (lf 837768498751226002) (lf 136355548889142) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711885001) (lf 137999447359520) (lf 16711885001) (lf 16711885001)) (node (lf 3326231) (lf 76972793839628) (lf 3326231) (lf 3326231))) (node (node (lf 1279038238836817932) (lf 1116987276057215004) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691389105) (lf 1117019164310814784) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212121) (lf 12751339582) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195211) (lf 765694405394120726) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9739988966106397196292) (lf 837755296490422283) (lf 87967910117408) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 1144050656337707052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 50032947060803) (lf 16845684774) (lf 50032947060803) (lf 50032947060803)) (node (lf 1144045712428351662) (lf 693629114774667272) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 11879587985) (lf 1144019866924613643) (lf 909831590682116158) (lf 11879587985)) (node (lf 3154468903) (lf 16644472938) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298487368) (lf 1130525562193559572) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17249067249) (lf 7010429357724455305228) (lf 17249067249) (lf 17249067249))) (node (node (lf 119307280507029) (lf 1026906487148216344) (lf 111057654382666) (lf 119307280507029)) (node (lf 16711622837) (lf 9371846811632964010042) (lf 16711622837) (lf 16711622837)) (node (lf 190221820583962) (lf 1130496976098770982) (lf 190221820583962) (lf 190221820583962)) (node (lf 3277089) (lf 7010456383720266088468) (lf 3277089) (lf 3277089))) (node (node (lf 2214846487) (lf 8043645193033766928412) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1080973869248757832) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 16845176902) (lf 15504007363) (lf 15504007363)) (node (lf 3211615) (lf 999881586957139990) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 286739) (lf 3309935) (lf 7453250302382673575962) (lf 286739)) (node (lf 106113677893785) (lf 8855473069064303984668) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907571875973) (lf 136354475966560) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846502) (lf 138004682096744) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81000834017453136196747268) (lf 112162266251275) (lf 972878685722574886) (lf 81000834017453136196747268)) (node (lf 828759099600830600) (lf 105565196730432) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921925) (lf 137997836664840) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7453250292487068925960) (lf 2023603) (lf 2023603))) (node (node (lf 117108257235091) (lf 136353133158476) (lf 999917876880851032) (lf 117108257235091)) (node (lf 62126769446957) (lf 1008911876090232886) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1130494776270176282) (lf 119311307415701) (lf 119311307415701)) (node (lf 3482023) (lf 828750301761896460) (lf 3482023) (lf 3482023))) (node (node (lf 7969822190145161576584) (lf 7379535382582227583000) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126002723126591642) (lf 1035930175990972474) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832804045) (lf 138000118448170) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 792714903646765076) (lf 3260721) (lf 3260721)))) (node (node (node (lf 872488965) (lf 3473791) (lf 909811792493494298) (lf 872488965)) (node (lf 2886000675) (lf 125355868733484) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453701) (lf 9371981937213971415130) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 6272559592575707807752) (lf 15906676941) (lf 15906676941))) (node (node (lf 253969) (lf 112155286749195) (lf 972878685991010346) (lf 253969)) (node (lf 837765199746654370) (lf 1080976072835465292) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 990904631520952460) (lf 1130494775330652172) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303956054201) (lf 855758701360300040) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 7822230220957885309074) (lf 119853881704459) (lf 909831585313407038) (lf 7822230220957885309074)) (node (lf 132504104607917) (lf 1144034160575987766) (lf 132504104607917) (lf 132504104607917)) (node (lf 135254427451542) (lf 1130493677161185312) (lf 135254427451542) (lf 135254427451542)) (node (lf 3260687) (lf 855785093665898508) (lf 3260687) (lf 3260687))) (node (node (lf 102265051635858) (lf 136353670168600) (lf 102265051635858) (lf 102265051635858)) (node (lf 105565935583406) (lf 1144030866470584384) (lf 105565935583406) (lf 105565935583406)) (node (lf 140202699612367) (lf 138002266783818) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440961) (lf 7010483406417541988374) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 116558433288203) (lf 855771894828744736) (lf 11074183301)) (node (lf 125905692565667) (lf 8486484153190006341676) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333810761) (lf 136354877751398) (lf 57730333810761) (lf 57730333810761)) (node (lf 140203907735783) (lf 675614716265152520) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5435957261) (lf 900825487650652224) (lf 96762392526896) (lf 5435957261)) (node (lf 130304007577741) (lf 123157382774880) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972619) (lf 1130491477332590612) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 909801898499457032) (lf 2089087) (lf 2089087))) (node (node (lf 48930482233367) (lf 126450951569419) (lf 1071964470836527172) (lf 48930482233367)) (node (lf 101167217918116) (lf 954868686601584698) (lf 101167217918116) (lf 101167217918116)) (node (lf 136904298930389) (lf 137999447556128) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 909804097522712588) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 1008905283047260188) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744817) (lf 1117024661869035584) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490593) (lf 138001460822078) (lf 141302345490593) (lf 141302345490593)) (node (lf 3490125) (lf 855785094336987158) (lf 3490125) (lf 3490125)))) (node (node (node (lf 9731907717) (lf 918820090991050763) (lf 8781623044573571514400) (lf 9731907717)) (node (lf 10847144912193109417990) (lf 14228553782) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 16845881406) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 7010483398720960593928) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1812127763) (lf 1008916274136809483) (lf 104465953521726) (lf 1812127763)) (node (lf 7449468967) (lf 139654621200510) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1130494776001740822) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17249018081) (lf 6051207673089068548108) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715094462601) (lf 1116987275788779544) (lf 1071978764487606352) (lf 101715094462601)) (node (lf 136902151184537) (lf 8855355991966666555450) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 1130507971215212582) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211559) (lf 6493974571253223391252) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 9371810766343270563868) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 9372026963314640552008) (lf 14161633475) (lf 14161633475)) (node (lf 130307497435301) (lf 118760812511306) (lf 130307497435301) (lf 130307497435301)) (node (lf 3375457) (lf 82470352060438) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 792718203792261146) (lf 1106053)) (node (lf 123708011454621) (lf 1144000075715657756) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 139653279285374) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 5903588682303826657288) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 112711552868493) (lf 123157382692875) (lf 909818389160575014) (lf 112711552868493)) (node (lf 101166882275464) (lf 918844287226576968) (lf 101166882275464) (lf 101166882275464)) (node (lf 1495239061920104516) (lf 1130525561388253192) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859795) (lf 7453277314084833198088) (lf 1859795) (lf 1859795))) (node (node (lf 86321931657349) (lf 15302557707) (lf 882809985267433534) (lf 86321931657349)) (node (lf 91882494649641645491191824) (lf 136352864206902) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 972894631594852500) (lf 138001058578458) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211529) (lf 7453205258689818394636) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 1026926278357811224) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 1080966172667363386) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826911) (lf 1130534359763107882) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 972878684514615316) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 9060139019) (lf 1071941381092147226) (lf 1409392645)) (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 9372026973210245202010) (lf 48933703852103) (lf 48933703852103)) (node (lf 1957999) (lf 666607517010395144) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 139646432886795) (lf 855777394668585002) (lf 81605370723245044590002182)) (node (lf 102266259726498) (lf 15302557876) (lf 102266259726498) (lf 102266259726498)) (node (lf 1062970472097415308) (lf 1130507969470382092) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136905708208312) (lf 8781505937789120135176) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 30238247673875) (lf 125359358738443) (lf 1071961172301447230) (lf 30238247673875)) (node (lf 16174686353) (lf 139653278580790) (lf 16174686353) (lf 16174686353)) (node (lf 53332287234073) (lf 12349341728) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 972878683977744396) (lf 3195157) (lf 3195157))) (node (node (lf 119859250946194) (lf 1117015863091527704) (lf 119859250946194) (lf 119859250946194)) (node (lf 139650796044462) (lf 9371927879724791709760) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690018385) (lf 138003608961118) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 720658410730946582) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 1035911484024225803) (lf 8191210140623480274976) (lf 73735)) (node (lf 15369347237) (lf 8855473077860397006892) (lf 15369347237) (lf 15369347237)) (node (lf 119310502109321) (lf 136355548889194) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735727) (lf 5903651732698609958920) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288604689) (lf 981890277923356683) (lf 999895880608383024) (lf 3288604689)) (node (lf 1062946280693907596) (lf 126459139489894) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535523156041) (lf 1130500273425743892) (lf 44535523156041) (lf 44535523156041)) (node (lf 210015244501054) (lf 1071931485487497224) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 48929945329673) (lf 1144040757645852683) (lf 118753162035270) (lf 48929945329673)) (node (lf 101167217803412) (lf 864793390150582330) (lf 101167217803412) (lf 101167217803412)) (node (lf 136903762026649) (lf 138001058660388) (lf 136903762026649) (lf 136903762026649)) (node (lf 3326235) (lf 1071933684510949388) (lf 3326235) (lf 3326235))) (node (node (lf 121506840682645) (lf 918820090991263772) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197630113) (lf 125358554284104) (lf 141300197630113) (lf 141300197630113)) (node (lf 1013431976714764448) (lf 138001863278660) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244369) (lf 1071957876451164182) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13490135177) (lf 1035913683047514123) (lf 765702101975515172) (lf 13490135177)) (node (lf 15503581351) (lf 16644472886) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 16846143582) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792661942320) (lf 7969714090555602108424) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14161191059) (lf 109960223342664) (lf 107764488208452) (lf 14161191059)) (node (lf 12819243183) (lf 116560715268150) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1130507970141470742) (lf 14295916739) (lf 14295916739)) (node (lf 17248821441) (lf 7453160222693544607756) (lf 17248821441) (lf 17248821441))) (node (node (lf 101715631349909) (lf 1008905282778824728) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638576050203) (lf 136353670447162) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 137999850012710) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 720657308937617428) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 9371846795140289593372) (lf 1318945) (lf 1318945)) (node (lf 1459205866317692932) (lf 1117012568046256204) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1062975421309026468) (lf 1130534361910591562) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3514795) (lf 1071939182069088278) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 855768596293861402) (lf 1204359)) (node (lf 864779649611399312) (lf 900818893063913516) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 8412670170696942895236) (lf 136355549708400) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 199018987479114) (lf 630578719320277000) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 112711552966797) (lf 12080463883) (lf 8781559997477323096102) (lf 112711552966797)) (node (lf 58827831894059) (lf 1035937877538422856) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495239061920055308) (lf 81373255860236) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17114800375) (lf 882806691161735176) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235077) (lf 131955623518320) (lf 909831583300108350) (lf 117108257235077)) (node (lf 132503030849709) (lf 112157300195382) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564352151) (lf 111061009776666) (lf 14564352151) (lf 14564352151)) (node (lf 3195149) (lf 7453232280287582666764) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 8265042148516679974936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823216705567) (lf 9372026955618059157562) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357382577569822) (lf 1130514568956166192) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3506491) (lf 81369229738004) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 702645113813434392) (lf 855785095008075808) (lf 4630683653)) (node (lf 12013887651) (lf 9371783753541599313964) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1144050659827368032) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324327) (lf 6051207670890045292552) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1433735) (lf 981886979388424203) (lf 93465468256298) (lf 1433735)) (node (lf 24741897609229) (lf 16644735156) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 9395896332) (lf 6376005711) (lf 6376005711)) (node (lf 2056379) (lf 882780300735184904) (lf 2056379) (lf 2056379))) (node (node (lf 10256632915856606773254) (lf 1080987063388209163) (lf 107757508804676) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 1144040757645852726) (lf 12148170915) (lf 12148170915)) (node (lf 14564368537) (lf 10737991712) (lf 14564368537) (lf 14564368537)) (node (lf 3211543) (lf 855760900383555596) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1117019161626460184) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028256) (lf 136354744238144) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401457315920) (lf 12751257662) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227975) (lf 747680006884605974) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122439) (lf 1143997877296545816) (lf 882793494874718240) (lf 1122439)) (node (lf 99517413499013) (lf 136350985437228) (lf 99517413499013) (lf 99517413499013)) (node (lf 118760746287240) (lf 16845471756) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144046262788341934) (lf 6493947543058389352456) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10805715085) (lf 105560230330379) (lf 8781623053369664536624) (lf 10805715085)) (node (lf 3288719403) (lf 139653279023230) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 137998641971220) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445881521099734106334) (lf 1071931485487693832) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10330573015638421438472) (lf 1144046255204073479) (lf 999917870841004102) (lf 10330573015638421438472)) (node (lf 12953526453) (lf 8043681238323460374586) (lf 12953526453) (lf 12953526453)) (node (lf 9150593986187708924056) (lf 137999715794980) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3522845) (lf 675621313334919188) (lf 3522845) (lf 3522845))) (node (node (lf 990879889489084556) (lf 7527109337371195686940) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231053472) (lf 136354744303688) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1153045214430691488) (lf 138002265882694) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3391835) (lf 882787995705966614) (lf 3391835) (lf 3391835)))) (node (node (node (lf 352267) (lf 116559776374828) (lf 90165322760228) (lf 352267)) (node (lf 11208532105) (lf 1008908583192756282) (lf 11208532105) (lf 11208532105)) (node (lf 120410416439491) (lf 1130488177992351752) (lf 120410416439491) (lf 120410416439491)) (node (lf 1153054011731837104) (lf 738665110377365512) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 1144024265575612488) (lf 122058139484230) (lf 14161240211)) (node (lf 16040452267) (lf 1035930175722176566) (lf 16040452267) (lf 16040452267)) (node (lf 1728659) (lf 1130514567211335702) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 828747003226963980) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007061) (lf 1080962876816883736) (lf 119309428007061) (lf 119309428007061)) (node (lf 172627285327898) (lf 981886980462428218) (lf 172627285327898) (lf 172627285327898)) (node (lf 9224371956382669815962) (lf 1130534359494672422) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 720657311219318804) (lf 3309867) (lf 3309867))) (node (node (lf 53328528777233) (lf 136353670201372) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 9371981929517390020684) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616103) (lf 852048) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359083) (lf 720660607472500762) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p39714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae41d8529ba5864a6c95dd2871a691c0603692b5253a35a4177805b0d7e1af435d92811966494403d8d8107624aec96080b7076e030c9618d350e0233cc94d81f324de3694962c2170b651c0611782ef00b6494c68a8d9d03de180c6d2826d0e023682961c1e503ce34549298cf2a58308bc177805b0e5a1c143b892bf84da4af62ff8da6a5771afc35d83b11966032c69a92b98792366295bc04700f14ad62658d9c8e0301ec26087750e161f0c3b787010f8e368c2678d9f1b3a187424883e708e5368e260805b0d7a1aec2d985cd1b46367421b860308512996337866d1c01297635d8a5714ba18fc53252b380fe0af406692a4a563019c0018138862f036c2608316a55f20943c652ab87c20ec25e8d2ab016d2f2640f8740978b1aec5e88bc90c7e2f12956c741103e1cb2955c72f2553470c09c4317816e19bc39883170f231c2c3c852a7800e109a952c2e524820164951c05d19f54a8603e807f1a254a7e06d80d319254a76180925ea53734540f58cf2a533344c0f58cf0a52f4a5c6ab523583aa48d294bc2bb1b054a56411873ca527016401980d1029a4a3e03380b7247748ec38a5283901a1d4a931c6bf251d01b636186bf00da4a0c922830124c60b54947c239056d49b635f86bb24d94916941806d0d861afc35d928f248a354493982d525230bf41db528fa51e498c6d4528fa50635fc03682b90d861afc18482d505fa0adc01292291a5a01f4947928d01ae35449268dbaa51f1afc17e82b7004248bc25c80c4a51b0b8402d86bf0d764904945c3b907614a0e35f86bb25064a2618083b6a50736ec941924b1aa14a0e941806d059a36a41648d971afe016c16f807f05721afc35d924507620ee49305287839649ba931c2f70d7e1aec93183b2a50b20943a7528380da4a0417b86bf0d760ecc036926325031b0c35f82d705b60bf493e527f85b649f611982b6a337123435e86bb094a37a46ee8e0500ba12f41f2842f24f2382c26785b30b6a466a93dc8230f7549e625e805d03de49de05b872d0e0a1efc21252758e9e209439552738d7e1aec17b83cd076501b60368dbaa45b1b0435f86bb245949c605b923b0ec149be35f86bd036501b6918806ca4db0f1c1d8526b8dfa1c54033524d8d7e1aec1e483b280db01b492f478f816e1cb43828741027501b692692511b2e01fc35f86bb01760b7418082f71afe36a415d82bd1aca332402580a103720ec41dc83c91aa201b41458c9c80db01b40a28153029a33a4684870781e2050a036c0d7248a016c10387610eca1d9c37e87050e0e1ca438c878f016e01b418c84db1c0949a61358743101a1dca933c13900ce499639e88230e291d8e3b18737904a1cda926d251249a365a931c3c71b75493603f92550772493435f86bb076e0b7418082f71afe36a402d9261a472381292fc6bf24bb1aec1db525b8e8a08bc135870b0ee949664168801904e200292bc775016e1c2c39852558d7e1aec1d852538d7e1af492152518d7e493e17e82b2a49b49146a88dbb24971afc35d924987920ec2922c6bf0d7a07940f39244a48f08bc13552459a1234b4921c0f9036d4906189923f816e48f63c5923b90461ca291cc0db06261e2c37e8729016e12f46f45237837206ec0de8ce9199248d602480a0a46713246f452318d7e1aec05f83b6a45f1afc35d881781760eda387c70f102d48b605d80e507c20eca915c25b23b148a635f86bd036d489e373864f0dc1489620292238b1e144a910c53d0d6908f611d823d0d39487e10c921d86660f8290dc095096d48660cb81c2a42f1bb435952158dda1ac2909c23700551c4e38987aa8e231fd438892118f660efa907c4f30a7a4832904c119241148360938514a4171c4c3d583be8f270efc1ae87ab10561e4a904c33d240f0da41a8520589e614fc901c59102361452900c07708c147fe19e812106a147f6378836d0d6947ee35d869f0dc147e607f80fd0d3947de3f187f70f3d1f7641587dca3eb1afc1c5838d06860ac219cc3df064b0ce419280c48bd7009401385eaa3e7090417f82b0a3e30bec15851ef8b1e18bc20884ac90531b4c33988291056204a8f6c5f123d71b2c28951e98dca1aca8f3c39906b5479600c80270835478e11a8233071d47861c5838f0466477e17e82b0a3bb0ea41c551db869603d409551d986be0d3a8ebc16123ab03c409551d1a3a23b4421c8ec4a3a71bbc35c51d1a38e3b5421e8ec2a39f208c3c5438f8d7e0e3a8e6c0bd237d1e8e41187a2a3971aec37586cca39302f411051c7889e10dc76451bfa37e14ba8e2c05f01c605d403c51c3901a1d0a8e0c33d069d46fe35385b2a37b03040154237846a08dc34e51bb899e122a8dcc6a30d6146de0718169043d46d633e868705f2134c06251b38b1612ca8d8c6f10d7146be35086b6a35b12ec27651ab8b32170a8d4c0e300be060c22b8078a34f05e42af51a58b1612da8d1c0b9044946862ac86b8a33f18cc366519d8d761afc5cd519b884a13a48ccc7bb232f208c3e945318a621a3429551958d821b142ef51939922158c64b519184b617e28c7c4fd09fe1a6c1a7918d84ca0944015518b8b261b328c4c2ff0565461e2348622a30b18cc8c1c58b0d994606234856aa2ff20ac414517d81fe06c28bdc4f709f200aa8bcc39506f145de11c82fb04f145d626f84e317f5) (ReplayFast.packedGroup 6 0x35cc2fe8c4c9787192494e806d24924acc925861d1786035c92a83c91a9d2f0e036924b0c3a4b6c9599249098e020432482e5253a49440f381eb25160af46a783c90d861b0434886890cfe183c5e1830f189a17fc66292871a512f0e35d8bc3178a18f45e6528b845e1afc35d82a30eee1bf43c5928b06254a0635f86bb06d60ec26a7c6c30d821a44344867f0c1e4b146a7525180b60b9435f86bb016e1ca439686fd0e0a1e2c3b892b907620ee41af83190c7a2ba2925d2db2566492402d806d098e020432482e52502494494c924b1a66079c05b872d0e0a1dc497d8c87051636546a985ff045609b297dc05b03ce02dc39687050ee21ca437e8715029a019c0028d950bfe09b2925d24b25654aae05b872d0e0a1d0409f5299a4a24aaa940d2db2566492402d806d098e0204056864905ca1b0c15c9281259a0b541458d95190e19b4069923f03ce4a649438d32a5b7492403680ad0c924a7496d92cd19e14b6e30e8d06a55f4abc18a4d078d861b0434886890cfe183c68392c58cda17fc62652b3815a33d494d925f01861afc35d83b1256607ac0f986bd0d76345c9628db6a56702b494d925f05fa1afc35d83b1077201b426386491b064acc65a92871a2e01b492f82fd1b06187492484c70102192417286c30d821a0c6d980db0cde4b6a97cc2bb1959471602191c496831aec5a28b410c7a2ce2924d29d249235b297bc03100cd4bc635e86bb03d607cc6878d7b258b4b149375249a53a1afc35d92f1249234c2978c06d253a19240568cef00b2131c04082e50d7e1aec06b81e7016e1ca437e878b1afa19b497852f59aea4bce3018ddea47f48fc18a52db845e016c35f86bd0d7630c496d86fd0f164bc6945831898cf343c2ff8d28815b4a740568c66a5df036c6bb40ad80da02b496fc60318e14b6e3948777016e066415352cb80960282955c0db1b1d1dbe03f805b045e4ae4151876f251b20943bc4d91842e0f82620c05b257102b6929806d0c924a7436186c10d221a2430b8d91015a0c4433f8a5a86230b9435e866f25ca0c4414e8c2b00fe4afc6bb8de11a464ae426592db0ee1296e35f92ab189902b66c8929d257e1a24348861724a601b432482e50d861b040568d0f25721db437e878b0d06348c06d866f259502b63618d910536296c16a8257015a4a7434486910c2e01b432486c10d0631049468a6525bd4bb631d8c2ea5bf1af4507809f090e4b3e061925ea51b01fc35f86bd1bda4b746ba80db0cde4a3461681991721296e94e86890d22185c03686c30d821a0c52a40ad8c924b7c91792811b2202b494e86890d22185c929864900da1b0c3608683259e295415e8cb9194e3304337843b141e4b8463c4a558d76295452d863b14b94bae39488230e394b4602680a49b2336449668c871b164b44974c43b1b1d364635f86bb25223642973c04101414b9635f86bb172a18ec5c74a0f8d7e1af46168b91032e283a970c0610d8a4adc03c816902c6077295bc6c50082010c0f04d9180da362c056929d0d121a4430b80610c921b0c36086831b1e19bc5f1925f086e10bc05d8d911b1205c495b40ada53a1a24348861724a601b432486c50d861b0435f86bd015a4a0492892e11a261a0c6c7866f185a2e440cb925f141e4b4c92581dea5c700bc1f2806b04da1c5400986fd0f76109a970d253015a10b494e806d0c924b3c96fc0db019a3302056c42d253a494c324806d015a4b4494f92cea5bb131c2658ddea5b71c140cc92d68e1b1f1405b870d0e650f963b687750dfa1c2c38a87c307c94b4694e92cd257e1a24348861724a601b49688648a5b31c1496bc72d016d4b4636186c10d064a9e94f82e50d7e1af49508d131b16363c64384cb0cde30b45c88199232b02dc394872d0dfa1c1438a87bf07cb4a9c03540ad885a4a7495f86890d22185c929806d0c920b9436186c10d7e1af435d80ad25a21a0c5328951189a30b45c88c530c86465422b925f05fa344c6c58d8903320f9405b84270e5a4b5640f87bea5a70bf46c151958d7e46541488d8305fa0b2415951958d7e1af435d86930d12492c1db9195018616cc29452d1885a4b3e95f86890d22185c36186c10d06369a965c6bf189a2e4414e8314a57f016c02e8d729b4f01fc17286bf0d7a369c260866f189a30b45c8829d062a1e2c37e87290eda02dc95c81991a1d369e6bb8de12572132c6d340ada53a01b405686489b4f1dd438587c3085102b606d80ad05ca1afc95f8da71b1e35dc17e92c784da4b0e11482b6a57f035c05682e51b4e4ae4698924b1ad94ae6117826c9b4f035c05880ad0eea1c2c3e18da71a82492c6d64da7885a10a252bcd9d0e03180c6d146498e02192464480d1257234d2405c1d5043d192694e806d259a36646b48d81045e4ad4177805b0d861b0435f86910d120a2c33f860f1b4e0b542ff826d0ee21c144058da10cd6295c32492ab853a2e42620c61d18814a6e36086bf0d764aaa6d1c3e708551c06380929d1ad201b496592cd1b02497c0618da325364b1a6d1c22f05de016c95f92531a2a4ad4177805b0ee21dd4382870b0e5a1f0c05b92c303de34d46d28da31b414b3635f86bb25214b2e35f807d00fe34546c0922905fa4b2601282b6a58f4ad4177805b0d7e1aec05b872d0e0a1dc41db82fd1b0208bc95f52c185fa0ada95cc6bf0d76)) (q (ReplayFast.packedGroup 6 0x2ba45e6839b16851c661dc86bf0e310c5e96686bf1a320c5c1dc871996261c648ce431786164b3468c8a311186345417186c10d8629841ed83171a264a8451e82d51a1e0a2c1178c7f0546034c3bb91cf06250c5e36088c3259a346453083db06be2d1468a830b0d760bec17f8d0f1a5a016c9318ae905c60e6c1cf88b3062e348a530c6bf14c1498e6968d150d821b0c35f8d230d062e163378b96968b4b34461830b170a2d146874b85a4c628f668c86c314620b5413e8d1694631aec35f8a3114792d1646192cd0d822e141dc83db06da230c68a92cd1a320b8c18592c3168a1db4411878b0626036c69152c3979a4b3468c86bb073631625e6c6bf17312e169668d190d7e2e145c4d2fb23392e169668b131a312d1602d86bf248e09ac9618d1294c32c4c5ab48c386164b3446186bb18de2c4c1938a3194c20e6c5184b138d762c4c1ca839b17992c4e35d8b45072e2c4a462c3bd0e271c4c3cb48c38d7e467451e832706362d5c4618b89260d230e35f86bb07650c2e966830b25a61a4436186bf118a230c68b48c5a33a1afc5c48b01118a4c0c5ab48c58d7e231435e8b7f233a1b1436086c307ba0c8419a8333172e06cc94380c5042e2e142cc8db7099e12cc6d984e116d92e2634886c30d7e230e14385f317110c2e969919d0d7e4b34978830b1b36230c97dc71916ad230e15c92fd1b02494c6798d9b26161b0435f83df16024bec1ac827d1ad10c2e98586bf06162d5c1b68b9886174c2c8ce86bf06161c661cc8b0086170c3418582b925fa494c35f88c7118633dc6c3930505760af46b78d59196e08bc14592d9054e323466e877b25b6052440f871900cd4c2e8ce86c10d7e0f6c5ab930796024c0e1cc8daaa5e3345c68a92d3259a346435f919d05721af435d86c125e202ec06193031a1a0aec1608d13194e0ad417f801b1a5a02843688d270b664c1c5cb830f16ae4c2610b83dea60f1b043618682a6074b4c9668d191a2a4bc435f82b904fa0a2c63f80d325fe343c0618d191a2a0b8c35f88c71186467435d8d13060e08bc153877b0ef2207c41287710f1a491c95c83990bf60c64334865ca5e30b8c35f92d3118e230c8ce82b90d760acc68982bb25e2343463f827d01a6343c694822f054e1dec3bc881f104a1dc43c6924725720e642fd85ff063234b4334865ea5a74b4c981530584fa0a046ac82bb1b354c0e9668c6ea60337142638dd2a5fb1afc97e52ff84660ad297ec2b525f3009491452d38d764b4c1cd839525f22f3297dc29b07a24a1c4058cb3057e355297cc6bb0d121b0497c86b318b14be635d836d18b14b4e97c839725f64b4c58952fb8d121b043598b42a5f31aec5a252f7a46a0f82978c28d0516345415d8d0c83f3036405b81f909d14b6635e86bf25b14b6e35e86bf005e00c465b8cdd25b303cc0e781b4a5a70d7c53a52cda4be4b1618292b385ee02b2955c305076d4aa61cd837aa46b037c91a4ca1829a0524667928719414a96689861d1a4148b6071922ca327464c63f529b8d761b0436184d324954a6634886890d764a463098666a517134c2d9528187ce005292ac309015a4946182925ea4971a1c331524981ba4b9a917c0f3245133369178ccd194206ec6534ccd838206f4666522f999e342c0df8caa9afb035c6a34cd199a2051c6764d638d7e0eda6a7c0610285341e69981e503ce344c9298cf08c8b4aa402d872f0ee602dc32282709a07208c3bb480b90164be46584cf987720c62662c81f0ee1310e6788cd5190e2f0e0a4813894ab034c0668c7890170b0415e8d528e171d94382c81f0e311bf602d92f68c9318746ba431180b24aaa056c6bf0d760ec4382929d00da192405686fd259a359c03f8d7309961a24348861725de33bc18886c30d821afc1dc83c91a62079c952867f1afa0a7433685fd17211bf66b984cb19de016497782e50d7e1aec94d83b124be0ee406182fd25e2359c03f80b70e5235dc37e866f0f160c62382c0ad00da192417286bd00b6202c918929b245e497c06182fd14aa122c00e802707c60fa4914870519f633e467884cb0c064ae43ba870b0f86109c2168435086231f4681818300f11c16950805b05ca360c6d68d17045e132c30181eb04da1dc4382872d1b66296e06d80b694ab202c5e18dae90170c44056806d0c924a7436186c10d221a24662867f0c1e0a2c96f880b14aa095c5328c42937b20ac3cb480ba5be4b3494f82e5101619b4972829d1b29202e940805b0d76314c4a889bd14b6190c6438d8b19e2365497d8149088234cc66a92e3249a0f2465880bb101533161888649253a01b436186c10d221a2433f860f198a358c966866d0bfe0b546a98a5b14a9331634886c30be64b3416a8cc50cda18e46ca82bb14a9331652e82bb1b16180c62143118d7e1aec1d880ad0d7e1aec1888cc5252233c2662c3111786192494e806d0d7e1aec6628d072522359a683cd0725a6497a683c6bd00b20b941e4925f01860bf42458d8b1a66009c1f184cb0c06035c0f3922908561efc95092d8998b1afc35d92911b190c465e18cc51b5e4a74662925f018601b432486bd0916009c9148d6d0d121a4430b86c30d821a0c1728dad0c063134188876e998b01fc0568649253a01b436186c10d221a241e4867f0c1e331468392c51a9e079c06b92510996379a662cd7d0cda) (q (ReplayFast.packedGroup 6 0x37b406a84bf016e1cb440f87bf27524ebe33385fb1bbe12fc9d6c057275710ec21453a980fa158c6f680d503de015c25f80b70e5a207c3df872b104a1de43a7872910461f4c38a80bd1bbe10ec51b82a1272a06749d3c011084928de02b8a36a72b06e436286c305724e5405080a7009a12b29cacded097e1b1435d86c30d7e12cc65e808516e6166427453938ac607bc03e9279273e4a069c98d8aa4f337b425f93911bbd066e0cc819b24f24e5418292811b994e5635d86bf25020edc6e65363876e371293cd36300fa1af49ca84d109160f8c9d382dd060a372493c8dc0a74f1b0c9ca86bd09a2121c36293a589160fa425b8023018a4e8e070876ea72b4d8c2b193a0a6c7158c35e86bf06ee4e540108023017e030415b9362a50301f435f83771b26482c17f939f056e35ec6f8822904660bb46b080331bfa015c06a84bb016e1cac41286ff250237929d0d2511b894e562b18377272a362c6ef939f8d7e0bfc15b80290d7a1344245539d8bf6495a9cac37703324e4e9c984c90ac601f436286bd0d864e442688487091600a41f183e9096e4e5406f9397018a4e6e17f8d8ea723015c35f8d8d1bda482c17f80d527214e4e264856300fa1b1435e86c30d7e4e4c2688487091600a41f183e9096e4e549cb8d8f27330bfc15b539780fa49e606a843b24f14e5635f82dd05c6031415b80e11b014e4e02b86bf1a8a36346f680d124160bfc9c8c2b7087635d411982ed1aba4df605b803326f94e3e9058d8ea71b0ddc0d2538b898237829c4d26d1b054e1e682856319fd4e169c282e91b814e169058d8aa70712ec7024703903e1c0a9c0d3251b0e0bac6e9536b89164dac1f48dbc8b3f1b442cf537f816e4df639488230e2a01aa9bdc48d090d4de602680a0a6ef052409d537580ae053409d537387d2122a9b8c05726d94dbe15192a51a5911de30e8476a64b0ba4992536d816e4dae39488230e2a015c9b4c035086a01aa9b3c4cb097a38129b2c6bd0fae1f6c40f87a90f7e1ccc21380b707c60f9c174936389163632983c5bb260d4d8617483770022004c0d2846f054d4d7e220919580ae46529aec70d08514d6e21284351bb929861f183e914c210929acc4010bed4d5e96e8de9098637da521c729016d28de002806a945728dc521839b14554d561dd8377146d4d4e36086c30d0d4d4699582e31b0d4d3e1179256a69b132468e523d816e0eec91e8318a69710ec277534986ee2dea9a3c32b05654d169a282ef05e235ba9a2cd7f05da374a9a1c60325714ac630192b0a683180c6bb533f8ac631ca92bd25704d94cf634886890d7e185c5c7533b8996350299cc22f06ee0ae41504b2f8d7a1aec35f8b2f072a0e645c14b0d8d7a1aec35f8b0d176e0e6c5a8533780ae4cda1d0c37707414cde0198066a66b053406882e124654cce2fd8666a663365c3ab8d64a65f1a243498532a65b015c947532b85d20b7c6cd526b80ae49aa994c02f006232bc96c8cd2a64f015c01a844d00d14c961788d96a6470eec18c52b1886a109a933c5bb09dd48ce02b92330fd61dd4135800f000a499a919c0570e361d1495844cd899a48ca597c6bd0d761afc597839715f149ae9358728a643131405b531f9b360d64679531d83ce49bc35e86bf036e03cc36281f703c6038407481b905ce08bc03f81390e7a1d0c411880d0ec21cbc3b98209016e09c42da86bd0d7e06dc00f86bb0972190406285b305f248cc705531b8d761afc98cc2f7076d4c5e5e487508eff1fac3bf527d8d7e355493e8d80a62b0be433352f1a62a34b23abc23325e113c60f6807d09e21f6c3d487330eae02dc0ce84c1262b0ddc6cb531384660b5a988c0f11a9d4c3e35f82c705654bae97580b6a61b2094985c72b016d49d605b927503394c1e05b84ef232e1ca2982c2f90cf94c0e6c083771b354bee1fe918ca5e31afc16282b4a5a71c2c10352cb96760e6c62952c38d221a2430952af8e0a1c82938c2f70765498e03f82a08f1b1e3405b523b85e60ada905c6bf05f5473e4168799904e1e628cec80d0ef9328635e86bf03661b1491480f303c6020c9298ca11996054c67547278f521c9a5e6c77f0fd61c925a2c0e1059a4b2a589c21b0bbd0bee11c82fb056d298621a8d1a94631fac38448c3816e48ec03447df803201040f181b48f2f49c4105478d901a1cba3bbc8270fbd0c5e9058796861734649298cf685470c2c46192cd062e494c5188cf70eee34f40f380591b361b1435e86bf036e06cc012802701e6078c5898d87054629846e9878d0972131c2458dc48f1b0b7c03f80d70f19298634486930ede134c299476f8d761b04361924a8547366c6c382df00fe035c35e86bb0186122c6e28a61060635bc3b7822f0bf60a8c32e87790cd24aba530cd9b1b0e0b7c03f80d714c2374a589d25319ee079c06b80590d7a1afc97e82b7013e030c16e82ff090e374c6e2808114c3131c3c6cb13247d1dde5188d9b0d7a1afc0db81b3250e009407981b9196e337403d80cd006e021c38f871d104a208c3c6877714c20adc16e82ff062a374c589c66f1b91298665b807b1b36361c16f82a3045e08b46b78d5904fa36aa51ecd9b0d7a1b0435f83b907be06dc0d99287004a03cc0dc8cb719ba01ec0668037010e1c7c412878d06260b7416f82b71b0d28c635d86c10e3229841ed836d06be) (ReplayFast.packedGroup 6 0x19360f7807d06ee193417a93b70c9a0bd417484cd00ae02dc93c872d0da2207c3df92b08c9b193406a8e050da24acc06a8de126b717f470052b38d221a2435d86bf27291936174864ca5634ac435d86c10d861afc3418da114ca2e7a958c6bb0d7e2e6c26680570d821b0c3418b9f0c7219bc9d58d9ca4f313341748057016e1cb440f87bf0e52208c3e986bb0d821b0c35f8de91b5238145098683173e46563388e0e8c9b133402b80b70e621fac40786bb0d821b0c35f91950da22e6c32686390cfa2e7a326c64d0cd24e828cac4cd00ae02dc39488230e2a018c6f48e050876374c2fd827904623594019806a9ba710ec8ca4b9589da4cfc0cd8dd3172a49e406980d51b920bdc6d0527983364cfc2768dd3172a1af4061848b07d20f8c16e84cd03de01f402b80b70e5a207c3df92b3033601b402b8dc11ade4ac46de4b958d7a030c24583e907c60b7434486910c2e0a6c26681ef00fa015c35d86bf07260ddc1839279016e03546f08e050da24d045ca52798d121a4430b86bb0d7e49e43688b95173618e41918b9ea4f31cb440f87bf099a015c9ad8de89ba7374c93c93a581a2034c06a8dc91b424d0e9398d46a4f313b40cd8dd324f24e94266807d03de01b41758057016e1cb440f8771268602b46b753a5815a370293cc19b099a01f40f784ed1ba601b41758057016e1cb440f87bf0e52208c3e98689267e1a4430b86c50d761b0435f9279276a4e945ca8b9b0c724ee49c9cdc124e635042ed9392a77310ec30192671ade49cc69853a580fa07bc1758057016e065c9d28a0ea76b1aec35f8a13276337041d983c71b594e9639488230ec24e948cdcdc1233649cc2dd8d40941f1aec35f8d6f141e0eca9d2c72d103e1efc9cbc603275949e635d86bf076e37228cdc6bb0d7e37041d992730772082c6a04dd383364cfc27681ef00fa0ddc8cd8dd2a4bf0fa407084b6a3371b4435d86bf17361a243488617172a18e45cf86c10d8619f26e9cdd301aa38126e9cd7f05d21a243488617099a015c05b87290e5a208c40f87d30f7e37a42668dd31c0a284e02b843b1425374e35d86bf172a285e3008e0e94271af42cc842509d20f8c246848889db1aec35f8a1709da482c9448d8689db066c50b806d267e13340f7807d0d7a497c27680c305ba0bf4179848b1b8235bc6cd83e90c06034c93c8dbc89db497c0cd8a1700da4cfc35d86bf233613b49a282e505de0ecc6b48a0f878e35b2276c6bd0d7e0adc0148489091a0acc15c86890d22185c26681ef00fa015c36086c3016e1ca4411871d0fa6286c9d884a5261e027c3418a130b32374c50784ed1aee180c6f04dd38c7618f49728197141901b60368dd2a4bf285c6c3925f0336365c6b382ef1b164cfc35e80c309160f8c9cb4a17a67e066c26681ef00fa015c35e8a1701860b7424583e9274a482c17a8d8b1b12360401a843501a64dfa9d2d33f0d7a285c061848b00520b7435f93a505e60ad49da93b781a603546d053b583361a2435e933f0d22185c24583e9090e13340f7807d00ae02dc39488230e2a4da43688a138d8a1aec36086c30d7e12dc341809f1426065c5cd8b950c722e7a509c6bb14254da602b8de926d237729d2d33f0d7a285c061848b07c60b746c59397a72e363a50bc19b2336285c90593a51b154ece36086c30cfa4e829d2d20b1b1e133403e81ef00ae4c9405b872d103e1efc6cb93ad0bfa36528cdc0d3019203546c78da1261e330250bc19b07264d1434486bd267e1a4430b84cd03de01f402b86bb0d821b0c35f80b70e52208c38e919b0da24e9415982b7057200a4244848d142e065c5cd8b950c722e7c341930f2762286e017808a942f123415c8057016e1ca4411871d0d121a4430b86bb0d821b0c04693b1261e027c3418a139436285c31c8a12a76333046578cb908764ebe3019194a74b066c266807d03de0e4c9a28057016e1cb440f87bf1b16359c30193ad1b1d466e03e86bd0d7e365c15982b7057200a411984891aca12348cd8033011633229d1c3d11b5d4e8635d86bf17361a443448b9f0c724e563068b94a72716ec5c3477b8e0a1dea0cdc19b18ed4d3e25d805707ce4d3a9b6c6bb0cce17ec25d80d500fa015c17480b70e561cb4412881f0e9e1de43df93611bca4d4e02b934f8876109a918c2b925a128de06980c91965066e0cd830505ba030c2b186bd146e37046e28dc909160f8c9cb4a3783360c0c17c82dd0186158c0f7807d00ae1af435d8a3718e6121c245848d07c60fa491885fb0cba19a49a78da11bc2375c06984c926d94d3e0f7807d00ae035425f9397016e3754394844710464a063e984eaa46307bc03e92311b4237846eb80d3099249e621a9194a46307bc03e805701aa12fc9cb934f1ae528de0cd82ff017e07bc940419b8d8a1af43619279146e1aec93c86630336158c35f8dc507664d4c9188324a4f3066c2b184d12741066e36286bd0d86066c2688a37a74a121a0cdd27905d24e8c2b181ef033601f402b86bb270e37b407780d5097e02dc394872b0e5a208c412881f0e2a1f4c3a787790f7e06749d78ded01aa02f46ef843b146e4e5415052798ac607bc03e86bd24f24e4c268802309154ea665e82d726ab0af49aa53a380c2066c36286bd0d864e4c17493a909a2121c24580c507d24e8c25b53a98ac607bc03e80570d76)))) (q (q (ReplayFast.packedGroup 6 0x375c1178035086a01ac38a88230df6005407680ef19ca34040a181651b654eee35e819b0d7631cc26785b30b6a122c1f483e3090e12346ad82e903da01f402b80b70e521cb4411881f0fa61efc9dd8dd51bc2111c27453bd8d7a122c1f48023090e1b0c17a80c501c246929ddc0571b12109421a8dd698e731cc9dd8ddf18e64eec9de53aba35a37a2948c3bb16ad46b634886890d764a42639cd5b05d207b403e8057016e1cac412874f0ef21f1c63991ad08e6377a8d6cc731ab60ba403e81ed00ae02dc39488230fa6066c6fd8de9253646b46ef529b8d7a1aec2d985b506064a6c9cec2f50d763784331866909de114c6f351ad8d7a066c35d8dfb0b6616d46ad82e900fa07b402b80b70e5620943bc872910461f4c1bb8d73045e0a9c2348de92716197433491ad1bc14e2e02b939ca6cf07b403e93aa9bf7134c6f44c739ab60ba403e81ed00ae02dc39588250f8e1de43a78dfb08e631ca9a5c43b1bd94ba602b8c65800e01aa239c37705d207b403e93610c3a11cc15382a5091a003c11682b9033a06e40428c5f18ca4b7602580a89bf7066c35d86c10d864ba46fd92dd1bee134c991c30324954b766ad82e900fa07b402b80b70e5a207c3df872b104a1de43a7936126ce0c0c9e284249bf74ba46ad82e900fa07b402b80b70e5a207c3b88dfb1aea4ae43008df29bf7356c174807d03da015c05b872d103e1efc39588250ef21d3c39488230f160a6c1c9819b0d7a1aec9b08d89258e4b742d98307084a10ac21f85fb0cba19a46d08dfb0b9a4c8c6a352e99ab60ba403e81ed00ae02dc39488230fa6066c35e86bb25d20bd49b38df709a6198c2d986691bda16d49a553679ab60ba403e81ed00ae02dc396881f0f7e1cac41287790e9e066c9b08d8925b94ba60cd86910d121aec9748df709a64a42974cd5b05d201f40f68057016e1cb440f87bf0e5620943bc874f03364d846c492dd05f2381296ec0570d764b1c21585fb0cce3812963c4d31c09362602b93ce9ab707b40cd807d258e356c6b8939f26ce4e2c6f44d719b1612f46c74d5b8d7a133c24583e907c6008c014839300ae1afc6c4920b273e0adc9a282f3016e1ca43968823103e1c543df93691ae2356c6b94d7180ae109421584350c0635c26c4c6bd0d76133c2d985b509160fa41f18487091a362c6c492e9086a1eec41187d309d2363a963d2c725ba4b1c17881ed00fa015c05b872d103e1efc9e6920b1b1a362c9e8d20b07ce4ba29e7c43b08494ba602b92e908494f3696393cd18e1356e396881f0ee21ca4411878b0e2a0bc402b86bf1b3a4f3c15c82b5004a08a4119826b1ab60d6499b8cfb028a050a9e7c2f1062a19bc6f053cd85e201f40f68057016e1cb440f87710f7e13b46ba92f504da004c21544ed80fa015c05b872d103e1efc1f38467084a10ec6bb446787ce015c05b872d103e1efc276419580fa015c05b86bf05e61d5c5ca82b3056e0ae4114819508ce377a656c0e70bbd119e39588250dfe1ca4411871d00fa015c6ad8cb90066119a0cac07d00ae02dc39588250dfe1ca4411871d195a00cc9e58d75195e0f9c0ca53cb80ae4e4a656c72b104a1bfc39488230e3a01f402b8d5d195a0f9c0178195832a021a9e4c2f100fa07b402b80b70e5a207c3df8d8d1ace362c9e3c0570e014b1e0cd92c71bee4e0c6cb920b07264d140f6807d00ae02dc396881f0f7e37a49e1c3e727864f1621d8e04a787015c212539b8e5a207c3b8872910461c546cb920b1afe0e4c9a280570d7e4cc4179822b266e0adc1358145004200941ac81431a114b1e0f6807d0d7a1aec26985b30b6a4b1c90583030cc6362c9df8669273636543dd844110461f4c2778d8ea58f4ed49dc93bf258d4f061ac9232a77f4eec6ef93bd897637829ddc4c3097a37b29dcc2e305da35a2963c4d303da01f402b86bb016e1cb440f87bf0ee24e6c6c592c705fe4cca9dbc6bb0d821b0c17f924aa58f015c35f8d731b160bfc963539b8d76134c02b939107ce10ac21285fb08764e6c33353b58d76134c348868925230be494853b381ce03129d5c0ef27430d641885395845e4e4e3019256a61f4e4c03e81ed06ee4c3a9c9c0d51bf92e7e35d86c10d861afc3378683173e4cfe31f8b96a61f4c3c7058de509960bac02b80b70e52208c396881f0f7e1cac41287790fa637f499f93530bfa382299fc2eb0d7a0f8c0098489054e12349d9863b09d54c3e6f2843b1bf94ace6bd8e0b0d221a2435f8de52563185c60ec603171d2e56179930e8337066c63b464d903e1efc38044ed8c0610aa233ca1b010e119c0cac1950029066e0cd933f09da2e543268c1d01aa49e694e8dc8983b13b40cd933f172a193403682eb099a07bc03e8057016e1ca439687311046207c3f587d30f7e203c60e929d1b3637046e48a13942619bc8cd864a983b066c266807d03de13b499f8b950c9a01b41758057016e1cb440f87bf0e52208c3e982f5183a374c36286bb0d821afc9da8b9b2726466e02b86bd08764eb431c92b0983b01f40f782eb032e30746e9cdc924da36ca60ec2f500ae02dc39488230ec2466c02b80b70e52208c3b087d30e5a207c3df82f524f21af421d8dd3183a4ac6275848d084a0f8c2444c1d8d121aec360863917d631bc62c8c1d24da154c35a52798d761afc2cc93b51b920ecc9a183b90415) (q (ReplayFast.packedGroup 6 0x32e45ca804d1b164ce4052472780fa015c25e843b0e4e46b49a292991b9a07bc93c52998e4e46b49a2843b097a01f402b81ed24f302dc396881f0f7e286a925cd67172a32ba632c6c10d8a176c05886bd0d7e382c6a8939b0b764d2250dc42508520f8c1f3934125ea37da393c43b097a01f402b87271b9a35bc0f78a1b00da4d14301935c943712f4058807d00ae13446e283e714364d3c5cfc6011b9d286e3de87bf104a207c3e3872d08e202dc24882e70f8b32dc5ca8d868e4f12f403e805703da1c9c9a284d5016e1cb440f87bf0e5620943a7872910461f4c38a81ed017a10ec25e80b100fa015c35e842508520f8c0038011091201a40d2819f091a05141bb81b909d24e6c2da81fd0c060884698472789a207b4061843b097a01f402b86bf033602dc17482ed2722359c1f38b950566109465782b90f8a12443938a1a8337015c395872d104a207c3a787bf084a06560f680b100fa00441f381a506ee4e42058c0b1274a065494e819a832b06540cd931b0159066e0cd80b11b8106560588195235a066c6e086bb0d821b0c240c3052495066e058819b24f21202507c6bb0d821b0c99144818336283c0588481015a3722240c19b032a12023ebc0b70e521cb4411881f0e2a1efc6328424890302c494c83051b91066e50786bd03361aec0ca85b30b6a02c403e8057097a10ec240920b16e601b494e8d871b360bac33784ef0fae1f6c40f87a90f7e1ccc21480b703322e7a5b9c30325c9120621d84bd141e1af40cd86bb032a16cc2da80b100fa015c6e9806d16d62dcc0cc80b724da12025b9c6890d22185c5b992a69ba710ec25e805725ca0b7418282ff1b0e35bc1178cad084a0f8c1f393411b8932b635d87bb0f86208c3f587d30eea13bc13686690bf61972507c0b1141e374a5b1c6bb0d7e07941db8d3c941f283c17a86bd03361aec0ca85b3277a02c435f93630162015c0ca819b0d7a1aec2d985b5141e0bd421d92e500da12f403e86c50d821afc1f384250f761efc411881f0fa61cb4274849108d24d0c05b819916c64f142a08caca687482c1758cb101c24f12972c4bd0d76198c3338669233317ec8cc4a0f832a02c403e8057235a01b42658a0f25ca369c3df881f0e5a02dc0f29389268634f29c4d2731b91369e26580571b4e0f8c1f3934125ea4d2c21453418d7a122a972c2ef1aed369e2658057268210aa507c0b1032a46b403684cb0d7a066c35d85b30b6a01f402b843b1b4e1204507860325ca35bc1759273016e07946984a0f80ae06540cd86bd0d7616cc2da80b1235a01b421d8da70902132c34486910c2e01f450792a6a5cb1af435f92f50c06122c6b3802924754a9e26592e5233310a48cc84ee8903132c35e87290e5a208c40f87d30f7e13a42128429091a0f8c24092f49b4f10ec0588195235a01b426586890d22185c35e819b0d7616cc2da807d00ae0f9c21287bb0f7e208c40f87d30e5a13bc27484691a0e283e0cc80b705ba0bbc5074d078cd21aec35f8b9b0c7a2db20cac0b10336134c0ca8dc1015a1aec06186bf01624ec40cac0b10336134c0ca8dc9015a1aec06186bf016206546e483b3078e36ca0cac0b1032a4a7463741958336134c36086c31a0e1a0c058806d032a0bac21d84cf097201f40c980570d221a2435d86bf0c2e369c30e926d016e06645b68b9b0c7a2e5a6d3c0571b3e4bd46d3526d8e5a207c3df8d898876015c5c84d078162066c2678d071b8a49b46d74d079a0e02c40cd84d300da065435d86c10d861afc30e8b9b1b122e3c31e867d172d362634886890c19341e0cd84cf018602c435d86bf26c612e403e80b10336134c036819505d6015c0cc8c73816e1cb440f87bf08762e461f38424832b02c40ca920b253a361a0cac19b09a61b0436181950d0610ec058806d099e12e406181930d221a2435f861708b60acc15c84ed03322db45b9c603173e35a25b6c6bf25ca2e42276cb6b00fa015c2768d9f0cde48fa5b5c2e505de35a222dc05700ca36046b38603254d0656058819524164e246c341958162066c269806d099e12e4061807d00ae1a44344861708b62dac5b08195172a361c6b3927305de4f1c683870c832b02c465b819524e607946554b618d8a1b0c041849109662d825b5c6bb0d7e363497a8dc505664b941d9832f17212d8635d86bf16da2dcc31f8b6a88b702c425c80c300fa1aec35f8199032e2d8422d8195172a361c1d983c71b050656058819b09a601b426784b9196206546574b618162066c269806d099e12e46c68d75032b0bbc0ca445b805e0f9c24880890e42207c3df8d88816331cc06a8de1033631cc06880c901aa33040698da126b60ddc06380650d7a1a4434486bb0d7e02c42d993c5235a4eec7028617090e351c6bb84a50b9a180c6eb845b16c14f1603182f5018902c60cd84cf01614eee8d68dd99bda381430e8dd8a6b733045ca8d8ea563365c5ca8cc8816331cc06a80c901a602c40cd8057258e37b46d08cc107ce2e546c78473104a1ef4958935b084d4ac606a84411c0111ce3a787790f8e11ca6ecc6910d121afc9588d7698e731cc6384d5b8d761b0436184c1264637a2639d3bb0d7a066c35d8c73099e16cc6ad86c10d86132c25e8e050df60c0c9de924a8df71af4267848b07d20f8c01380230df5375e21f84351bb11bee03e80571aee) (ReplayFast.packedGroup 6 0x1afc5af892b056e08cc0088d6f1b363564170937c802310ec003807d00ae4ee40084b5f89a202f4061843b000e01f402b86bb265602dc3948195104617ec3e9865f0cd213ac0cd848d1b8a366c248848f247e32dc9188dbc925713442cfc00700fa015c6c08d8705c600460cd80b6800f001c008859f1bc2167c25c84c309921af435d8dfd1bda4ef42d9459f89721af435d84bd09764a642d993bd1bbd0e7635e86bb0d7e0ddc3688b82853f134c6fe401198ea001c17a80630b3e00440f693b316c5004600880070d760bd46b140118b3e001c03e805700224e1405b872910461f4c14f839d1b82482c05886bd0d761afc6f285b31bd24ef46c5837716fe167630e8dde873b4a6c6f2429f80fa015c0038011270a02dc39488230fa60a7c1ce8c6e853f167c00382f500c64e742dd93b31a8100462cf8007241602c403e80570d7a1aec21d829f0b3a4e0405b872b104a1f1c0088d8700da373423b85b3277a3712008c72d103e1efc39588250f8e1d3c003920b016201f402b86bd0d7624ac2d993bd084a308c008938c925702c403e8e0b1b264c3c23b8df08b3b10ec00382f5241624ac2ce8dcc925710ec02b86bd0d7616cc2da8b728b3b02c403286bd0d7e364c9b6837716be37c214fc59f000e482c058807d00ae1af414f9381016e1cac41287c7073a361c036847726d637121cec59f000e0bd403193b30e5e20343f48597000e482c05886bd0d761afc63286d1170616741bb85bb1a650a7e21d859f000e0bd49058063016201f402b86bb0cc619a41ce829f276634f214fc597053e4c1a1cec00705ea167c35d86670bf6198c334920b00c64ecc21d80b100fa015c03286bd0d7e24ac1ce8d33016e0ddc0ca8b5f96be121c24583f908b924ae9b292668b3f001c17a86bb0d7e0edc2cf447787ce11da2cfcc6f000e482c495859f01621af435d86c10d861afc6f48d8b06ee2dfc5c1863b0cfa2e022cfc0070b3e07b45d9459f800e482c4959381016201f402b80b70b3e1cac41287c7184e373403684cf1b8a0f9c9534c27800e482c495938100fa015c05b872b104a1d3c39488230e2a167c21d80b1184e0ddc6d3c1a5000601aa613d20b1b26133c611c72d103e1efc90593d11b19167e49580070b3e2ece1408daa8b3f01f402b80b70e5620943a7872910461c542cb84d5087602c435e86bb0d7e167c1bb8b8326e22d7c0d081a50da237740dc80e9000603b41f4806919d212240a28051080a04b22cfc72f101a1fa4058859f273524ae2698a4f125631c2527c1ed03de3732495c07d00ae293c05b892b17660ba46d54bb3800e482c4958d82853f1b1436081f70b76176c14f4a4f9256134421d819b1b5524ae1408006873b34f41748d32853f1af435d86bf16f6309c611829f073a361a0cac72d103e1efc39588250e9e4d3c9a981951b89001e35d86bf2632001a3b4c6bb05ee1afc1d983c724e634e2003c00718dd09160368d6f0d7a1a4434486bb0d7e180c30b892b18562df461780c50c760bcc6168d87063e0a745274007800e091425c91ad0e4f37842658e04848b0914003872703da01f402b91ad268a02dc396881f0f7e38146d38de08e4f02c435e86910d121aec35f80c309a6133c9638de11aee37b430b860318562df4617861d072e18ec9e48bb3185a0cbc159424583da01f402b8007048a46b49a280b70e5e20343f48e051bfa07b4058859e848b07b400380b100fa015c35e86bb0d7e030c3939345016e1ca441187691bfa38143688b8306ee363c9ad8757056e0acc0178d5f04520ae4122472783da001c03e805709a237b46bb8de107ce0bb405b872d103e1efc21584e98c023802003c4e9000e35bc39380b10d7a1aec6f185b3235a16d40368dc10d7a1a4434486bb087611d430186170f7630bc61588230c761f4c2774de3816201f426984cf1b8201b46e2860307ce4d3c9538dd58f7a362641287c6800f001c274c4b9097a13049d540078e4e001c8d6934509d124ce17980c489d31af435d91ad00fa07b402b80b70e5a207c3df84750e5620943e3872910461f4c38a85b30b6a35cc6f4936719f6148c6f1845109d2123449984871bbd24ce058807d25d2124423b8cb9172a362a23ac0570876286a003c1ed0e4e01f402b84d3099e4d1405b872d103e1efc0038d731b1235d2003c07d03da015c05b872b104a1f1c3bc872910461c7426780c301621afc499843b1bf6377c6ea847508e218740039278926701f40f68057016e1cac41287c70ef21ca4411871509a6133c05889331bbe37549748470926701f40f68057016e1cb440f87bf0e5620943a780b112660ddc9d381a4926701f40f68057016e4ebc9cd47278e4e24cc6e05299897e3792499d2990e4e02c48d686bd0d221a2435d86bf1bca37a430b86d1185e2e0c61a89330c720ddc61b8d8b05e64d0a9a3c057016e1ca4411871500d6001492b53438d7e0acc198c33101894ce60738220a5334a6463752a788ee11c46c38491172a32da94cc72700ae02c494c92a6a647013405152a7818602c435e86910d121aec35f8de51bd2185c3688b83186a30bc1bb86391b164d1c61b529983da12e4061807d0d7e13446ef8d7305da02dc394872b1046209438e874f0ef21f1c6ea8471000e4d8493ccd8b172a0acc65c82b90115375617680bd00fa123424784911baa))) (q (ReplayFast.packedGroup 6 0x2dfc3314c278c9246b25bfc3372789192600386890d26134c5bf864918472d7c6914b7f800e134c0fa84b917060be402b876900fe0ba405b872910461c545bf4649800e134c26886890d2619246908b5fa4a614ca324cb5f2416001c26981f5097203045c182f900ae1af435f864924a606dc01280e901e609e42fd934f01621f04174880d19e233543a193768c932d7c905800709a607d425c80bd17060be435d8d1305d21924058848d091e12442fd8d1b194e197c026832b01492d7e00384d303ea134425c8b8305f21af435f8c231aea1c3469082ed00fe2d7a611c00709a607d425c82f90d7a1afc61181b7004a0adc61382e918570bb46b34c2787ce020421d8b8300ae49da611c00709a607d425c8b831a1e0bb40588bb38c0234a25c8d26f036e007c0798b0d961a03125c1c00701a2032406a8d4719824a1c6914b81a6ee33925bfc00700ae1af435f8d1d24a606dc67d80f319be2dce0188b6b8292019a5afd253036e33fc07493a0961b038407381e2942f10ec5af8068925749ec38a46fb800e1af435f8d190df6361a3b4c0070d7a1afc68e86fb1b151c3600386bd0d7e34846c686fba59206da0fac1f103ea34149298d268c93020421d80570d7602c405b85fb0e52197c4118669250102c602b80810e1a4d3a003c00701a603546d080b1000e03443b444e99ade01b435e86910d12185c6e08603185513266bf8a171bd111d650b8d7e8163001c06a80c901a602c46d08dc926b60ddc05682811b6502b66f086bd0d221a2435f8d7709d2184c5be4007800e1922008c3bb16a1001e23a80111bc2001c05684b9141e004426184c91bda1bec6fe47d7965e2c3223ac4750c911c9e1dd8b0c8c9302b4008872689034ad46d44475815a001c6b884b9276d02b60038475015a494423ac0111b9211d42408011000e02c41bb86bb0d7e1af45c18b7f0d821b0c341892b1c0911d623a920b0022363a240c0110fae01f402b8481000e11d49059351016e1cac41287790e9e4e3c6e48011000e02c403e8377034a068400780ed03720a8415c82bd057633946608d5f141e013c05e80a088eb11d40088de088ef19246bf4475802211dc00380b10d121a4430b86bd0d761b043618d770d0638143018475185911de00884771bc11f5e0f68dc888ef11dc003932b002201f402b8d771b9208bc0f684e924ad11de24080110d7e35dc6c78dc905da0bfc15981ed057211da2cfc60f185d12060038c6a8023001c36086c3002212e425e8d5b0d0e12f42608de90d7612e4961865c88ef01f402b80b1165e4902214c6bd0d7619bc3688c3680230044638419b8d0e1972008c00701621af434886890d761b0436180110d06066c94e92450c2e10a42768d690c0611d69768c2a8337001c36086c300221a0c0cd843b0162015c35e86bb08ea482c5b5847703da293c03685b30cde10a42da919888ef004423a920b270202c400386c10d861a0c5b5819b087601f402b86bd016e1ca43958823104a1f4c3e3848100da361c337847709d64dec6e24481802211d4905938100fa015c05b872b104a1d3c39488230fa61c5405880070d821b0c3418b6b033610ec240837716e5120635e86bb1b2e19bc61b84ef0da216d42d98d9288eb001c36086c300221a0c0cd80b100fa015c3488689268a185c22d80b703da01b42148d9a88b71cb440f87bf08e910a633784ec832b1b443018c2e8023066c00386bb0d821b0c24080070336283c35e86bb002207b452785b30b6a374a008c43b000e01f402b801126561f5a008c007002206549dc82e11add0656008819b087601f402b86bb016e10a49cf82ff26660652214c07d00ae02dc396881f0ee21cac412874f0e52208c3c5871501621aec6b38d87268e01ac2fd8003000a19740d2826b0cd20e5418c4011800e366c6c0939f0021066e00380b10d7a1b04361845b2416066c94e868316d610a40f68a4f00da361c267866f1b8a187461844298162001c22d920b03364a7436086c30d062dac9c0843b00fa015c35e86bb016e1ca4395872d1046209440f87150e9e1efc2cf8b7306ee01b43378c37186218fc2144b73816201f402b8da696d71af435d86bf260636a45bf8b83125718ec5c0459f8d821b0c34186bd0d76361c6c08d970cde30dc61886d10c7e364c9a784cf1b19066e06186bb0d7e134c5b980c30d761afc1db84d1000e01f402b859f265602dc396881f0f7e10ec02b819b172237122cfc4d108b6482c21d859e88b7001c05886910d121b04361892b0d06185c22d81ed00da13b433792cf1b3513b635e86bb186e30c431f8c2c88b7001c49580ad000e24ac276845b053601f402b80b70d121a4430b86c10d861a0c21d8bb316d635ec6b78d7f099e0ddc93692f516d92ece14d800709da02c45b58d6f073a35fa5b5c07d00ae02dc39588250e9e1ca441187150162064c9a3806b0c06000c03692f1034913b69a28b6b2489116e361800701861afc0c9843b1256116c15982b704660b6c15c802900fa015c05b87290e5a208c40f87150fa61efc5d98c2309da4f0c6fb4c2388761af4244848d094a13ac337936888b71a2434886170d821b0c341845b1b2d2ece6b4927d1b5208ac9e5492b81861aec35f84d312562dce1db8a4e92574b3c4954b6380d62d7e38a88230f761092495c4d1018610ec003807d00ae) (q (ReplayFast.packedGroup 6 0x2da22dc0070546482c23b80570e52208c38a845b0c3a2dcc66a445b8e52208c38a805716e633a2137c19b1862494c13781f119f509be058813d03364d1461886bd0d7e06dc07987c324a6269409e93450162066c618845b04de119e263938284df4bf404086bd0d7e06dc07980e90f86494c02b80b70e521cb4411881f0e2a1d0461b846704de4ca46778b6b19a509be0408057016e1cb440f87710e52208c3c5871d0572001c1518315248218e4597925704de11a4002822b06b2022c67682c91945119e02b8cf319ae2f0c6b4445b8d7a1afc0db80f301d2494c22d859c833704f405880070546066c9058b7f24a61f0c613932516fe1af435f81b701e603a49299357000e0a8c02b8467010202dc396881f0e8211dc322861d26ee33a2322c05726ee335223bc6451a11119e02b8d8d19fe338c03f81490f1d0bc66cf8d810c3a36a20cdc13d0162001c9a2819b24a60bc40fa898708ee2c32178c0b1027a4d140cd86bd0d7e06dc07980e9004a1a2492987c326ae1aec34982f10e1a16cc29785cd0a821514650876908764d2c7028d770102119a386c13d01624d1459f819a85e31afc06182b70e19066e34486910c2e4d5c00386bb0d821b0c6968d151a42343c301819b0d06348c5b6866f073e314a0cdc6030102001c68a80d326be34a209ec0b1027a283c09e8a3724a6261c058813d146e494c3e186bd0d7e06dc079876f05fe03a49dc80570336359c6778cd31aea01fc0a4813b0e7a1d0c411880d0e2a1cbc17880b6833704f435d80b10d821b0c0cd813d0d7a02c451b92530f861afc0db80f30ede0bfc07493b900ae17ec5af92b900fe08bc3ba938b0fd61c6c3a282f119fe0d6409f42f189760bc24c7ccfb131e337a5afccd5131e33c251bc00718c126966ba8cff19c6263e1ac81492465261e00386bd0d121aec34981f103d207d467585b31187173429747c381a2034c95d8a368c934cac9a88d8085e32e0c6bb8d0119ca052437e413d8162134c59f800709a607d45c184b900ae34546908d231a3a0b8c0408c728163001c15180570d7a1afc32480b11a320c2c03681b725b6009c0798cdd029204f403f82eb0c3a37142458dc10972133c5c18dc91b9a10ec0f988c2827b02c437d82f31b0d02c632486c50d7a1b0c17880b124160bd45c88b7f090e122c92f93c481630bc400386bd0d7e02c409e848b1a3a009c0db413d816219249a282f1000e0a8c02b86bd0d7e30c492981b7172203a407982f30b3a1f0c30e8d7519fe338c1178359029204f43a1880d0ee64bcc13847c3a4a6363467881f108b5167602b8d091b2e35fc0f8835924b630da22dc6bd0d7e06dc07980e924a6001c15180570102131c30e8d6719aa33c40a4835902721d0c406872f016e03440648d33250e32c2058c649268a0bc400380570d7a1afc058848b0052009c1f192291a5a343c63384cb08561f0c3f587752476001c02b92b91a2502c617886bd0d7602c42d98649268a001c15186890d26116c9298b910a5e0bcc2a285410b9a2e0c650859d0ed210ec9a5861d1b1d1da635d86bf130e26941cd898e8b3b328492980070546015c6848d971afe35441ac931c88b74d5c00380571a5a343c6908b7f0c060f9c3ab842b1a1a1f0c11587eb0eea09b2058c6890c921a4430b934505e2001c02b86bd0d7607d4058848b004e0f8c1f492291a3634b46938c67086a132c368842712ae1efc40f872d170602da058c6890d2602c45af8768816319249ab800703ea4d14178805701aa02c49298b9105e6167403f845b016d02c606a9357000e34b46878d210c0602c25c8c6c50d7a1afc5c84b7f800e4dba3b4c0071a450bc61788769161b030c00382a30d7a1afc96384cf1a4637b40db861d004a0adc6c747698d120bc400386931845167634486910c2e364c5bf8b0c85e3030c06086490d7a1a4434486bf05e2167461881b7004a30b22cec00705e216740fa8649268a2f422cec0c3000e0a8c6fd84cf0b3a1da25e8c0d50972030c02b86bd0d7e30c492981b7004a03a407982b71b1635cc67d8cdf00fe0d640a48bd08e1b12e400382a300ae1c3403f80b70e5a207c3a08c370c3a35d467f8bc319c530de02b8d0919d22f0c6bf470d8972030c02b80650e1a359c678808106b202dc9568c429863001c68e42f18d121924178847701821af435f81b7004a1a440618c2d8c1a09e223bc6bf01861af40db8025056e03cc0749253000e0a8c59f84cf08ee309e0f88d0919fe191630e8cf088ef4c9406a84b9000e0a8c02b864516fe01fc05b872d103e1d0423b80570c0634246748bc386b22f0a322c6890d22185c06a84b90186015c35d80b11bee35d43868cff19c608bc03f8644967f494c997464586b205243228b3e96ff365c3018d66961b1aec6cb8d6719e21b441ac8b3e85e3035425c80070546015c69682f1161a482c95092a5099e07d405b87290e5a208c40f87d30f7e466a586c0071a5a0bc421d80d509720a8c6878603161a4a942678a16961b001c02b8b9525c6329a50bc0071a5a343c30186890d22185c17880d50972015c35d81f51a4e1b444ab80b70e5a207c3df93ac8c93001c36286bd0d7e0be45c186491a32372493781b7003e03cc58680070616346435e86bf036e03cc66e814925b6015c25c84d11b8a37041f38a168c93192461386bb05f2) (ReplayFast.packedGroup 6 0x4d5c95f842908ea35fc6bb84cb1a6111d61ac8cfb1a1211dc301933c88531a2434886170d7e2c0457f861d099109160d2936f001602c40038c871b0e359c678805b01de0d6409f8743101a1dcc1448d53045609aa0d2c00b0349080e1468daa834b1a2434993b50a65002e95081a500164dbc101824487c7382c36286c107c5091605680e500c21b1434886890d821b0c3498617048a05a423a8227236e10a42da81b9256e4b84144842d0be6116433e8143004e03a407885150842123427383770b3a3712273d357257e19140ce87510e9e207c41287bf0faa286c2738de70cd637a223ac0e500c2119e19080c4848b02b407286c50d7a1aec36084671b8a3704122856308ea3732233c6890d22185c072806106ee119c6ba8ddf1bee180c5b684d586460312233c6c50d7a1aec360846708eb16cc29185de88cf0ddc35d86bf08ce18745cd86d12565119e34486910c2e37a4705856308cd0f8e2ed84751c09080e00581a5040602b40b480bd09aa169411383d1066a36bc34486910c2e0f8c2cecd6f1b9201b46e792df0c3a19ac62643e38d7e0ddc6dd861d1a0e2e5a101c1a5001612e405892a1257e0f8c6ba8ddf04064e546fb43e38d12002c34892a1034a02b430b92bf097202f405886bf0b3a35bc6e083e300da0f9c30180b70c3a1cb42748b8f103e065c3df8a0d084e10b4970459d86ee1674322cdd91bc116761bb86890d22185c95f84b90d7e167430e8473171e209439580b701b234c43018d408b3b12e405e80611afe354411780d9016e1cac412874f0ef20a8415c9237033a03a40768ce902c6050a265c0d9261a11ca23ac6bd0d7e0ddc1ce8b7b0b763542233c6bd0d7e0ddc1ce847516f902b600386910d121afc6428c8d192232741bb861d0c2e3074647400b80c20be400580e7018a002c07382f9000e1a4434486bb0d26134c0568c7f0a52119c21440ad89a6002c07380070d121a4c26580ad192e14a421483d11b6d132e07380070d121a4c6488529274610a60b48227236e150497040ada57e12e400580e705f2069405892a10d221a2435d8563015a209439587bd0fce02dc21481690b3616d41138467866a116e309865e8853158c95f84b9000e324c64783e70852166a056c56309a612e407386c50d821f1c0ff8169015a37246e083e708e21234248848f196e36f402080a523520c9c2ea8226815b12e426981ff0f8e1de43a7856301ce0ddc9b080ad016a068423882b9037212449738c5e83ff001c62e400b85f20184058800703fe31fc6918d0b01ca036400580c483ff07fc8d6429f81ca03120ffc1a501624a8425c84d300160f8c10181ff1a96036414f42039bda03646a241ff86ee0ba495f86c10d8a176c35e86890d7e1a4c2b181ff16f6209429487bd02e226441018d411a8e0f9c214c4e508490f8e6e480d91a7907fe3a785630d7a1afc1bb8b7b034207fc63142e9800e320406c8c92834b001c643828d1b0502c605882e905ce35ba058cc2b1b0d002e95f84d309724a8400380b7001602c40d2826f98fe0a3468b41a589724afc05b872d103e1dc426981a51ade37045cf92b8834b001c3eb9193051a36bc2b18db68337158c3eb40b58542003c11781a51aea158c6bd40b185f21aec19a8035a586197a005c72f101a1fa425c8d8d1a26363c6c98d330ac616ec2cd4007800e4b1435f925d000f001c02b86bd0d7e02c40058d191b360c2c92981b70f86009401380e901e600d46e2848b0912370406184b909a2133c24686fb056e4e040368dcd00fe07cc26580b6806b001c005830b1a321af435f81b701e633740a480b10f864b6c1518081006a35bc9058d870c92187403680b5265a07cc6e6813d89a6283a05ac4c31b8100d6040800700160c2c68c86bd0d7e06dc0798cdd029249bc0dc80b10f864b6c37e8717104a1c7c01a81e71a7a37249438cb70922022201ac0b10016001c1858d190d7a1afc0db80f319ba05243e186fd0e2a208c39e80e900ae04ea005c0b1000e015c35e813d0016482c3248035033602bc05a81f5099e4d04243898707c60fa424692530a46345468e8d2d1bae109469187bb232e119a0cdc6bd000e1a2435f8693033609bc68e419b8d7a1a2435f869308b6066c21444cb80ae1ca43968823103e1f4c3a0846717023402233c43b0cde13aa214c00700ae10a222dc00700ae494c214cd15254234b406984cb016e1ca439687311046207c3f587d30f7e203c2148a61268110a60038d2d0996345406986c10d86133c69186831a4e284c214403589a2283a005c13d000e015c00580af016a07d42679341130e0f8c1f492530a46346c68e8dd7006a2d8a005c0b127721af400386bf0016367468e8d7301a6494c0db80f3131d002e058813d0d7a1a2435f8693001609be929819b836e009c24584cf0a65002e9dc819b000e015c6968d151a1e319c26580d304de4d041f48d1b086a4d1c1f2800b04d909be00384cf142e348a0cdc00700ae13449cf9341004e0fa49148d1b1a2a34746878d13006a10d4069806b0e2a208c3b68bb3257104f600382a3027a09bc9058b7f24a6309c09e826f24162dfc35e86bf036e03cc05887c324a64c940cd805708b633fc6718d8d0062052403f926b016e12e46ad8dec88b704f4137920b16fe1af435f81b701e602c43e19253264a015c040845b08ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2d415c92e7246a06e437f8ce2897b36346cf8cbd057a03341508779104a1cac05b8ded097a377a386cd8d06ee001c6488d9f0d8a1af435d86c107be35141dd870d01ba010438c84d3099716cc2ef805f09951c6635e86bf16a21aec5ae80071922017c36286c11be216645a984cb0bb11c366c68d9f0d861afc9d446fb841627ac4f3876708da1e32349c72f016d09be36286c30d7e0b5c0ef826f06ee1a4c37d85631a964d5466146fb8d7a1afc5a88a3b07760af465546938d7a1afc69a8cb31b4a06f42b189e084df1af46c08cb11a66364c0de83bb0ac6279a008c0070d7a1afc6438c891902464c1bb80108407002c10186fb04de13ac2cec6931af509be37d8d6706ee002c6b4820300be1b1435e86bb0d821afc1ef826f1a62037402083bb16a2158c2ce8d7a8df7002c10186fb099213ae26984ea8e0712ec52d44eb8d221a2435d86c10d861a1c309865c8993016c9dc81ed099213ac1bb822f0d2637f425d870c8d27132402080e30d8a1a2436186930ac61c0c14582d5014a12b48d485288e1b038c03e8da501b602dc39588250e9e1de415082b925ce48d40dc8ce70dff03b40ce44eb8082038c02f93b903da01f43618d811b26363c06d84c50ac602dc381872903020a2c411807905aa1f4c21680a51b2a123433884ea89931b1435e86c30d7e0b5c25984c906ee1c3437f8da11bfa0af42b18a3a8e1b1b0c16b86bd0d7e32cc66185631476202c14587038d820f6c3eb46ff8d7a1afc2488a3916d20af42b18da489931af435d86bf1962364c6c7856309911bee005820300be4ee436286bd0d761b041ef826f01ba01040d0859d89a616cc2ef84cb8a8a150403c41a181ba016c0f6807d07420ddc117859d0e5620943a7877905420ae497384cb037206840ce80ef270d16762748da11a8e37f406b932089d312ec05b80db01b234d2265c04101ba1b1434486c30d264b9c05292e1095a115c29443a18d821b142ed86bd1b0234cc6c98d8f0776158c2dd8bb084df1b0400583df0d8a1af435d86c30966077c13784d3048b16cc2ef8523048909be36182d70d8a1af436086bf0bb60e841bb826f0ac627845b48b7b16a228ec042820119550e8636086c50bb636046588d331b26363c24883bb0b762e9a101d3b903da01f40038c851926321c644805b01b612ec1bb822f016e1cac3978825101a1d3c3bc87a505420ae415e82bb18f2320c0258203246a037c63d80a101da06e40ce420386ee07b400386c50d7a1aec3608c8104060eec26985b30742177c1ac852318f910a67028cc909222ff21f1c61d17110e762b1839d07c5091636286c30d7e12cc0ef842906ee022c26583591aee34c41228cae89971afc6758d01048a328a214cd8f1a66359c6588cf1092206f41ac89d684df1afc6618d4b1bfa09160de849113bd080e36086c50bb6001c35e86bf2326325c6498c810b762dea045c6bd0d7e2c0457c846915e9002e005800704dd002e005829b01161f143ab8d59007235bc02d8203260201b46e2807d0d7e0bcc15b82291b820f9c301824519ee03bc00a86ff104a1ef46d142459ade080c0368dc10c061a243488617000e3234005829b0f8a371435f82f3056e00940108b950d8a1b0c0a184b31b92058c0b4849103c233344fd41958d7610a45a0863f0c722d22045c1ed00fa080c9a2800b172a4d5c0ca808b1aea33fc6f68cbd019e4d9a045c6c30d8a2e54259875705e61afc15982b9056e01f40f682450d121a4430b92bf04520a6c04584cb09d20a346b644e98d861b1425986bb06b234046518cfb09222d84301839b17fd132e5ca829b0d7610a4274924b099635da214c6bd08522cb2274c6bb0c06378465c84cb89222c7c31f8b2288532ce42348b1c811701f46848e0525624cc46f480ef011509169ab92bf0489065634482030d22185c9ab92bf0d7e002c17982b7004a008415982b9172a1d5c14d86c50d860654259824501ca0a34062814302c605c40b485a503c233346dd8429249635e46bb8d310b7a27e42488dae885336b469c8db31b6a180c2de8a04832b080c35f800b05e60adc21486890d22185c00386bd0d76321464e8c8f2326065464b42038d7e002c17982b7000e1a2434984cb09a6080c2748c7e8407002c26584d30d7e0bcc15b80070d121a4c1018c8d09d310a429944cb8d7e0bcc15b80210d764d0c331420380fa080c00582f30d7e0acc15c82b7172a1d5c95f93b5277e091421484cb1aea33fc6f68cbd05da0d6407784e7819e0c42265d3b5257e01f45ca86bf05e60adc11482b305721d5c26580ef09ce158c19387d689cf37f46f28d611986022e1f380390922033c04580150e061c82265c6c30d8a12cc35e86bb0d7e4e1c6808ca3099312445b48bf907362c6a122c007048a3242214c02500421a24349814302e214a2122c007190a324c6418c7905da00e424880cf03334bac045400b8d221a2435f800b04064dbc0f68dc51ade361c036861d0c2e3704274860303322e3a101c2031a324ed40fa4203a76a293a005c007001606961018c8c80171a240d286910c2e09149b7800b0d7e0ddc2148d7519fe37dc97a835915fd10a612281a526de002c05892a1085111d64e9839913b910a61bb847508521a2434886170d7e13246bf861d0e3235b41e88b5689931afc1ac8cfb1a1211dc60e447586ee) (ReplayFast.packedGroup 6 0x1ca441187d3016a345c0c08d290ce2082a05acd1903ea345402d8d270dfe1ca4411878b01b60ee405a831883370044690800b1a324ee468a86c107be342c68c8d0f0546066c2368726833702040cd80b51a45066e06b81e900b648f205ac6711a5100460088c6e815b0bfc333401180fa002c00381ed277202d400880ad192235d46cf8df71bda016c26080db0cde02dc39488230f161f4c0cd87190417038c02f821f044e4adc2da820a833733e46cf40ad98da002c05a8011015a1aec0cd824518d6131c36086c30d064ee40f6807d000e1afc178826f190a4bbc6bb805f01c60604337821f044e4adc2da8079085a13bc3ed87a90e661c0c464839712bd09be03e81ed00164ee405a8011015a1b04361868303360914263826f18d60bc434a86910d120e7407181810516087c113860f14ca1734358830d03aa0d541b9430d80b607b403e86c30d7e0b6c15a8a5d04520c3496f9256873b016c26386bb000e1afc94f8c93016e19bc396881f0f7e0e7406f83a118fa0d64581839716910e860038c9300b6131c0b58c8f044e0f9c30184270b9a10dc64a439d800e324c36286bb0d861afc63c84b309222dbc1cb8c0485e31a44344860f14ca2f12045c6bb01160e5c591426f801602d400880ad03360914178826f1b060c1e35f837707c509be36086c30d0609140d080e300be131c9dc81ed00fa1b1434a86910d120604145821f044e0b5412181b9256e16d403c842d0c1e29945e28a5d061a202c052848d095a0fe495f802b016e03a439584f1104a11cc6c74245a77207b403e8da91afe381402d84bb01b602dc39488230fa636ec06d8007193a038c02f8181043e089c70792b70b6a19c4105c079085a13ba0cdc6c10d861a0c9dc81ed00fa1a4434483db033631ac3078a650d760db462d86bf04160e6c99f8b6c84172cec31f8b408343001c35f8c8719260ddc30e8b8483370ee435e86bb000e32746d48d7f1c0a038c14584bb01b6359412281a119920ae415d92e71b2e085c1ce85b2815b02d400580ad1bee37c43688df71b3e35d434886890d761b04361826e815b02b405a800b0336082c1838d7b0d221a2435d86c10d8619fc3078e090cda17fc5e28b6d072e314a183c6910d121b0436183068337066c70540ad816a002c34886890d761b0436180ad1aea367c6fb8df10da209be33f860f1be619b42ff8c52815b1b0400583db002202d434886890d8602b413783a11af60c1e33f860f060d0e86137820b0d221a2435d86c10d8619fc30783071c1219b42ff92cb16d90c1e35e86bb0ac61b442768c350c7230ba137c20b07724ee40f6807d000e1af434886c3193a35fc70581810516016c2b185f316560d646848007193a017c35f8143004a0ad415c9260848b359406682c10341082e6d48da50ac61b446d48d690d7a1a4434486bb257a167a056c00b0022001c056859d190902b600880b50016082c26480ac8417001c2648c8684070aec51d41a19afe016c92040118d82002c1ef80b5277207b403e80070d8a1af435d8011192235d46cf8df71a8a016c1dd80d70406082c6f881a10082037426584b9090106866cf8d4501ae01f436286bd0d7632f40ef81a1037a030c4f789eb0b66190c2da8796841735146fb81ed00fa1af435d86bf099a1b4405b8bb716ba1ca40cb88230ec2082c2dd8dec8407367c6a283bb1bee1b041ef86bb0d861afc6c6837716ae2d7431d868316b10046360800b07be02d4008824504de0c1c63193b907760e846bf86910d121b0436186831aee185c10143a181ae0eec0f6807d0d8a1af435d86c10742131c22d804101ba132c240c05b0d7e030c15982b92481116e0f6807d01ae016c26380b70e5a207c3df80070e02323a1d0c3bb03da01f400386c50d7a1aec3608c9d00820374265839d80b61afc06192c705660ae491c4307a77207b403e86c50d7a1aec0ef81a1018616cc2da83071a62354499d8cab00b6033405b872d103e1efc3808d40860f07b403e83bb01ae0e7465781bd10d20c1a1cec1ed00fa016c18381bd1992131c05b872d0c9a32e2183c6bd0df509be00586c107be066c63b42458d820f7c9dc81ed00fa001c36286bd0d7632246b48d35090236a40cd8da5048a010406e826f09950a8602d826c84df016c69a86bf01860adc6d08d9d045203649c9424580b607b403e8cb3019602dc396881f0f7e295a0d0c6c30d7e49fc15940118d82002c1ef80b5277207b403e86910d121b0c18382f10342017c00880dd018a12e434192bf0c2e09141bb86450e061cac412877904de08bc2398d7e84df1afc153861d1aa20eec8ca8b58848b365c6998d8f0776080e3378bc48023002c05a86c107be0bc436186bf05ae31a41d0800b016a1b041ef82f10d8a31a400886bd0d760914117805b06ee4ee40f6807d0972080c412872b09d21912101c37700fa1de423982a1057a33220d0c0070d7e32746438c810c3a0ddc9484011801602d436083df040609bc00893b903420e746bd42f18d7e0bc49818b88816b002c05a82ff0d221a2435d86c10d861a1c22d43a19a624d5465742038d82002c1ef83a0816b002c9dc81ed00fa080c6ba8d8d00b608bc1bb870d097a13ac1bb8d7500b6367c9dc81ed00fa37c405a88250e561bfc6f64719830236ba37fc0db097e02da05ac0071922038c03e874f0ef2)) (q (ReplayFast.packedGroup 6 0x1a8490a430b808e46a2183c06322ed0bc60038c9685d3001c64a42a3800e324a138c007192109be0038c8e84db001c644426b800e3202123c007191908a60038c9a84171ba436642078c5e1b320a1c06102d6050a101d2d300cd07fe03081610e0d07d603e80ed037606720f4c8190f09069606986fc83430f54366862f06be099a0cdc63305a906562a391b8827b1bbc2a091b881d3174c36640cd8b9a088205ac5b309f615f2047d19d0ea5022e3f587a6806b1b241ed4015a636002a008c8230e99002e00a8daf001600546d5400b806a002c93781c9250e02040c99253002a0a8c360801107b606543eb846d08d2022c905864919ea01640f8808f04fe202c6ab8cd9196a00f40668198811f004400a8d988117002c0c99253002a0a8c360801107b600d494386c50d8604f4259819a806b00546d5800b002200540fc808103260a8c36083db0fae11b401a920b04fe192404586491b3234e40f8805901ae0eec94b92408117020492992a3034900d600580150d8200441ed81f9006a494c0c982a303424ee409e80b50fae11b4114805f0d8a1af434a86910d861afc93781b7004a03a407981e306a2037404f82670be2101c03c814519ea07c409c92ad01150056008800b24a6001c00a8c911b8a367c67f828505164ee402c8d751aba0d64115826b0eea1fac392808f250e49bc65e81b9016301ec06682c10072021a047c00b002200540038c91050a35d41458d5d045637149dc925319fe01641ac826b0eda208c3c58d9f03260a8c36086bf07be351406b83bb15e20c4c14e82b925fa363200ac1930546494c35e86950d861afc04081ff00be0a1414580b5002a4a1c071818124de06dc16d81b90392006497e835500f202c40f4808f101607d41dc8217147a020435e86bb03e2080c92084b9098a11b42d98d7b06b228b2101c6910d8617cc0668caf06b228ba0fac6890d82089c1b985590d61023e05886c305b602d404086bd1ad2335c6598d551b024c7c01e82bf045609ac516877508d21fac392808e83d333bc6798ced1946332c405822b019a00dc04380b78e42207c3b58246802b494c05a8193006a0c2c6b78d3d1b36373c6ac81e701ae48a411582e10102064c15180e901e6337401e80b724ae09b42358014816f18046e040358d820f7c040819305461f5c236846f24a602d49dc81a50d7a1afc0db80e901e600d46988d2f199e0d64115803d04d6005600a8a310ee900d635e86bf036e03cc93781b903e24ee492980b5006a035c1dd80b724821ca415c882325fa1d84103814719a20aec66a4035816a35a466b8d55263e08ac9348034834b494c6758cf319da07a406b83bb24820ae415d92fd19e10656040926f039206e49439253000e322463e8a5518f231ec171805903e200dc0ca80870e3e209439587031925065600382b9057a4bf4643408b810213a405b8d7d1b4100d6075814702710046003801105020a0c64540118016001c35e86bf002206dc01282030162069435e86bf036e009410180e7250e064c1519253011604f401a81f50d8a1b0c259820a806b1b04929819305464a1c045868903f21acc34882890d8617cc09e8321066a00d49618daf0d8a1b0c25981950851022e1e8828d0115080e35f923a83eb1af435f81b701d2007c0c982a324a61b1436182f9018a12cc25c84d303ea066c6c68cff1bda32f403f84e68337066c3eb413d827a33d20fcc0071915022e3eb80070d8a1b0c6428c9118fa0d6423484b30115004600381a50016064c92982a30d82004414683dd03f22e5436286c30966080a0d0c1a10fad07e60058011051a0a2407281f8848b03cc0154229808608a2105c20b1b5d08a636286bd0d7e1f7a105c7d708ee11a404583591ace18746bf41f98d820f7400580b11b5e1a4434a82430fae017c92980b503260a8c36286c3010211b423784691b0633d40f8813d011612cc25692d9008235b411792470eea1fac39887090fb2082c0a28079085a0fe401580e9002a07e4667803d1a5d07e60fc8db284171cc43a280b7027203ac66780d919c900d635d803484071f5c6d781a188d233d409e808a833711a4045413d86b235b2045c08b161102d602c805b19dd00460c982a324a6001c35f8c851922320463e82ed03d20d640088c9d0c3a321c17992f9056d0046040805b000e1afc17c8c9305d212ec05b872d103e1dc40088271045208bc15b8c868023001c64d8601191d002e003800b002231fc1428d168023002c00380b50016482c36086c30336082c0d0828504fe0f6c16a8daf040604f4008420386ee1af435f8d991b6e158c51d82bb1aad068610583770336002c905800703420914101827d1915080e0038c890d7a1b0c35f8c8305aa080a122c007027a464a0d0c0071912324436086c3193a1a0c0d0420b8016482c0038c87050a360a0cdc00b0506001c1408c8a816b32341428daa80230c1c6dd400b8d821b0c00580111a32348468a93b90102066c05a8d230976036c1058d2d0d0619bc68b8d2d1a1e016c0038c7f0d221a2435d828b1a1a183c694822b0bfe314c92b839f16d9082e68a86bd0d76348c06d84bb1a1e016c68c93b909a616cc2da85cd1a4a34741f3843725ca109417f8cad045e344a05ac19b00223484040800b1a4e4d3468c81f51a1e016c9dc8d15000e31fc69180db0dfe) (q (ReplayFast.packedGroup 6 0x17c2202c7d1010201ec28d83f5080a1274483485792aa14f448d47838a96215a24cc9550b0e1af43c186cd0de2237437789390ffa255c24c807d00fe220c460839706fa1e643d683bf113a08144c8488392aa161c35e87830d9a1bbc49c849915e201f403d81ab19491fae17e83b48f071e0c4a887fd12ae01ec03f86c7128a18c451d8883101213a44a78579105e18ec16187fd12ae2554184830f11ba0db41ed83930da91f7e27a85128f07161c35e8a648933161c35e895509321f7c4a844998b0e1af44aa87fd12ae01f4040807f0f061b34378849911ba07840d588c1072e0df43ce84e914191e0e3c187eb12711e0e4aa891b0a9e293a24cc9550ffa255c040807f0dde24e424c8883013e241c3fa87c9099a283224cc9550de22374377893900f601fc18782c30f061e1c3ee84ed128a126448d4af18b0e1af43fe895700fa020403f81cf129e29944a88a050c76201c27687f5120e2bc423d865d1a552bc6807903105fe197a532c9550fbf1bb43ef86cc8fa3246c53286c90fa21e32532c95514c31a8c358895494b71af436647d18fa2296c48d4a5d8dda1b3252dc411128923d631486868fa30fd403d8081120e23d448d849d0fa215dc081807d00f6071c43b8423824e227220cc419003a108a52ac6b10d1617ca47ac8f514aa246a52bc6990bed29563fe895700fa020403d8a4f125a284c2c78589120e24e426e89d70fc2139c24d4a4f8b0613d428a4a4389ea146251ec39706f928ee3fe8957010201fc3148a0d12a128e61308354946f0d841ab47fb8356078224cc7fd12ae01f4040807b0ff6275c49685830a320fd4205841111ea241c26e84989463104428c49eb93d62812517c4f30a2d28b612d835694371bcc3664a1780ee0642509c4f30a29283e20885f6941b253c502c63b0c4527ee37b821707b927862c389e093f3178c2f849eb899a1f224f3c7f10b7d27860d583e293bf102c8f649dd8bca00aa4ebc5990ad11fee03e808109ea1fea4e9c6f5066a0f824d2c2fd0765264608c8856931f1bd43664987840a17124afc1250a311c1e2f287068ffb1ff43728954925713d41ce48c9835621a627d83e28663169c2ed431f863e0cc23fec7fd123520ae32b86551042176a413c65701891ff63fe89390b4e202c412c5390ba9208e29c85d890430854062481f824e0d5240cc30f058520460f4879c901f096c1a7480d80fa02042b5480b8b12246a402c393077d1ffe4de87588ffb253c3fe807d010201fc48d86250b06201c49684ef0ad51ff63f586bb0d991fee2b5892c8fd71fac3ef89508fef08cc15847eb8fd61fb23fac08100f61fa23f6c08100fe18944a747eb810201ec40384ed0fd618bc4a247eb920e1fa6270849a8fc701f403d820103891f7e31489448fb70bf41c283b68fb3139c3ad47d781be03123eac585073d1f4e243848b07d246923e7c3e70882109e213892b00d51f362c681e28f9724ac03447c79ea2180c7a147c58b02162c0d8801901451f0e02080a28f7f16ac3dec4fb0739177607c81ae896b18cc25a45d78bba1b242eb47bb81fa0cf40d747b982ca353a384c69d046e1c223dbc1f106b204e23dac4fb0b0216841ce47a99a9e148c0c847a781e607240d747a58b221b323d0c2f706751e5e2d385d48f2b1cbc20d43d787ae1b323c6c4f30a251dbe0ea876e8f13195422d47858d161aca3bcc60308760174620457f8e2a12fc2bf47758d4e1ba42d384288ee70594095477185f20cec315867b0d991dbe0b0821e8edb0184062476b8dd611aa3b4c58f0d991d9e315918a8ec304b409980f5069d1d7e29d84f324491d76397841e8e171c2c1044757837e04123a9c3cb0d991d3e014841c8e9b0c14330474b82764c5c0cf471f8e3e1cd23a1c743075d023e0ce808f054d1d261d883af0d4e1d0e182845a8db30c1436c83b28e831b7418283b48e7b0c14062473983ca06ec01882028df7019c38a92950df51cce5e4813a8e6315f41df472f87da0fac34e42d180960b4425580a48e5b0c1436c83b48e570ebc1d883050e531ba435385a708b51c9e38a871fa52a04ea38cc6ed0d711c3627885be8e13099c383c5e300550f968e1813e833301ec0cc405d80ba0f92381c1e725251c062cb932e8dff0bb49b346fd8d7e478237dc1e726e91b8e0f393348dc311448e346df8d7e4772035c05700d5019e02b806680d3015c034419d80fa06720cfc07d033d109e02e8426810f01ec043442580ba1092215c05d085504fe02c813e8277016409d413980b204e2238c08108e1022603d8088811b01ec046449789c2125a153c07f054d0a9603f82a4834701f40d1464d90421fea324c8210f29191641087488b3f209c3e5459d903e1ce22bfc823148515f63db87b48af71edc3d045798f6e1e222bbc7b70ebd15663db874a89e31fdc3fa44ef8fee1f8a276c7f70f9d13ae3fb875c89d3206440244e790321f32266c82b0ffd132e3d4881089931ea43f644bd8f521ee2240c7eb0ff9080e0688057040507d60f281f488ef164490744738d464882237c6bb244d11b602791da84f3018c13c446b8d761b821c5c6bf0715116e35d86de88531aec37143e38d7a15e21d0c6bd0af50e7e35e857c873b1af42bb407980be01e21c8c6bf07210e3635f838c87131afc1c443778d7a15fa00ac46500290c660b29310861b) (ReplayFast.packedGroup 6 0x1cb43a0819d054f15042ea42a58b1a14e40d1c4f32419067618283b50d4e1d04396808d06e600b410f92cd044e1cac2c689231056031432c819d06aa0c6408881c902464714299838f09fa0c1c015829305560cea0cec72d0d9a094c12d8635060a0ed4353872d0d9a1d043198771033a0314268865903460e3c37e830706aa471414941a38392072c1aa84af00a61d720cec06100c60304299866103031a5c309402d8d1e0cf4016408d844e0226351894e80d70f9c261843f0f961092007c28b06aa2542001c3c90d1e2c04016833d06e6000c00781a300fa015c1e4869b0d1e00b419e8373068a050c046834307060e041ba81810d3202ec06383b5011201ac29987410b4e088c0dc82a51f96422c86d90ab03d603bc0ce82e7045e1d449418693011e33143208c40854b0a940ce861b0ea24b54297853d052608b47c88f8d1f0a13049cb42a59f863ef47e682e709821de47e440898d1e1a6c13c85330d321a3c3a0860c80d70f241b980bb076a1b9436780df018e02f40a1808d005a0dd438d87410b4e16b411181b900d60a940f58088854b3efc77c8fc705c21202044c05701de0674399861b2506054439182a5005e0222152c19d0ea2331494180ef00fa3d4c7908f2905be08bc62086930c82023a044c087057a0b048618f8b20ee14f4116406b837201f402b82a7005e0a940f5819d0ea24a0c94287050e4601ac044808709ae0af498582e105ca4222152c52f0c2e151c15286851fd23fdc38e8fc0854f0a9c297853d045a0a4a16fc2df05c23c72153c1b903c2164c24384cb033a186c3aa8eed1dc63b84775877f05d608bc30e82a689973bcc7788efb1dee0b7c11784c10cde1874153864b09961e0230dc0ed0c351c6e0a185328c370524399422d809e04c2007c00307921a6c3478b01005a0cf41b98345028602341a183830d32003c11380bb045a14ca240c02f057a08bc0438bcd24c50a963388453005e01ac38d84810c3508b61da86e50e821ac42a386850c1a09e411690152006404c80c901708a6180c3358be2845b08b4152902d206e40e421c86010ce22f8a152c2a5205640d438ec6030cde10ec5f142a58cda17fc5f184530882409a116d00b200e4014804866f087617f45f1400f87921a3c5808b0880070f2434d868f160200b419e8373068a050c04683830302000c0078e1501be068e4a78226811b039c17b8227076a150c2d3852c805b0ebc4c880118176089a007c07d03021a3c1e4837507020cf400782270446031c06f81b91c26387470d8e2300b207ac0ce82df25061a4c25f84c11c4a1d04713400f87922c0a001cb010d1e0f245848b0114ca0604347869b0792089c11180b90176031c07381b9076a0ebc1ba8381067a0d141a183730286003c0d1802d00063914749819d00764a0c39180888007031c15e82df011a000c931822d0e3a08bc008819d1c7e09f4720402d8172031c0dc80bb075e0dd41da8373001e068c152802d00a6022438e8d03002206747228e3f05be08b20cec1eb01de0672152c0b9018e06e405d83af06ea0ed41b9800f0346064c041852f0a6614f43a0813103c21b2c2c982d7054a28ec71842a5857a291a0d1ce431d0e07ac077819d25061c8c046808905720b040168037007639ec01582671c5e3a2c2018130801f06e405e80b90326020c246800f1d22124424a8e8f1d160fa4015848300a22bd2007c6e50346003c16f82eb1d361b7429941a3891a0af415f8e991cfa124424a8e971d261ac40ca83e900a614f420d400f891a031c05e800324c60a940078005010e1c7400881a3033a158423481eb090e3932001c0c70efa1dfc9418725010e00b40018037034606742b081eb03de38a472981310a7a4732532c18107922c6c5868227044602e405d80c701ce06e41d7837507020e0c1a283431cba399c72f8491092a0af416f8e651cc229941f4877f00561c94016808683031a3c1e480e30302089c2a18991067a0dca58dcb0d0792089c11180bb018e039c0dc83af06ea0e041c18e5d1cbe0af416f808d179a2992586c68f07922c264c8833d16070dcc4a7c543129d2c06347869b030a05ac2974affa55e021a57cc2fd01892bd62c381e095e303f40db4a65845a498c72c822f04fa396a3c7c0590f1d1dee3bd926294c308bc9314a3b9cbe387474c8e451d363a1c03e81bf01da07ac02c84c105d649d2399c1eb0e661d440ce4a0d80a600aa116c22d057e498a0c0c68f0792038c0c0822712a20cf44c8c3af07620c142d389578dd2116a4aac5a7076125461b986a3129f1bbc358494581c6060c03c4939870a0bf41d7492d8fc213a431d861e923703840524907853a18ec85c48dd8b26027c0f148c1a2fe1b4a2aec55d23a522762e084f11061220e1b3835090ef0db48d8485782320d42405c253069d1ff6090836106a11fb62c486cc8f071624289413381e606ba097c133003204ba211c63b0da910163f688070f061fb440388090aee01f403d842310ee071c08184ed0ffa24e4405840512351e0e275807b084621dc03e81c512aa215c49c81fd0f051ff6275807d00f6108c43b81c7020613bc3fe89570102275c48d8a4f1259215e4aa854f1235126634792068847108c49c89550dde215c53044239236020403e87fd12ae126449689d70fc2139c42b8591084610123e8c5130d2e)))) (q (q (ReplayFast.packedGroup 6 0x3a1475f8c6b108e106c2af8145109216cc373867d18ce1b7473486ff1d69211e21c843b00be210421684371db610bc75f8c6d1c76310c63180c1017214fc63786f50dce089c2d98847028e2122637c05f087210dc21d8edb085e3afc285842d18d60bc43664c6b8046005c31586290839212621c843b00be210421684371db610bc75f8c6d1c76318c62182f1017231ac42381850442157c11388490b220f543664c6d82fe143c2af4c6b83ce1584075874b027639a439f85731b1211c47674c69830a089a42dc0c10046216a238c3e708e1319e00f918b03610bc6060805f0d761af42d982f098cb217c7168e11037a38aa42fc85f1c2e06fc72b485f838206ec70a485b8c561212421cc5d1d41210648a885f108621042a3853d11d602e40a28227003e005c42d884718c6051c009813106ce109e02f8ea108723a9a009c05f1c7610e471a4005802600142134c6380c2017c72a84391c95216e030845308763fa40a69066908f017c73c84391ce5210642f88470a962102423c843108e217c58186ed0a96216a423c85f18c6152c4234c638a8e217a630c6290be1317e19783e09093214c42d84dd0c562122616c06100be30b262ec43b088e43ca629c6312395310e02f8c3722c6114c7634c37887610e476e4c1d8c621b3248ac6a316a1217e48a884310be307402f8ed90876457a60ec6a318852fe6030843b1fca0534831485b90a6138c42d485f989a307448a80b900c2017c00f8017108e217c1b68367044e2fe47d98e7702921a8c7bd8c370261307648a8371183a443a48ac91500c20dc460e8530922b31343518914989b017c2304c318d4630da421cc310d46210c621cbff0dca1ac248acc43186e2452621cc3710992ffe060806117fe16ca61bc061186b13cc2974915922a14dc4754c3180c2210c2984c1d8182018435c86e50b661a8c5ffc4fb0a5d217e05c8061028a217c60e815102b22ffc7d64c1d90be051405c80611fa605345ff904690bf051405c885f17ff46c4113485f983a018402f88459d4a053c723484397fe210c2a3885f108930b65e68c2d1c66018402f8c2f828e391a616c061179a307602f8e6c979b2f340a681531eb92f367b881491f592f0e72781471c6d217e06085b30d7a14f42908c2d10be1abc1b68bc30b0a30743664bc3828a008c00b841b185e2f0c5e688ea97870514030814d17862fe2617c05f1cea3b547618ebb08662fe260ec0bf0c5602e4319833b00c6017c1b38c1d052530b629081450172089c1b6885e908b14f442186a3108a217e0a280b914ca089c5cb48458a8e210c02f885f1da60db40a2801f002e30bc4228c2c985f01847fa8fe71f6a11045fc4c2d829205347be485f828a02e41b68226908b0d9c09848438a962104584884310a62ffc42f8535108a0e64386c6d70e1a20c2615c3990dae309e1de8c238afa20ca420c3671081307600b80210c5e18cc1334c058b0e06ac0ee4bff974e0d9c29e889097f323b44238205119d2f460a681531ebd2f3682e8bc5889a41aa5e1cfe3176f11047f74bb387520f7a5d8c5870d992e9e34f91e8973f18c41308b9b94ae0d3a5cbc06100be3f44751814d20892e5603182a18bc2184a02ec05d05411e4e0f581ed0f252e4634b869b04852e3e07e80f503b92e262c381e2970b16442894b838082037403c47898dce1e225c0c4a516ff0fa424145718ae206da5bec4fd07e21a72342c0b907d2014401546818d021b1c3424b7b8b0a11ec3df474b83d603bc0dd81470e9528ee26883f109091c7637485390efe1c740ff8a3a96e720845af4b6f89d21f825b6c69f0d612dae35f86cc96d3193c5b1c6a508b52d8637b86cc96bf16342ed4b5d89f614ca5acd2590da52d5e496856496a30db45324b498d96077c0ee804901492d062f085f0967f0d0408a83548acb16642b24b3b8c72187a59cc633013e0b5a597c3fd081e00aa596c399077d2cae02680a896471a845324b1f84a60b4a58ec25306ad2c6e37885570d6911be352846e961b0b047914b098de22c0e35186b29603137c3394af58d421aca532c6f10d65291e2a186b8947713cc2d386a70a59264610d83e092af45fc36a49518c521b324a7c593096520ae7b88f65037a3b923e7c54d0a251f2e36582d68f031aa4297477f8b1214e4509477d8d96077a3bcc4f10b851dc62a586e506e21ae23aac4e90f391cae0428f088e4b130c3e746418bc21a7230dc6410c363dcc0df8f108c8319047fd472385120f8238ec5a70bb11c6e27d839e8e0b07040dd8f088c971a8c2a586f10d6919067b381c11e01186e0dd81bd1dcd04e69939265027108fe11f82410d39135e34e8241071d132e242848b0903161443442eb86c20abe08e8356833b0e140d7408d84660aba016c04500f1003e0468227043e06740078481005a1a9c4ab402d8e560dcc152802d076a02fc18082f705fa0e3c0e481a706aa0964125825304b600ac26582eb0de61a12175c2eb1889132e35485e70c1d0bae5ec8c21149a2eb460f863d05d512061b982a5005a1cac2d383b505fa0e3c0e483550703096c60a42eb861e1864870400f811a0dcc016821f044e1cac2a082eb0b4e0ed417e838f0392003c23042eb8a821cac2c682eb01860ed437485d485d70b7c57c838f034e050c29842df80c214c20cec21f044e02341b982a50b1a) (q (ReplayFast.packedGroup 6 0x9bc0608023002e076436683d50b9e0a1c2d98e9514261b9c469841b013e21fa01bc05f00c2392c07580371cc607ac38f8756806f00dc02f80611c9603ac0318e81003e06c40db81b9020e1cd42ce92950e421edc09d8ead015e0e140438c9b1d1932ae29a8061149e14c42cb85a11082248a3abc0370ead329e083859d0ea1329634b851898e339c473a842f1ce5004e63880131947017c6518eb91d8611147644ca380be328c63d8ebe994710cc2178ca180be3b5264ec4451d85326e15e82bf1d2a0a1c73f4c9780c63256354861298f710e463d4c93885e3afa648c59700c24cba371c3590dc51c2e0a6870b00cd263e50d898e98e33244226844718e2456a648cc710026323e89f84532289003e1e4800e98e718a45a04c71888210ec21a801322952e560a68fe0802710b42138b9518e205fc287801f002e04c41a68023083e31cc0098597191d31c66498c9118e232521e9c3d30d99325602f8e369927324402f843b087238ea648c05f121e109c5ca80130b2e10b4011801f002e143c639817f083e04c41a68c8f990617ca646c29d22f1322631e86049907018434b868b0a65320631e84e587321b52213c05f1902109c2728ea2884f320421d84269903017c75083c7878e43ea620c69b0d1e14ca5cac0130b2e0b7a518c0bf0dee1ba41da4615818202fc0119341249a002a2e3c05f108e171a009c6151462004c4234a31802631fc30a491f85ce3102469c8d3061e247a423c43b088210fc8b4483d83e24f0230ac01300be4744764805f0b8f474476d805f23a210dc76a42f18c5a1b32009c2f1108e004c02f8615107a3b74009884705e2185441e842d0b8e172c518842f00be2e5475f8c738a1e322a5cac05f04521b32518c61505e2017c00988471daa20f6216805f0046005c21c84331d760a8c7698ea30a1e106c64585cb02fe31ca30ac2f1108e004c216805f0046005c1378ec31d423b1c0bf85cb0c2a11146478eb88c2b0bc402f8ec885e3211c009861505e214e421a844707ea018400f8017146245647f1817f0b9a04c40969061069a06e4068814d03ce320c83f42f180260bc40bf883d08760f1a178c8470c2a004c64085cb000e10b4011801705e2323c5ca42f18026211c30a8c810b9a172c64485c705e214e40688007085a018400f8017026204b41a681b90d9a322c648843b1fba323483d4c9181a201847ef907d191b079c6414c8b8046005c20f862f08353226003842d0046005c6438c8b0a1e107c20d817f1911322e822843b2085321e82d843b20b93206003842d0046005c6438c8b087632048a48c8d191f143c20f8c89083532360bf8179209132062e98c809917008c00b914321fe4194287841f083605fc2e98c898c5e31ca643c2f100c2007c00b80d1190e450c87f8fe70a1e05fc0f38131025a0d340dc8c832101321e21d844122d932160118017083e081c20d4c838e164cda178c007085a0184011801f002e0514178850f083e106c096862f2316174c2e58c81029a3f9c21d8fec990341a421d906485e30184640843b22863f742e682f0990345247ef85cd029a4172423c615108d31fe63f845108a6458263fd15708aa456a009c05f0026243e71a890f1f3d211e42089408027004c21d8c708027017c0098e368c2b017c2da81d70c2a211c71b4c7d8c02254a423c5b50c2a075c02f88471d8531ee2198eba908f18544234c798bc217ca63bc6970d1614ba639c01f002e462c096484783ae017c42391d11da9211e02f81d71d4610b44208c6d1d7610cc76a46158c2a211c0eb842d18e6456c22a844d22ae2104636913e98eb1bd45b54c73886a11046398dda931f263c6344c73887e210421688470c2a31b422081d722d118560eb861518e311047d3461583ae3e7a308c6150d161842637c58f142531a605c8c689887115421f910097f311048884b95a1e6110487c4a31a1f6242e21a90f6908f075c41ed0fb09cb110488541d780be211c0eb8ea1078f114c88042ef85de3ffc0df8f1485df07040dd8f0483af0bbc2238451108e136426e84e509c610b44208061078e051451881d717f231b47ee82f1829a416a0ebc2f1108202e403180610046005c11082270392075c1ea83c912161b3441e841d1fba425488b86ff2049242e366862f0c52242a518c3c705de114c4238061146205247f44a31908e0bbc487c4531f4120f6315895c878f0bbc42384e5078e20f4229845100c23fa48b08fa1030a00c407586fb20cd20f6420885c907313cc2c78a308e971aa45ca43c785de114c2288847108221740bf916085df211c26e884100be0bbc29a85370b7a243c491885d1ce6163c0bb8a1285df0bc427184dd108e017c763883909b213947628c43028a05fc0c28e351ce6017c0308e4b03ce03ac0318e81018202fc3c782ef05ce0bb41708ecb1d1a3ab474a86dd078e16cc1d98561070a1d2c731483980be0304040807d107220f47608e630c5615cc2d986e718cd310e423805f00c63a040308e4b09b2139405c8c431ce6088411383c91d5a07c41ac82ed0dfe398c0e581c91c3e38d403d80eb0621310e2168841108e017c76280611c963b242228eb918da38d40a3885c909318cc04f84b6908f138c423884112b9211e217843b087210dc26c84dd09ca10b417888410182018c02f8023002e310c7538edb18c6) (ReplayFast.packedGroup 6 0x1c0a385c80d11291c0e8c3889e8dff223c37dc62f113115e631488988587020403f889f0c4a20242bc807b00fe0b0c43e863111311b863508b508d5b1a9c3b5465f98de107232ec3d10449185634c86128b9b0cf41c5405d89a20bfc3304005800a01722e5c4d30dba16ca2e3c6a709f616b4294457f8b5a21a22b8c5890a29136e30c8c4489b310ec09f44c989822f9431c8bea898318f431d8be0897f178430642d185a2474225dc38f058a1bf2213c2d11daa1b8476d42d1908e31fa017c02f05a103fe07f857087cb03743e143c7808603c40b1812c833313d41f140cf819e13040cc43a58bd200aa18ac6f50d050c461c783b685e308e48f842d181922bfc033426f81fe15d40db426b81be1dba118c4cf0ae616ca105c0f91a9d080e2c681f38de60bc20ebc6a90c190696118827883031974061865e806f164c0f1401380c2004c02f803718c6393a01bc0370026018421d8bb6802700dc0c0843508761104009914a833b163c28c41818026328a057c62f0b1600fe35d820a802707cc216819d084e00dc009803f015e052465081810a7a0694031805f18fa3a0a0d2c149085a0604075810300be17ec10181a503ae39d476684c307ce1dfc031805f1d0631a41e4842b1d5e1f040f8835907c9080e02f820303d639d20d2c149085a060428581a50d9906060118017083e1d2c0c042038ba639d20d2c05f0c2a09aa0c0c06300be328448c86011d0502be0ce82030a7a0694426403f834a004c0a3885d04de16d4009814703ee10b40d2819d084e018401180170d5a1abc4208597192214f4299841b191613ec63386cd007e02bc0c0426f8026051c0d2819d10a6150c00981470407069442e41f3806e017c21d8439193107ae1ea8c6883af030401184a309090696213837106ca228a057c01301d602ba0cec5c7006d0606081805f10be076c41f40d9830214ba069c6e70d99022e1e285c5010f13c43d940558aa2087a01fc023002e12a406c4037806e0f1c01f8c7f006d00fe0098037007e06140458063010e0524075883501a60f2463485cd00aa114c84c90cf22b206940f9872680ab05240318055213a456c868916305c203540d281f30afd034e043806301a642748ad90d1224e0b8406a883c81a7018c2299099219e448417080d31079021e030808681d30c3c1e2408b81160f4421680e9027f323c223844d22b503a605f80b90046005c635833b0c6618c420e408b811631fa06dc2870be5022e1e88c690ba20f4402f826f01d231a201fc03f1a7d021e7f184531fd100fe06d808b006e114c043801301a200c401f813e811716d4045413f80c23fa209dc1e70405036e01b801300c23f8c0758153015f034401886fa810f00dc009815301a202e40318061003e005c0dc81c10376021c84c8fe31e8a409c0f380a1035e0ae41ba80af168a0b1c83f90bd266e08ac173877a815f007c0d7837500c23f8c0319099219e036c0d293c10e2a4484681819d14c242f2043c03700c2114c7f4803708a6018c84e8013037200dc22980af0382021c7a340d98a16106a043c01f036200dc00980b9002e028c05080d9168a0b1c2298447027604fc2529153210642fc0408086827f114c2239144827712fc25d9153094a15cc8a140d983ce007c0d7845302a6034406d813f0276036425d9152827f036c05c801701460284319801f036216140f3844702a6034402f826f094a15cc8a186cd0b7612fc9e080d9222e28c441d413b80fe020485d83852782447a06dc01f05c20bb417390cd033a42a206cc1e702a603440188055251d02be0dd902a810f0b9c381403f83ce1c2a01bc05f00263a8401b8ec5007e39cc0438ec30b6a017c0308e4b03ce03ac0a3813b17921d943a384c904de02e400f801701b208240dc81c10376387c73180a3014206c43e286330ac21b342e58ec7097e166a043c05f00c2392c0098ea1007e39cc0f380eb028e04ec5e487651d8603640458209037207040438e1e811716ec0eb408781b2017c0308e4b03ce03ac0a3813b0e8a1e448e180631d0202e402a801701420ae40458e8d010e0b1c27184db1d2a20ec17086928117036402f80611c96079c075814702762f243b2873f251a018c740801f00fe0b9c117878f24c613641ba8209035e06ec73140878172005c05082b900c6017c74082c71d2a0b8406b8314807f017c01b8ec500c2392c07580871d8631a41dc805f00c2392c1e48ead03e2018c74083d11d2a0b841ac813f0e8a022c1d286cf007e036c05783110dfe01ec73181cb1c3d02be02f826f018212fc26c84bb09b63b1c760893d0b6615b442d898e810f017c01b8ec500c2392c2e980eb007e163421685391946017c1378c84807f0614031805f1d02018472580b9019a087c76383d1079207cc74a8ead1d860b8406d8359097e20dc188403780be0184725814b0a6a040c00f8cab006e387c01f8e630362074c0e581891426213201fc05f00c2392c0a58103195600dc70f853504de10b405c8017007e028c0508087015e18cc03085310d9a0f542e791a2815f017c2548ec308863ae2043c05f00c2392c0a58535020639cc0c481bb107d00fe02f80611c96052c07581eb02761cfc39b9285006e387c29a8103018206e4083819f007e00f475c8e7f17023b042b18ec7010e062442685911425021e05c82d100be))) (q (ReplayFast.packedGroup 6 0x119423e847b08221464639810311462a4c4e88ae3108e358456981c30eb613a46878b8115dd33a62f2824d0be5211e314884719d1358659d9235234933e63148c79049e33e26afc6290386040c28c8737082e0fa48de82458bca093c2f940558d521a72011c055090a00a4011801d0e4e154412240558de602f459d80550ba9357627592109aa3014c027851899ef18a4645496392c62afc67b862b1aa22ada67bc9631aba33da518c63f1462343a67bc963090e030c55f842709120ed40148cf705620e243478be699ef1bb467b4d5b95662b0455a8d5b1571357624384d119c9246631689189ab716646a04d138c52178468985f109a210042454d419a1e49646a04d598b1a06c41c74d3d8c5234f25f3c3ef17cd355e2c9921a9aab1a9c3c44d5383a60b6267bc62d19ed2f9e5f3854b0a5135466458d0b0915352e14086129a8f1afc8c54d4580a6107a67bc32b19ed350631f86d29a7f0ed48fa4d3d991634042454d39804a0ac2696c2b1071133be6968cee9a6b162c2ea4d338d1e1a643064d1b8b3241c24b1c9630c522ada672c3350d01258e4b18ce51a35343629a875696c70cdc343496392c61e444e649639a36161455b8b6319ea258c35f8abf08f606e423e887f13ba1bb42c28d0d0d0e34b45a28667096e1a8420a802b09f608da698c6ed1a1a1a1c31b8309078a1eb4400861e93bb17e42f9841513b934be19a83da9a5b4c143434d2b984e1392694d3150d0d02562c28cf508f606ac38a83e30d2e1a6c37e838b0bee0bf420a82b1012a008457c49638b0a101c4b185f10bf206ac693c6990df934962a591b8996b1a8c90a4963880e12dc9248962812b02540ef8cb503c1348e17f838889ab0cdc26a4d21840207ec4bb4d1d8d3e116a681cc8b1a05346e55b8c8b090a13446868abe9a3314d41864d178d1e2d4238ac5870e2934562748d0e9a2731e4308827b0d01190635486409a1f18fc30f4d0d8dda19f242dc85b0561342e3768d009a13012c0514d0786120b52682c32b19d9340e2428d0189a219f267fc29919f70f9416d4cf98bc217cc2f8826307d246f42424cf789a21a0a67ac503035a0f8a679c68f0dbd323e6478ae899df134433347318e6220ca676c25705a933a618f8ce9049e0b52675c3b5071133a618f802b013a0b5a673c32f0d0d339635f858501a5338e0ff853099bf1aec353869c936708040fd89b299bb0c9c148829306d601e266cc1130055335e0d381e08e4f00ac0958726911b22344f442458a2614541f4824499ab009c245495f8b1e104c4af4cd38dda2b72668c6e510a5333e00988fc919f004c4674847835a0aac2c788470056025c666c413096d332e0128027056e030c24549e78eee279a664c027003a04c2661c4070f8532ce0118cb299831bbc3664cb989fa00aa65bc32b05b531fe5758c7f15a532d61068130996703042454caf8dd6116a30bc6a90c2d32b635185289943134417f8ca0995718945b7856a99170fc4645485b85e6216a651c241046617ca650c2b70052122a64dc5450a51326634b868b0a5132462748393132d323e1cc8a7499170fa42f84c8589a2198a63fcac716ae2bba63ecb7d091531a655d8c69158131ee203889698d713fc0788532911f0c9c4474c6995662af45ab8ab498cf1a8c2a3852898c70c1c1484c5f8d421832619c6a30d3930c6541839914d92f8e31d863f17c52f9e1f780270d462f966a7853297c300ac1a28bc989fe1a72213c69f0f110b46168842696c70cac5b14bb7987616646194b818d7e034a5b1cb63157d2db68bf87b696d31afc50d4b638dda1a1a59dc6f30bb52c6e01080bf056d2bfe19682da8c4f18fc3134a61864e0b6a260c4c117cd296e02984b68813102425b4a47940a18ec518c4e9132f20bc36a498f882a098c2fb4963880e117249ec63d0da92466197831491d7105425b48d380a60b6a464c2570bed227e3cc91789117004c445489784ae17e2447c25705b522360fe899690ff004c47541c38402070a42fc20512c5216e17f867e90a71a7c214484d8b0a296a424c32905b5211e15480c4907f17e455b483da39e1b5241dc2ff0cc520de35186f8906b1344265465d81ce19723ecc44118f51cce17b93b281df03bc39947c58de61a1a39cc62b0d0d1c060a98738826b04d438045d38b121f3a1d0c58707410b0e2c182c283d7174c0f547c38b2621223e0c6f518bd0dbe1b78b1a8f6f0e6436b47918b0e23223c7c0f90f711dee1af8a2c8edf1bbc8d0460380fa02046908d1d00fe344c9058d0f273e34b434886890c051dae19e83888ecb14f461847578dca2db23a3c6ef148d1d163738b688c970dbc325473f8dca47ea381c0a3009a1c0a38fc4a705961bfc38f80a48e6f121c24284f50e4f0fa428c4721851a1a0238fc01b003a0ac40618484874306ac1d0471583560f8c34d838e8e1714ec3c64703803a012452184888dff02ec05e82b100521212301c6030c2e101237dc7f50fb21f8a311c54d0ba915e610b8b5e858706ac0cc42a78dfe020403d82a7111a15e445084df09361f24266807f0c4a227a153c899058615e445086cb0d8e18bc44f888f0c46201c27687f5112e168415346238af22284363808100fe188c59d8a050c6e101445385ad16c50b0e2bc88a10586020403d807f112a1bec447870b0fc2139c24d866f09d2) (q (ReplayFast.packedGroup 6 0x2fd4491846916ae230460f474b8b7a07ac679874b1b2b1bb40ca4cf3867a31fa460c33d1ab635a43148cf318c223042f94c83899e121a63fc367101d23060d392fa90ff096c2fa45bd8b7a37140f588c110fe279a634c92313cf0cf43178d95034e356c6b485f10be610048c648c18b7a07ac60781eb0b7a371419e8d5b1b4a069c6108c0b18360cf435f8bf50b3211a46a08c190bc21aa464b869d09fa37823a5caa715662aec2348c688b7b07ac48a89e711d616f4200874b156a24544f388eb0b261afc6b385bd08021d2c0f58a2115762a6455e8ac115662a14271863b061e166446086768e9718bc63f833d071e069c3a58de313b91d2e128874a93cf07ac4f3891519062a9a4f3c91503d612344f38c83867a356c0f58da5034e320c6ef8de11bc700843a54de1883646342fa4ddf89fa377a3a5c02b0e9602fc1da876a9bbf1afc3518c830d39356e091826506a934661b386b293cf2ad45598abb15322b0423484dd18d2356c68c89e69037121400e81311b4513c6278881a9bbb368c6edc04d03c137661b886b29baf18ec27245bd91d6164c31785bc9ba70c3c33a4d27881e17d268bc6291a2e3652381c63d0ce9025604a8597108218bc69384150e05230646088129b9f1b1c1f04dcd899e12126e4c29b0c4137160f58abe9b8317840eb4cf38c5236546938343068a2cba3b1ccf30ec536f613a86129b7708cc6bc4db78c5231e26d7c6290bf136b61b581909b5308141e24da78d4e35ca4f3c59913ce159219cc1cd0671369665986fd108e006c014841b0be9368e0ee81e101be02926d0c6291b29367e00d8029083536762348caa9b2b32cc37e85f29b0f09742fc4d619ac217c26b4c5e50bc6361a6b0cc83196527e62d687908e0732cc31785f10be610048f18d868b7b16f438189f91b0d23ae2c9862f013623aa641c1a7035617942f191bd1906361a659c6990bca211a04ac62f012a0e8263fcca30e952da66bf83888ecb008412182ad01891d2e6ca8d868b7b32cc25642c3834e1bf20f5cb6903d6100c20b84f30eca1a8c6b78d8683d72da420b84030822164435f82c3067a049c1a883550bde094436685bd1b0e07ac50942c396d20b0c20b84030e9613cc3538d6f1146361a161c59109ea0b0c0d5839f099e35c23a5cb6908221d2c63f4a9789c2138c54b474b96d2105c201841109e61d2c6b08ad28e9718a435f8c790e961aa411b8d869ac32ac45738aef158e2b8c2cc8d6896d335845b44d75890e358e26784d11a052da65b4833d024e352e12d835496d3358c6ba86bf0b22358c0698b6909e61a9c90285191ade044c0928ad31a960dcc5758ab109c236c26a5c6a71ae616c46a54d978c7218825b4d1ef16d21c9a6b1c5911ac613d416181ab0a2614642cb839f024e133c68a85210a7635bc423869918c22b4c6cb8aeb1b322a8c6cdc61915c53666309860d04ee198a6cbcaeb1546138c5738aef105318ec4144d639ac216442798519024e365c63f862f1ac617c26cbcc611ac716442798519024a044c2f285e31ac646f4641c5b31905365605f82b098ff2b9c5638ab108d231fa6c7c53d0ead362e6bf838a9b1313cc66f4d879afe00ac6c1c1a7108d16f60f181dd25a2069c05c802a8b6f16dc89985bd20ad16de2dc85b720a5360682a91310b7644e26bfc343068a00aa6bbc5e50485352e35386eb07521ab46a581c90ec5352e1ef83dd05f235dc6a586609afb07740f080df044d35ee18783bc9af30bcc1584d778bc617848de86609aeb16b416147638dd60ea48fa838d04130bfc2354107820e1d8c1044d738dd60ea421440d38c52034a6b8c41107d212126b7c6bf0686179434e4d6d88d22d5a6b4c4691a81359e3148a5c9acb06048864d638b221a5c2f28cd98bc6336428c4d278be2349c2fc4d618b2234562798d149abf18bc6a34b698d2e2da26aac54b235d1fae1c587eb071d34f62cf87ac9a3b17842fa4d158a7a144a687c3e90911340e3728d1c889313cc2244b698b1e104428c862f19661a642f2884701e62da40d8496388221c9e31785f08047008c6818727091233dc56c47279a06008c4b1872715cd340e68786ed1a2a008c6818ad89a2b343c4b185830d7e344e3158a5c9a1f008c5734d0b8c5a2daa681c6291a0532b633386808e0717942f840238e06258c011872709120fbc224472799661bb4315858f1a8e342c2458029004e00741f783e90e4e155c289430d8a7a0c32381c963004613d4224c53d1959008e4b186bf004632cc68785890de62cec2ea85510892121c24480c30052009c00e83ef07d21c0c393851903921b34316884723ea0ed434787889a1f008c68784871aaa008c687848907e2121c2688465158e2b4c57785991a82075c5714d0f8046343c3738d3d15b9343e5698023158e2bbc2cc84651a822b8c6898adc99f317a434e4c8b80922e0607080a096d3163c4af802b07d212dc0e78518908f0e3c8ef838a8e071bd42c485791676086c39344498b1e18ac5b4443d889e112421e913e8047258c2c1802318ea18a456e41c387d2014420e402392c613d42c183e3032633d4161846515ba18a40e1802315262744569870316d633e43738d5f15c62bbc68a875a8e0727445498ad304022ac43148c8b144e121404280bd0e06089465441c395ba18a44b184f50b060f8c0c98cf50586) (ReplayFast.packedGroup 6 0x78a728c3e90055390e24485e307d217da71cce431ef638e40a68f609c9f16ec7cd4e4d865e0b6a721ce411ca2054c7d94e41828e052473b4e3fa682002a717c399164d33ce34d869919e5199e18286669c2338445334e2b97420e545a54e27836e0772712c397077d388e23e84ac9c3f46f401580bf1959384e2c38e129c2f05040c44e138a0606a47098e159b9a0e7a709c5871abe0f8c24281a9237905b66f38113034e04040ee816d1af937be8c68dfd1c2537866f08dee9c2704441a84af3872e2bca3d4c7a9030d384662c829d1741383e8b18c3722d937ae6f591089c1710e42298ea09c1317cc34c834e9c0b17cc34c85e30bca0d54700c111005537f619f8341005537c62018df09bf706dc0a081869bef02ec05e86669be713ec6af4df1824e2e626f7cb5b07362c52634c9af18d2303a6f6c3970dae473c1be4b99967e0d5419f802a97272e6431f8b929bd7443436890e89bd3049c1ab4ca38c520bfc65182b69bcf16448bd802b0226145250dc58d1435379604f894e9bc704641ab4ddf89ca377c36a4b4fa1d643241dd9046932b0e544ca4b0b969e0e6c5854de18732377e1cb8b049b8b16346604dbd81ea03dc34e4da1817a089a6c1c6a10c25083610680c49ad31b240ee4d5f8b0e0e7269fc09303bd29e628183e294d729ac1cd8a78955f2abc26e8aa09a7b0e9c0624d3186da1d1a697d1b30fa611e48dd4d2b83921faa68bc1ff0a5d345605d83b499e70fcc6bf4cb3852e00b41484c7f86be274a615c2f70769305e56d834e981b13f45be83f28e8b169c3a247978dd21e5a56fc211001d2a9e61186d490370e6439884e484130eb4104838882c3164428a4095812a206c0b08c38903702540b08add02c2025419e8aa7024e0d5437e81ab1852064c1a8881b18962b7c1af8bbe95bf2cd43bbc5990f6e159e41687770acd206e0b08095067a2a9c0938355103616444a58ade9817320c5f243258dea0c941f04b6f8c3e2dbc2b44c098d521a741d2c5e707492fce2f48dbc97570ffc28c4adf8d7e2b7a5a4c6f51a5d2c9629d8a1295bf09641258adb22f61464353872e95b7092c12c802a95af18ac25b4aab89fa179c02a4aa782c2025460a4a8b8dce193c33e495784b20d52325c3370d0105860b08095181a192c565481392ae204a512c3990c7634aa4d6c195153522761878c26903700946c14161922a05823eac53d1425159644e86d68673164c6894161867202540b0881b1516159456f8aab15b216642348d6d1a822b5c55b830d15b515965128a8b241211dc5f98c170faa304460989ad08d23654102856517ae1ddc26e87f123552a2e56184771811289654584771755279e351853d0d61220e09383509037025435f85931a26206c56d84771825206e04a881b1106481455b4883903602542c986a3156e13cc29e8a13022620766a7852e9037025419c816108ee2eac60487d59496305c187859918562c922dec5bd10391e462a386b68dff152c35183710d6d16f62be80e886c70c3c6154161867206ac2c383630d461e4427d85ab073e135c242833d068a00741f48d3f1b46345405d8131014a152c0ef81610a5d0d8e2c381ab06721a8c3c884fb0b2e1f54420847d09ae35fc04d8d3f06c600440ef44d78d7e135c4234363822e026c0f04339812a0ce41b18ab70dca0db423943398ee207ac19c86e51a8e18ac04a85bd15b62a2c54e8a2512f2138c1878537040a022a2acc5590ff116f62de864b867a049c44145bd812a059455b43cb8dca1cfc26988528743006c012813086c70ea419e83630ed6302c119834e867302540b28ad902ca07ac04a8a9d156e0ce44fc8ac286732aac2b084691aea0ce49028978867314dc29e8dee83d71b940ca416586ce2e9a05ac1dd03be01240984095867206ac0f580b51b8a025405a83390b0e06ac2bf8dc50356161c0f5879107421fac34d868f068a0e7c2678485003a368c098854b0a5e059435b43a183d61e446e281ab1966161c35f86a30c9613ec2d5869d073e0d1440d40b587420ce40d585870afe0cf40d586fd0b9a0e3c17e91c1016a0ed21d0c33903560cf4423802113cd02d62c381ab0d7e0f2c1e48b6b169202f437f80b507410ce62de83391abe1b946e281eb154d31a629b8bd8954f357c3728c68892f1c3c3d843398b7a1afc24b86e701a631fc6e2869f154e345c1d48d730e7e0654269888b06712a9e63f81eb156a31fc0f58abb18fe37142de84970eae18a40f58ab3150a2a9c234854b12ea08146984c7f8d7e16f424b80d3067a36840e88d4a98170ea43b58c0b0561125e0f585bd092e371455a8abb1aea2acc5538abd08d213846f54c0b85fe1ab224bc497067a07ac63f8c0e892f125c0f58cf31815125e24b81eb19e6306a24bc33d24560cf40f5849718fe293224bcddf067a07ac24b8cf3175a26bc5fa830f023211a41aa86fd032632ac14d876b07260ef43d687772301125e6ef833d1ab607ac63f8bad17ea248c187820508d235a412d85f507ea0f1469e84969bbf0cf40f58c7f183d369627e8cde9ac30d9442b45bd8b7a35840f58c1a9ac333cc0f58aba8b7b16f40f58c0b03d633cc55945bd8b7a35840f58c0e9ac307ac6798ab491830cf4915474b86c2215a2dec5bd0e96101c475862f1ac11d2e0f5874b184207ac6798ac08e9716f40f5874b1b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2244fc89f0f59341e1ca9179077a0a6c683456f87de15bc24550139b7a00aa805c3a907b54026155838e8e9f006c3a75007809202a2802c63104c231e2801c63105b53ffe12b8ffd8c6217ca7fcc0e304413fde2c784110a253a162698e849bcf0e3c1a4834502610086014802100362da2083c6bd0b061b32075c0eb03ce041a020c0411bcd3fd671f83e900151dce2798a130a2601443b94fe78efe162429c8fe580a2144a7e6c39b06f13bfe31d86209d9f18c476741c183823f3477f4fe38c5e17e27f0c5910a3107060e08efe9fbf4394300908c932f1aa45f98f61005519860c0866109a610a230fc99709d2187a462d179072a23127eec6eb075610a27b5cc2316593c4e377854f0d613c3e78790970bfa427a787c6010bfe4552781cf03037e06ec7894f039e0607047fe4ee99dd23ddc0de8f6a9dff3c3c0dd8efe9f9b06fc7fc4fcb869a0f827e4c3050cc521164228159029a3f4a7e3c02502553f066de812a9f7f3e9c21d8fa09f7b133c5bf4fb38ac206c23b9c0f10ee53be637b85891f7938c600c8fb28e133be43848e309f7b14e42ef4fb580fe01f477e4fb3804e10724fbc029004e0d1c39749f38c6217c24f8c9f713e616644f84d818dde177a2dbc5b71b013e5e02191d49413010c09849b981c6089a4b5c96b177a266c0fe89ee92d725ac50481fb137125ae102820112d53e461f48dcc9f1b1b1c16a4f8b8c5a0b527c2c5830afd3df610d85a70bad3dee09083569ee3014c13347918d461e427b3c36704b60d3c34786990d661b1c2f94f5b86ca3d6a7b2cdfd005604341a846238b121bcc3114f618bce184a7afc1210aaa145a7adc62904b633a48c885f306a60fb4028810d00553d1e10585329e8b1a5c1f1839f07e2373279bc6bd0b0e2972241c6a708b616b426784828fcf1a6c347852c8b37166c0cf92850fcd3a3619a8e8c9e5313fc2974f238dc20db46314f21865e1bd41ef4f1da37614a278ac0531ca13c462d68df298eb18b463a40f980c2362c07c802a9e130aa404a41d983b21b32782c05726fd01a601880ed037603440cf871700d1109626183e708493bee07681e5033d3be60a9814d1eb506662c181989de3423c1ac90ea9ddb18b48e54eeb8d46238a773c4352295250635188a2908321044a04ee58292051c73c48ed8b060e72420c8410b2e004c476854705bd0d6e1ca835a9b0717840318d829dc7102c5a04ee18c52361a069c6bb01a515e637b8578931f18cc4c748978c62225a507c62f141d214e372885294f3161c53c42458c6209123efc5830fbd1e4e0f2879289631a8425f44af89621b2c2574edd808a484a196c32b04a60a6218ec32d063a0312198c6e906613b6602891e50259214e34f845b060a214a767c25718f13b2e02180789d8317c46748b2e9d37014420d4e9586820d4217fc46b05fe08241c680fd03613a4e10e83aa9d1715442b848278caa209a742c2f927650eae1d580c48e3b162438e4d299a5219f2730cf971d4a05247e94e5b8b321b5a57fc09315fd3916026805103b5286e05d80bd0cc5001631480052322096c70485f306ca1a5c34886990d16286c1aa8c6d02222072002c0051946164c3148ce9157e104466c85f10d2e1464089888b0055387e19186530d01328e31484151b0d033e6bf802b0216069c27f80ce800b18a4674800504ae0cac6828c790bf217cc16d86910d321a2c2f1804d1d1a286c3ca8e1f003e05b465186809bcf03740524cd98bc6100c2f84cad928a078a33dc21713a514162c38e8a85cf17e42f985e308350016314867b157e31cc20182e719d200144458de6800b2afc33d8c7308061784173862919d200147098c9700550016742867b195a194472d865318e62afc28785050c52001474682e70bc216446d183b3001606dc07e8054995b0014340467b800a18a43e2867a8e13054c0a38e448cf718a46748629157e164400288a30d0e1b04173917b0cf617e42f885190d321a2c08987088cf72afc45182e70806379c0028abf0c52164474682e70a1e481473081e3195a02ec74d42e78c52105c6c340058c52001463c8289050e07e413d8abf0bc21644366867b0c2d001674a8289050e07e43148a1b1d2a093412e8abf0b2218a444580050be21a5c66c40059d2a0cd4445828704f60a24126825d1d0a39741918337157e100c74980050a6a379a002c88b014a0b9c089850f1ca20012173c88b014a0b9c6d080c49d37029474bc22703c53a561918337066a2afc31485f90be6105c2f282791d260dcc03c82949d27481455f4e619cc2029238bd2850e2d0b9e0ed820b05cd3a3e305869c9307085c3e642e7979a2602064c3971305001688890fd215e3cdc7529105211e130c220860101920b9c0024e8d8dea1a1a745c7bf01893a163148e719ce202520b6cd7f02d937c620b8df082db16448bd816d00553a0e07b81e09d03078c0ef80f3045932b66d08cac9cff01440984e2b9c562f4a73bc02b034e362a6f7c4fd07e5033e0a08100805f00bc74e403b8076033a617c2651bdd2f365e68e6d185e38ca136d25504d939c635f8a1a9cd3104425b4e65880613dc28c4bc98d522f22731c6290be52c368538b0d20e939866fb868094530e641cb8a289cbf04641134a79835229e272ec2f30565396e67b84849cb30cf41a84e578fba275a729c1df245e) (ReplayFast.packedGroup 6 0x34d635d86890d22184c0c042ff875a0bfa686c05f1db91d961a187649a0b00647094adf842a2b7a5a0c5811ab12ba60a58e4095cf16147114ae58c6234124c5c98b052d2b8606f932291db13cc90288ed03612b660279212894b01341f484a508390f3e1e786cc947f15cc8dd444b889628fc21f843708623aea225cad915c2112c2218ec295c344fc2288eb895b33b148a04843908643ea567c6f31a692ab609090a692fb25f4573408b8402022a239c53d0f7211ca4becad91a1a1b9457486ed15ca25f45568ae1030218f48db8e06955b34343638b4115763434376897d082214f48ab8acf155a2b942708df8a35318b43d24a8f951e02526a3c411112d343635191b70d6125f629a8cb512f92a3e3198d4692fb2b9435185351a1a1adc8d4897d151d471e19991c384260f82742c6eb1d0946de29e8aba991f1bd419a88f4846708cc9cc4a758b321c324beca7515d2455c5678c8f236e25f410283bf0f5e1eac56c864922fe1b54640863715c217848f382690c2d46de1b88ae6a3671a8463c827d05410f1633783c4a35b08047b551ab823e103428b4d258dda34928d4c91515cd46962f082a10c1a0c0c8d051a38dee16342ef51a189a6198a8cec5e1141d3a0674082da8bb316342ec519b8d421ac28abc08915cd3b16762915699db18c41938cec98a3461c1838388989f313c628863f18ad313e31d863d189d466662a8c5b0c72316270ece1d1d393aa68268fd7029a3aa2812c63f0c0d3bce2f482b69027204c3394bafa04a1a1a215c0510855020e0418baf1de514ae27a877f0a72168429581ff0bad039e0738226a32f14bc078881c8263014428791e5026146560d58846a327152c35b5187860209e2805c19703f60e5490c87ff06f53a1674284288f7313cc509851300a2107401387b90a5d285e08c8a169ae70ea47428d7296b31bac805460b8c762d62304c60b0c1208f41a3518188ae1062333c6dd09a6199a09dc14d027501a60a98068a2ef1a942d491638cb2116a203c4071fc53a1637583dd07b63a142354fc3899e4dca7dcc0511992107a041c083175e3ee41608fc2a2bf006c012812ca2ab00940148d9f13ba107a8a9c12302220e928a4c0510eb9450e06f80a6974b038c57c47438e8610a2176c39507362e9206ac2ed01a944e60ef804903b932e607b8cb8a21f16942eb43798c421d541bc40ad815a199c1c4510d8c5a041a38dc1330e3544263838261212944161308b98a1ff03cc0d850f381be438602480a2a13f098452bc6cb213e295c1aa496b92d6088c8234e3f9bfa38fc34e47138d4e1b9c23543c1872a45e438983c0a1b72f7c26dc4db1891433601482b4a1930d946f150c38e0e17d285fc4e10ce542f631586f323051fb637987ec84bf048c12f4cb78c5a095465b4ec18246325a32bc6e70646195a6c3cec119d21c1c5978d8699cf1bd43168ce6a17737f41aa50b98bea42be34c8354833b104c0ce4d278bc2349a855c329052542a62f3860c9ebb18cc16d425f84be325a77ac027003a04aa730c6c707b5391e7e88f9502923a8a719ce611c663d740ab8e469c6705440a58e329d8b28fc2238ec4925b11a44968568908b211477a4ff789e63fda853c53f1425427e20184170a222e6284cc341022228e284bc6390c3219ca84ac6310bed3eee14e8fcc9f5b097c09483549eb300ac8bd83ff1fc13c1631980949bcb1b2436384ac932b18cc6f2498d894a343a064c0c9132a0e641cd898c9d1f1b240f14c97867a0d525e0cc77192d0bd617a8278971b122c242858507c52d561c582b68c1318247474b118de62c442ef4b37847e0ada588c6cb0d0d035606a8f04853f017c14f4a0d8e5e28322b7c4cf0add230e461853295fb024c0f14a3f947e3af421d9146947f10bc21a8ed0946b398c60a482b8c5a0cac81641c1838220aa515cb3717820e545c64a2994522c441cd8b5494530e641cb8afc933728ac5148a35072a28fa4cac0c9132a266a4c5c1a505310326064898a9deb411c73681511f5938ae00d827896a737847154b0f961e0e6c5a94eef82a2055c0ac8f58975f2ebc15f82bb1de92ebe77782bd1f752de62c984ac930b0fa420f40c98192261257dc39707322bea07ec0fd035d2bce1cc8af296532ca45bc8395175d424637689e6a11f07ec40d4c938876324a7dec44522ad15b6250856d1f794236769844122b1422e1009218a11313cc02a4e098c52096c70450838b26077a83fc17d053141f627085c4a0f70a7483bc30f118941d612d8db6807f163401f488f8c62223a7c1c54d0ae13dae7b587b69dd30afc15e8f829d0f18cc8c54e7d8dda2c0a24fc085093d387681f814d1f9d386e0a48f92827f110409f42ef85de3ba270cce1b1cfa386415d8e1c9cfb0af415f8e7c9cf70a2c2f94c958bc2325230ac68f0c2910ae287841e87cf0f9c261842a9c37386c73d82c11d0d41c627d8376a0cb1a8c35b49dd8c5e2772831c029004e0d1a82ec2531bc533e63168a5c994b163c2088ca5141d2c6e35d86a519f124ce16c82db163624ca82dd05b05562da282dc02b035a362a824c2d92073038405150318bca093c507502d84a60b52553c397154e389250bc549142d40ae071802c8bb3085c2ec47898b621e226d6c20f1b59195e32b867ea04b3a1433e4b6f88d22dba80cd0911faa0d64877501786be)) (q (ReplayFast.packedGroup 6 0x2e5e14e837893c318cc8e542fd856e4e6417e846a92470d7c1938253124516a62d4857892bb18cc04f82d892a71ba4714494b802622ec18e91c292472c7414c91c507c123fe0548b2b0092146247ec365238123c61a2833d0255228e29f8a4e9117043442ec013182d210607484971ba51c56353886904162d72388c5ad19a112d627890be88c316b429640cd8e22171205cc2ab0b26027c05c83eb07de12d205cc0131cee00ac1c28e8280c7004c38a89e105562d02030c3ff2445017e71181d5025604bc07b9224803f004c0918e00802f009415581b68027004c00b836d002e2c2400940179246333c00b85910e16254c667401791fe004c19a806300c2017c00f801711460d7c42e895d08c2033405c88fd025a211429c884109c62e5a05cc063003e005c451801306be033409684f308c202e4030805f0442230c29c868f24560b4447840cd8172018402f83511c6630b4066888a88c3004c451835f00c6017c00f8017129604b429d8460929702e4030805f1c6630b42a0822080c7004c1b5806300be0a544a5825b1145290e1b086f704360f724a9c40b1295250613082da91ff228c009806300be0d7c14b48fb8c561da2479c69b22ed238e37b8d90915b1bac1db455b8ab60d5244dc127103e1a6c7f04891824e207c34d851491170184620472b8b2a1b32300c69b0ae1063e0938fe08183160c52140138182004c2a3853b12450306060818e8ab71a6c28c413d8c621e92060cccf06ce222a05fc253103d004e09e806300c2004c05f86a501b102fe0318611018202fc33140138026254c009818f06ce226a09ec18f027a004c0308bc112a5004e6268012827b48541b389408027004c09e80bf199e1d5c47f88ad076a0e642ad8cb511f5156e47f85fb018202fc031866911e6199489e90930c0244a22aac6311a0d0f0e04f8f5c810f021c1e1418f91c6360c42e855b031e34fc05c85491d161cac11281191121063e69f80b900c2017c2aa872b031e046c112455b9a7e156c6264e8b80c2017c2a4818e9b07360c47188a29bb73bc47e94d839b06238c4914d83828a34fc05c806100be360c113821f0a9a049c7194d839a7e018402f853b108934fe4718cce9a1b049c7f08bff8d360d4247bc25b051d23ce31d88f691c71e4405f8ba7076a04f40098ba700c622b447f88f10732360c4718fdf11e523962c485d491c7018c0309018919f18a48c8413d827a239446781eb11c50b7e31c8672827b233c09e82df0a8e238a16fc6cf05be3bac5ff413d919e04f44714c93842634fa51bc0511bb50dbe29f836e91770eac74247fd86d6487a26cc4d91daa3b9c8ad47d188e244f21b7c12106c20dbc395c05f00c206321b7c121146e1ff434d851700a614542c7836123fe480c1a08a4f1d1622ec347836f0fa23d7c015840306c22c745958341036a30e45fe8bdf141630a452984dd032e1caa45dc7fd0d36048445d90a889b313646498ec89177048451b805306c247fc3fe868f06821a5434d87d11a1a00ac00988ba9a1b1ff4347836f06c247fc2018b8a917700ac6868061117615540c650a98a7e145a7afd0a91eca0fec7af47d1867e1ff22a9c40b0aa61ac436386c90fa1277e345868d0aa6277a30ed13d225e187485b520f8d7e35bc5f0520d9b7a142456c4713904e0eac389520b85f60b4a78ccf19037e06f47bc4f19993e06ec78c50df8cd619c486f520985f60b5220dc41f0836481e3178c789f7b10cc7de5161a29a458421791689e0f01ec0408f068c3f18ec30f51fba2f614628fbcc39189631246238b57185147d66828516a3e30b5c36385de9c371af470d4f5fa2f63d7a70dc69d1683140c280802a8e2f160437785a10ba9019e762871700cd279670d8e9c8bb72d042ed49d5870603f223ac47513aa2792809c05f0086404a8ccd0db22213ba67748c9ea1ab45ac33690d49bab0ec46bf87ea97132e240ed4c4f83b6078c2c381b680cf00c4068815300cd2e265c4924288e3313c8cc442588e237542124bb38dd62eca8f4c6f30b161a1c25980e123c125563188955048a2cba8f3c69b09ee13e456d881e8e631cc449e51e3899e48a40139340a3c312cc9bc84aca3bf065c8ea4fb7832e3eda8eec16b0445476e8fb89d6a3ab0e5418b8fb696cf2bcc5b351d1847e0b4a6aecd5d2431473619588f49c531a9c2d3874293df053c71443b3860a0eca4edc3e505a525562f8870704c617e223ac9d508e91d264aa87488493092412a802a93ab276c4f7839b13a91e0e279878294d30e641cb8a68a36f1a6430b4fb7872a0dea4edc397072a276a712c2011c493dfe7bf8ee51f6d2a9e31f8aa68bbb13ec2d6857f0d4e177429651ab9c6214628bbc68f0a5d455e12b8dae9457148c2ee8868945328a45154f8589f616b47c286a70bba14ca307c6990d1e1a5434d823f05f64e64307510d835e0e7a879c39b0dad3416087811f005501a60f28068992710e464944c3804a3412238c4c308e142a62aa91aa8bb31bdc2ec4c7b8c6631ea82ec6f522192e9602f8ba49fcf18cc4264d5586e235527dac6a921512eae2c78baa9f2f0d9482e4f8b82c63e5a7b0c32f1f1505a60b489b89df71aa47b04edd89a220ea762c1bb1df539363168e4c9c831ba48bb492b8b0624aa711c1d521e5384e0e490fe8f131a9c3c44e0780f63ed26acc4f31fcd) (q (ReplayFast.packedGroup 6 0x38ca445c36511163962132c2651a4d0bae12c82eaa57f0aac1214b138dee2c4a12ec25d1a4d4af62d68f4710d11d360fe85c48e531dd43a68728a577102c44b468d8d1a1a5c6cc52b99f9e054474e52b7881636ba95ac3fb0e153c2651f87ea8ed71dac78480c4a5673a4c02a4067a036439c74e90ed207e3e4c2b18066996f026465b4cfb865618b4415830704a633ea904d20905250c963c4871304260c92958d0ff0df94abe6ad825b1bf94ab61af92a68cff0cd414c8297034a0c0c180867e93ab2754099c13306a14a9e0938d0d06a24a9620683fb1b214a8e8cb8b24a52b4a5c12c824b25294a8627d8a7917c94a7e2cb8df2a53b009c27e881c942f0d9450b529b9972465a94cc69b0682207294bc34f06ae048c6c85295803e36441a85293853a40ea948c3b5067a47043fb8388a16f0cfc85b40d98d520362947c62d1056094c195830705b60a4c148836517052b662088ad8a51b050463b4d099a120b52943c0d300094a1606f82d6a50318cc3b450c9882e100c5cc8d910a3609d412191890c2d258e2f089629b17096c6c59266993b096c86447d988060cfc28d413f827e1f6464e8eb89c17382c751844121f549f668290a6a46b13cc2c1839f01fa48d290ed1970efd481e12d92069c673a1445d8e332439080e1b28d6102321a54101527995b6325a93bc0bb04ee32ca93ac3b1076e194c6724d3d86c234f410c832482ff05e40bf83dca4e7124c2eb4cfb99f60a4a936c4010e4d49ae6de812ca4d30cdc47a4b5d8b5a2d724eec62f13b91ef62d687bca3d7102c8f5526784b6498a56cc5910c5e20e47f1811315b147ae2a685d323d613dc27c824c96c318c45b0424d84ba0934015526598f233a412e802a928318c44a051eb8bea17e434b91eaa4c717d485c92618bc6179428d4f5b8a363d6a92fd25515b333642f886970d221a2c56c525d8e0e17c292dc0f10256013c92a52579b9a008a684cd0905ad49562fc85f324a3105c38349dd8bf210044ee524d8a7e3fda925c0bd0449491e2f58dbca4630cac3168686a3d31afc85e4cef8de648c43158cef23d14916945867ca4831354149523d847e0b5291dc4f30a6519fe37a8e610cfd1c6e2c1871a88c739fc5048462a47332d434e5237817a16ca91ac6bd09ea1a72910cfe50055146e09492208827163c20985150a260ffc68244138b1e13dc65a8d050826146a919c5e90d2e179c6828514a4631bcc315867c8cbf197c28b4fe59fca1452913c6cb0d9219fa56ccad90a3148961fd802aa127424c0625221822a00aa90fc65b0cb20312855c0752155486e1af8e59067a4764125825921061afc65c805518123a4c08a810d2429015665c8054a43313f4604421d843a487290ac33d23b20d7c909c2590dfa3964908c0f30259468e04c841ca1070cf41af880a81d7051c0754b3b83560cf43f542038682080a412c81704411f362cb87a88f0714e43c147a98b122092134c2690c6e185a108c5910345080e2c682110f9a080c85e80410f522cea5b3c58710d12d3604f908296331bdc9844aff86be2c724c8c6f71321248e1af8f97163a094c193892302460a643638aff00f12c1e10b91a28317163410881dd2486062a579d0db21dd0bb65798b0715e60bb45a64af396ce0e545798b18a41f3f6c758814d20a9483611f82b4a40708048fdc08519512e5e1ca8b96a3eb1b9c4f351e7a35202528e5c1b71bb9470e1a2881c8cc3198423551638d4a458c8dac7fd1175463e2798c08a31b1b2c16d517b83f603a287bc53d17bd0f0618783c0a1eb0c6c19480c49e6343841694493817a087a248c5b1018910962b18424891f124c87a8491091e3cc287ad0f5092a3cca249cf352206124c87b4c7da376418c63e51638d4e16c48b15155836e07828a9c1271cb144be19e80bea2132f7c6c78bd6a20b27dc20e50c3852a0a4485fc0e500f142ee1058d7c853f0a4414f8294859f2e0c1678292a16f457c1aa47138f121c4a854c3a906c21a9c742509f8666119a849c21d0bbd416e07080a68027004c9064fdd802647ea45dc0131175386e0098e1a9683004c5a04fd3802647d27b2c013241d2b660098ad89ebf004c8f3424980260922682c0131a09255600989549bab004c6ea4e8580263a126b9c0131ae52ebe0098bae89ab004c26a4f5b802644127acc013213d3c5600990c29de3004c85d4eeb80264422773c01322a932e60098cb896e7004c5b943a580260e92604c01318113a4e009915294af004c52b4e3f802638fa389c0130e2528360098a0c9d17004c78a473d80261cf2741c0131eb139de009905a8e0f004c3834be180262f82233c01308cd39460098fdc932f004c4cb4b6980262da218ec01306390eae00983aa9c67004c7494e2980263d6a702c0131ec9209e00988269b0f004c6c34e01802639da067c013019d0836009820c99e7004c6794505802614126fec0131c0905b6009816c9be3004c7284c2f802630ba69ec0131a7936460098dfc9b17004c6f84b9980262e62192c01306492b6e0098ada9aff004c6bf4d838026362a4eec01313b92cbe0098b2e95f3004c57c473380261cca18fc013063d1f5e00987d69043004c4104d3f802646d2683c0132319333e009918e818b004c062402b802600aa65ac01322f531362a18796985b0cf41b2880a982f1a9c5e0c5ad0e85) (ReplayFast.packedGroup 6 0x10d47818c9f134206f47b44f758832417a5e4cbc9243200aa4d0cf75086a3dda2edc3a70dee268442382b10b4203cc2ed53438d3231dc98883548ab7295c2ad533f8d1e46dc2e5923aa67b144c36585f6a0bf209c5ec4b95a0be2e5475f4ebda0563af299dd1c1076d3aa62608ea89efb049c7be41a39dca068c20c4edb8bea42e42f285e3003d36b608c8dac904f209c99d8445088e3b6a99dced1089a45a299bcbed17aa13845ee4ee58b22164c20c4e559dca39524d0c33d133f43fc423499d93422674270899ea66b42e40948f14a65f3ab42178eae98870edc7304bf9a5c60fa45ba49b5852e13644c591870dee4cba4d4cc4317f1269e4d489b509be269a999cb4525ed4cc62259108a65f45cc1ec44c998ba2f7a260c4c909812dd66c88b749353137427189a8a1fb0ffc28d4bff90862f7a28bcbff0a2d3a9688590f9092a3ce25fcd0fd17f23a92996c2d117bd453609f8bde9d7b47141ab4827a29a451c2298ebc86c30144935417580a2107a039c3610dea0a240ba83db00e639643408305104e0eda995c47f06ed2e7e5cf904489330d848d88a6502fa12625f1c63117c54ca625b8486a64f009c00e812ca6431d841ab531d867a325c4238051242145ce05d8220973718bc2008b9a9c370cf470d4dbb88e206048b942c5858a36ea5f1c357023a47043dd894105aa028e05180bb166d094674583e904a2107a264c4c917c5136614b918707b504fe09f84d8a44709b41ed482587c220941ed4b818c6a2e042575113887645c2705c02d00f204a41ab421d8dee087262ece0b2225242e31d88129087210c62e890b1d4543562878f7d87fe4c72750c58f09f2488c28a83ff022a21767be885c9887310c75184371d411da631787688cdf43548b990dd0cde45a2889cea7221610ec8804f59867a396460793209a931a641f94c0f8d32179c2f48b758a360d42525cb75053a292a4d7c9ff135e303c0fe8d4897df271461f81fd14392f8e5f18bee9d3f0a745264c0389ba300a62ecc5d085e3a7a771c0c3076d2e7e223904084cb102c1328ee31a3a1b2c1a68f588e4711c4889417582ea1c8a215c0510856009c09649cf973e143c4e753218a0e1a72981cb9f04c22fae98183568ab315640af44c189822faa68cc6a11a31305e27a8e1507d20e7a179c3c312ba0bcc59b49f993f2305a7eec30308d532966528a0f021e047c38347bb8f7609845cf834f023a4c827acc2511fb9118627d86a708c1399665284112062098c7ee498f8b0a1ef23ddc2610c660d543dd869926b11eee13083551de21a644c741338f7604ca714c58f15590646570819091fb096c47e455b9cca156c20b8b9896ab02ec5aa411b82360d0c6824a399c52096c34c8e62939f3d6413089cf1472399420b8d9086870d0c1559325a1fe0e3a990c4011b214c7e5f08d0713b94c767be83509c2b13d470a819883e71af42c081f2a63718bc98bc40115cd330e2c98cc3250d4c562f0908890f724fc3f1887aa61f157c40e530d9a1a100c4f4530b88063642984d1bb00454c1e6528a0f25ab04940898706a52f1f0c6f8899498c73b3c12b863118c60b52936c5eb19bd4986923812ca227060488947678dce1aec3b3521d8a76479e3479298a1331aa4279853924393eb631885f30d3234826fec25b080d356e3148d219ab637f24aad09912a9063e7af818e90bf348442f4f5b8d761b9c8d44eeb88223f8a5dcca0f24c232924e7cb3f1dd6425434c8fac936718c466c82450bf2105c7ad488d939e26cc4468bb89efb1a6c96a488b867a222a783c6bf23cd3b9e35f8bb08e2f150c38b47fb8b0e1fea448c5911121130e01384c29ca71b147294be18bc649b25d5c07d1e0d035627b8baa806700cc06a459b8d7e2f82239c6a308e507be0f7859a985f006c7734be78a8a3df2501c6a317cd27a66179296939f27a44b382051405217e42f89ce9a171bcc6855305a1f24404217910aa60701443b047ed8c5a1fb2980c27706360a3a424c633012e212295ec58525794bee04e8051096d4bd609680f30fd54bce0fd8b2ca5e309d412152ef85b64bac16c52ed92ba0f0c975c31b056d4b7e34d834925bd4ba60288420a4731a9435d9238a5872cfc93bc6a909e614ec40e46598cb222ea93ac33506ca2d2493b9274855f096415745d3881a174a93bc64f0d0145261af8b49066a4b0c93b83b719cb193c6724957a292255c3ae4e1f9cba0a42237c46f1c3e0eba8dac5b1236948e61d29238a5cf179c6d252e58d7a13ec60452e384b201441ab52e18d364b7e5d592d4a5b74a541ff8d0ca2c71bac8b152d98a362b6c1ab52d5867e146c0ce8d9084bb1aa45f9825ca5a70eb406252bd8d4a13ec95e5213a4264702965c3651b224b2a967c4791b3113e61af869b09f23e0e27b885c881b10341fd851b196a3e0a966c6f9020d1ab635685b10755437e1d48660a1ab437c86a52bf84ea4afa94dc277244b46845f2489b817e226c59f833f081a489212ed29906be47641a882592535015648d825b18f20d54361825d0bc2325413a8054a5973814012885ca36b1bac35391b4a593096c48d8365069d4b1e2f38dee9a4f1ba4693491b8d320cfc1a08b2f10fd0b36166891aa4e715043cb47298a82169c9398728a58b102c9334d2786be349a961c4f30a761aa48cb8e33a5320d42693c6a51c82)))) (q (q (ReplayFast.packedGroup 6 0x5f600a80a51612092c1448045238a0f8436386c902fa1aa49248bdf21b64c140c384b321fa26120c3cbdf21b6442c8ba8c03187105f600a80a5008a092c65c8035002a0294022824b19720d2c14491c507b20e4c1f086eb0d922c2403c931101760edc90d90db02fa2dd42af852e82fb2c243978b7d17024c1499b890a814b00541ab91c5238202941f0829107b21bac94440a5869e00541ab80430d1e1a6c0728079006b05f40b1852e802b00541af803511c627ec17b821d018a16942bc403586be005401a86950e960d440938b090abe0ba201ac0351246005201ac035118200d47b3801506be00d498680a5041e157c8f3922a814b00541af803513d200740138ccf030e0f641f086c70d921bac1388c4f03ba0edc0db80bb262e0292138c029261a04640bc918711ed061e00a835f006a27a400e8027199e4c7c13881191bc6061c1668b8884e300541af930d02f20c8412d817e82f3009c354930e806b00541af803502f21bd419283db07c2084c04a8ee30e7a1a020bcc01506be05e41a881270e962c242af932c82f300d400a835f067a05e410781191bc636b40c383d907c23a3c29186c90dd6012c0ee83b71b2237ec05d8df308fa02920bcc3410d1e1a6c1af817916124c3a0bcc33f067a0d0434c868f002a0d7c23b8591024e34345fc8bdf1efa37740db8f110f7e366486d818108e2043201ac33502f209c401a801506be0d4409181110e964a5490c8b0918d2157c8cc403582f209c401a427b93ca3f3a01ac34b067a0d04347801506be0c84199825914ca00d41078187171203141668b7b0b26389a138c01506be16440938d0d22a60d449718f7d083a0fa4190833306820b34282915482f30d7c00a834f0d1e37a46f183570222299401ac68f0d364c3a00ac35f04e21a541a7825b06be00d437b827124460054138835f006a1d1c0bc86910d121aec1908c850452183486d427184e2094c01a86f706be09ec4c883e11d2a0a3c1a883618d361a3c461428f806a09ec138804f06be264437b83e11d2a092c65c84d90d52230a13dc27b06be00d41a88271051e0f3412d8e590e8e2f7c3bf813f0832162c1989318851f1a3c34d86f714860f7474a88c284f709c41a5803504b6092c13d83cd1df20a3c4ab86a70bb64c62147c35f006a09c412d874717fd09ee190803506be087412d804f0dee1d1c52180c50b4a1ea40968027083e2ffa138c03506be09c41a7868f0d360d5c37b826d07c109c601a835f064209c413d8be7267509ee1af803504e20f3477c832106ae0d3c34c868f06c209ec2fb86cb06624cea13dc03506be1d1c60a427186be0d5c1a780350d1e1a6c37b83dd04db07fc461403586be07e401a42518d8a1af4361800b1fea4ca20bcc33504da405a00ac00b04e20054136403586be2c2401a410da2ca444c76f4035806a043412d835f099104361af8d170d0500d60bc835f006a18ac19a901724362a2c9448296806b1aa4413817906be481c90d8bdf051e094c1258259021a0d4434d8341261e458c30a8d3304f60d7c09f8251255600d49558a1b1cc24782086c6a9069632e4604810d0abe465a147d21b0d520d7c1ab834f0d360d042e5930f062a46d41478321234234ca147c28f07b209dc1db4b81895a12bc363863317024bda68bc32102fd209e0bc835f1d424354413825b2299209e1af8ea121aa2ee48a646598302209a0bcc35f161205e218ac3150a65086609f905f05a105e61af8219064205e40bf825b099105fe1a78295067e09e20bcc219066605e41af8d171a7a096c90d86a906ae0d3c34d83411a664c3c32c8c79234a1b1c955817f0a5134f620c914c9a2f08641af8c0f21120d0419f92d9003a345c13d89969a2f0d7c60790890d520dbc94c83570a1e34745ff48278982445210cc35f0432209c68b835f0d06096c20c898b052e0c041ec8bdf234e112a413c21906be209c68bc77b08322ffa413c683009e0d2c12d824b19723024086855f18d23dd2341c35f0531172e8d38d16862b059c294421982f20d7c1b7821906ae39643bd824b17be172c18a89b48b9747241f083d90dd63b8a18ac35704b20d446c883410d321a3c1258e5906de0c5413b8fb5027e3a2c91a85cb1d0a198a2e5c5cb1a9e48ea18ac3511b220d0434c868f1cb20d5c1b791b7062a3a2c91a86831d0a0f648b986628d070d046a7933e862b03042438dee843308641af834b0531086608a812906de0d7c1a7918f049626d20bcc915066a1bd41af83e1062a08641b783db02f21c4c1db83050d0618a420c835f062a05e437a83e107b6086438983b7060a1a0c3148bfe82f31bd41f083db067a34f472c91c102f207fc29884d30b5624649584315862a157c1af882720be39648a4867e904f0d7c37a88f517fd0c5637a835f07b60f848b99343076e1a9c18a8e330d4e3b64230c4f3232d0c5637a835f07b60f848b99343076e3a5423086a7062a31a42ca8951104e2f7a18ac4f30a2614b436585cb06293a560ff8e951a9d4d0e1af921b0cfd0ba61088c6905d14cbe088812306921c1c34e490b97e22fa44858bec9e3b20740138f1c9817302c0138488a5bf31b42af92df06a9417e2878ed89eff4d0c2f94f77a0d610ec8334f639efe054c0a68f629ed33da49978435088e44827b4d1191d5610ec88b4f0386b2428a4d0c2ef18ca) (q (ReplayFast.packedGroup 6 0x21144dd4133806a0cf494891c10176382c191824b0266314414b406780ce0a0c8f38350850701dc0338719006a0ec4111811502520a0c92480a10176353c1598845019225bc4b48993136e26644e0829d040240ea141c129022a00d403b80670e320ec4141824b04b62b6c65a8bdf00c20d7c14fd0e921de113c21c91228507019c0bfd1e7069d019e03b817f0496096c12c8b7505060d4406a868f0152485c4dd803504b2096c125829f04462f34013820b0a46019a141c17f049609645ba807705060a7e0be828904fe1a0477d8df68507143c12d821b908643da0bfc035076201dc1ab834f0252143c286868f1b2236bc90b8bdf02fe2e0c56b835f0435061e5b88b2117ee402c5d4417f869e1a3c90b83570a1e36bc34c850d0a0e00d40bf8c8b053105fe1d8822315ae0d7c1748e1d137501de01a80770d7e0cf48e08e592522092c12d8259022a146c05d8cb5014206d40bf80610fbe18d45068837020d05fe287817f16fa11f431a81070d561be20bfc4af0c6a14f496641338d7e1aa47ac4077806a0ec4141824b04b6096465a8b75004e05fc0be8b8304fe02f450d825100ee018409991b7231d04ce832818680ef05fc0be81330506092c12c8b75143609fc5c1825b006a01dc1a880d5236e14f40c34077817a0d2c28780770d1614f42908def0332141203bc027076209445be871b00ed05fe141824b04b22dd40bf80270496096465a825b006a088c1758845103a1a8c4dd417f8506092c12c8b75004e32d412d803504460dbc14f80d5179a02a40bf8583018237c4886429f806a0a0c12d824b04b20dbc14f86a907b50a7e141834b006a096c125825906de32d414f83db8a7a088c1e6c9bb21b60f3214fcc0f053d0dbe5ba82eb804e353a141c34f167e1a6c347881d069e0cfc59f92d906ae04a414182eb02f90d7e111899b1bc21322175ca1b067e3ed405d827921850a0e1ab850f167e4cd414142e99456302c1f94283850643da147c0bb04f10a0e1ab850f108501160be8b8301ca02ec022425d9cfa157a10dd0ef21ca10e4874420f973e39b20dac1b10fd505fe06483b1044606d430d896680cf0ec4111844917be05fc6f88a2900cd05fe1d889a108ea3da203bcd4f0b6648ea039d03d0ce2414a01ac17f06be01cc10e807717ce00d203bc9fb0b520eaa01ac17f06be01cc693803504b6096403b8adb049609746c883510d4e1aec2f5926a80ef0d7c00a80730052009c00e825d025a1032039c01500e601dc1078a1680ef01cc0bf90a904360bac965801525921bac3fe836f00ee0d7c147825301420ba41fc84790d1e0d4414186eb0756119c1ed4479917611e425742e9802a01dc1b7817f21521bac3fe92c905d64b2c147825300521aec1af84f916821a9c74288bb13aa0ba2147c17f0dd61aec00a835f23b21a0c34d868f0d320c9c74288bb13aa0ba414784f98c6a1caa174c5af265501ce0bf86a700e50a0e23c82e880e705fc1af82830496096412d816500e62dd460a407382fe0d7c74286eb0506092c12c8015004e13f46a7881d0a6601cc29d86dd00ea0ccc8e3812d06a234cc4da43dd989618ec623417f802a05fc964836f09f20f72174c3f905d1174e47e8c1489f305fc2a480148437005403b835f24ea19fa0bfc35f043600540bf840d8d8a0d420bfc17f0436092c12e835f04b60054190c76f1829097600a8589081a13e43e7417f843600541af91d923821a6c34a868f0d320cfc2e9874b24d601c4341801523b21a6410d869b067e0d7c8e085d30d1e1a543a5926b00e20c841af80150a8209740bf474b93f64c6447146c58a82479a10dc35f002a0a0c12d821b06a2479c3478a650c1b14ec60a45db824e30522e5c29d0c7e0de210dc2830436049c12d83dd0506086c00a812704b60c92282c46523ed136665c89970d52126694d8fb485d3379499984ae8437086c141825309320ba490a44c9943a2fbc8fd8c0685d30a0c12c824b19720d7c00a811525b20fec29d82e90fbe1b247e59311239246fc67144998506092c10d825b06be209436486f1182a0ba61af8015022a4ad496c421b8506096c174801506be1e4410d43cd9d4e412c0a68fd485d30a0c174835f04b6092c12c8b75079a0f7643b8c14879b0a0c174835f04b6092c12c8b75002a0c962a38c1485ef1aa430891a10a650ba6141828904b20054013812d07f6117c00a828304b2009c29d812c853f07e434e428f87f211e41f94283802a0d7c1a7868f14ca246c01a821ba55a305201ac35f002a086c038803484370d7c14c835f069e1a3c532835f064205fc1a7801512360d0493b8c1480e722ec2d88532806b0d3c1ab801523ce14ec3b0401580e600d400a835f043a05f44c8854504360a241418321221e0a7a0bec02d00f2010c1ab40738d2a1b0400a835f23b20d4414491c51f9500d61af8034808b2cdc1694035808a00d400a807306de1264052cc9d182901ce94a801d002a3af403c80bb06660f841ec86eb26760edc1298094808b31fc00a91c51d7a01cc1ab4035808a0054915825b0ef6333c3478699067e404c01a91c5008649ac03c84030666373c2fb4045808a0054129832721062bfc8e283e107b21b1c3758cff205a3b8c4248af8808b0294584817d1cb201141b78c1484e310bc8a74045802a0a240228ebd00f20f841ec80bb1159) (ReplayFast.packedGroup 6 0x2d4c0b883251bfa3052192c3b10abe31a40028bdf2236448c2178433226905c60228035252a11f401384d10cc6060450d830302e20c9435083fa864b00d437c8d35231505c60db8593094e1df472f915480ef05c473e81710f2201da10dcb87177a0e54599407782e23d9c03b804504364a549638180843711dc20c41a3817602f4332417180ee01140b88857193a1a6c34c821b2402068c13f42a19dca1b3210dc1710a9201140b88c9d10ae01dc10d86990d3609fe1f992948437481420c4171808a05c41088381008a0d5c1a78111043505c603b8045252a00a401381711016094c34d868f0d3237a41f9855f08ae0bd4980832d244905c6022827f05424a9c0b88457119e30520b8c04505424a9c0b8802907020bd2150c171008a00d42af81271a1a16446fb92d11d2d09fe0c08171808a05c4953818380aa30520b8c035003a009c1d88077001601142af8d8b1bd2463c5ef861504fe317203bc0450542215c3478077242e05c48d7818082e30a842a58077808a0a8464e929507d201dc01a80450542215c34781191f2e327494a83e907de0ec42a48bdf14523da4020818302e2076c1188532854328ec0229295064a0d3c150929504b60fa4221407788b201dc5ef42a187de0fa415086a30d7a302a192c68f2532011494a83e91a1a28ec21e891b0649110e6868c14887b011494a83e91a1a09740c0868f09a23662218d08d08a630dc763407780ee10f4218914b086e451203bc44322c10116022847900ed110e7de914708724502218c4430862456a23cc54b20c90a863518c0c80ef01dc02291ff0ba501de03b880b0d323ffc1504467855e094c3dd86310856202c19f868f0d2a1a6c9758be288933ad489a843b224d0a86022807710161a3c8c982a08857412416a42bfa1b61f42150c04500ee094c7bd8c1480ef011415f82a10aba382403b42a1808a0afc01a83b108563d9c12d8357069e1a3c5a982a1067706042388dd0854331e436386cb054212fc8d2827714360cec83f85d488570afc022855d00ef011415f8c150aa201da174cb2916160e5c1cc8af680ef048403b42bf857e0ba4832440d9b0a292c60843fb8bce4b3a17ac29905ea0a52174c2bf0a96011215fc2e907020afa1edc47118aa2f1c2728b3c857f011415f82e92592305215fc34f0d320ba451a834f067e01141ab811d05d200d41d88b53182a307c15a8bd9057e2e6c70242bf815245d483c8f3f21620afc526436fa1d20d868ba933685d301140908f7b06a2092c34d868f06820dbc96c82e90a7e429c28b86cb0d9214a4945867d07f60d821b7c5570a2a1b2435a4361808a04841a883410d1e1a6c7bd825b049600d41d88b5317be4b64174853f0a2e2fe415a8c470a524a2c699836e85d303542c1910d08fe1cda136d2b921d5019e4e08993138625bc48389c4808b01143c88066811b0f8c1bb86cb1a022e32033c08d04b6019c60a412d83fa07ec5dd408d80ce01141a78beb0d321e44037c87f1829019e022806f00ce02341a8811504964b641fd8458811b0d2c952851680e726dc100899880df0d3c8f380678a76011601a804500e605f475e80e500de3454033808d2642096c13f8b1123a60ba4136408d808a01cc75e817d00ce02f401a8d1500de02ec2c483610496096c13f8b75196a009c2b8851306962fe41f682530b12177c3798d81025a02345ef8663188e185c5a9836f89b618721b0c34f167e086e34d868f1039019e039817d006a01bc033932104fe096c05e8d1517060944022874704350d7e217911c85d710e4219911884370ba45ef826d217a106410d42e9867a4bd472c426d97be086c20f8efb16a62bca10dcb5321d243bc22290e280e701143a38072825b1ed40da407380e64704096825b265904b6039833d1cb2470412c880b00ce04b407986fc830f2e8c58b839917e101ce0c3835106821a3c34d881d008a0ba403983511d2a0d82039c21b05d20114039825b199e0d3c347826c80e701cc01a83b117be2d4c2158f6885d301143a3818706a20d041ab825b1a9e2f344dd4187830e086e3a38044830f01cc01a83b1030e096c3b08beb1dc234740c0821996a611c4878418780e63052099c48f030e27f2039c04500ce01cc03bc60106a101ce03380450b12045403b851300e604cc3a3821917bd05fe8988eb10876448a099c7d9101d01de34d8f8280e70ffc42e40678a720116033825300e6202c34a869b067a1a3c022930317d601da039c0671016479c0338b1d10161a54129869b067a1a3c02289cf0a1e086a033c06700e60cf4909407380ce01cc09983510d1e00d435b817e826700d41d88223026605f402183c701ca1d8413f82e90e3231a45a78ddb16290ba650d906518d219bc60f417f98d20ec48758de112d504ce01a83b104464c4442280c90266091c7b391af02fe096409685eb0d4636f2099cc691b9501ce03380350abe09747b3813306ae0d4403982591b220d0412e803501fa0bac0508b450176286c17442eb84460bac6a78bcc85d70ec411180c90c362592174cfb5131504ce033825d0abe3d9c01a813300e705f407283b1044622346098a2900e64162099c067262200d42af8f670762088c09980c90507088c4468d3a82670ec45148e1c80ef210c5eb4067806a088c03b806723823964948825b262202ec70581330e32))) (q (ReplayFast.packedGroup 6 0x33aa167c20b0fd50a4614689da823317a495f4037859e094c3548bf302320d541f8803682331aa402083650d360d0430a929b1a6500de01b82cf04a60ff408c85410a7601041b2932705220a0414282fb2416066c024842108b90a460208367006a1be43548bf304a60d9430986110d2e286c9cc93110a660bdc945831b1fce3cc208cc6a917e601041b28119253a479c1aa82910a360f1a1fec037059e094c020836706ca325c988860d02310fe65e58b1514823eec5ad43f38fee33aa1f8c04106ca048c08884d9003d0f765338ba118b62f4c5a58e1120ed0b3e01a804106ce00e2148c6a9232e117c0288cb8807300e40588c4914a62cd46258bbf113a1392123c035067a061c64b81110246265a038d15f108e4844038810d852635e4086838884570a4464291a1045324ac0da4211842205640a78e48842339bc0a88fae830f09dc1788cea82331e042988c7703ae134c346410d9a2a1e8201bc04106ce00dc86d818108e2383205fc77f182902de0fd8730806f0fac01b804106ca4262058cbbf166a0e646254083818601dc69640678106052470c403987ba312201bc04106ca0d9c01a803721b6019c5c1828d05160a1405f80390abe049c0c785910616078a01cc1b9042231a48438f5521ba429401c80b1058208ac05b40bf823202fc86d8c97008601e468a81a3021a143c23882bf229e45c48b2842f030d04360d18d1521b611c46dd82bf22e2459421b8186817f02fc19e8c9700864bd2033c04106ce00dc01a811900820d9c01b90db045200d437c806706ca091c2c88211024e42ec0c7833d151e325c3a78e31141a2f7c2908e0f13760fec1138d150346112408686d11895091e86d8c690abe36ea033c03500820d941b3803700cd01ce039896880cf088c86d818108e22234839403780820d9c01b828b050a019c60a8615103d019e01a804106ce0d9401b828b00ce0fe205fc223076231a42af82e9111a4152033c33d192e010c3f585db01e64b940d8403780820d9c01a86f906ca0fac1f883b107e6049c0c785911ebe084485d86a916a6091c36680371c621d3c31a80bf0c1e019c0f18b1f1b4243d2033c25300820d9404c82cf093200aa01bc59106ce00d437c82470d9a0d940c7812725be467c25592ff006e089c50d8067188e2e2c529829d1f123f140a48e8887f73d8c72a8e3a87e700d41f883b100820d9c1b283f287f30ec41f9cb5305050fc619e86bf07d601041b38035211217a42f3851b07de325c12986fd032606b461c8c29177e2cd43bb8c4a87df146c93c43eb80820fa61b38c14879b096c731869906a50e066748b6300f20bd21abc04700f10c860238b6300f10c0e22b82f4843f087c2ef411983020ec408c427f882e4c2a12ec20b0a460662101cb8b053a294a08ccb53057d011612e8b70808301043a3811904b601140c5c2a51829046602280410b1a0464379834f0d2a254434790bd0d36080c0c58c0b0d8a0d3c34d86991bd2106413f41198606470412d804522a60104190811882fb4444825814f1fa9046608c8303067a470472c804510ae4c4401a80411a56096c4059291017605f43a383cc860701043a38119030200d410cc3b104310a864df863d13890a3e17a90c3051e05f2148c0c31f92348a08cc04502321afc19e91c11cb24a5412c8111243104660228119069e215c1a8824b04b2044426c929482331aa402080450d36062c08c8045252a1aa434d83411f6a3bec18192248317168464d92a0823304642a2818a8083010419e80451016025203bc0c3076901be27e8c328083011494a806f0082094c195882b05f60a42020c06f008201dc1fe88ce80ef011401a83b1008200a415a8077254e103212ecba9164229246468c0080ef010401a879116a501060378041101620ac307928e808300d4022806f04ba00145ef807716a600741d882a107d63ed460a8ee5024e145486a804106ae44f489484411d6d01060208cac84bb485c12e868f11050a8668688cf182a097638c9217054209721abcc4b188a18fc623417997262e82037c029006a0ec4022806f065a43345f081791efa0d5a0bcc06f008a05e401a83b117c200a41968d0d219a10320bcc06f17c205e21afcc1b1d3e2dda196c25325d90a86347885682f300d4514406f80de01141968791004e00a459792a7182901be01a83b100de002c0228077065a0fb4150835f1b163d9c64e8b5308e205e21afc045006a0ec4037800b065a3b9420c8127163a18d436684770df10a8601a8c5f1a66203c37c880b0c6a0a82196c06f0052011401a8d0d065a202c1a782b504b60ec41abca2908190cb634d8d4882f3157c634913a80df01bc3c8806f1ece01141f48d0d006a05e2192c6bd176101be02283e91a1a0fc403742eb836e455472f81de82f30ec45148bd702e305c41759117088a44820b8d12706be44d203bc0350762011403b859302e2002c0bc862b1a262de47be929517c230520bcc045252a011403b817102f206043508d190d8e2de401383eb07da36640618d55244905e601a83b102e2002c02280770b261be48c58181064a12ac0bc885702321a6c3478699068245546af84d31b3105e602280771efa4a541f583f902f10c9602292c7252905c603b804502e20c9419c8689242d0c96022929507d234340528045006a01dc94a83e91a1a) (q (ReplayFast.packedGroup 6 0x25a44c4889f1c4902c610d8afb161d0156096806d040a281a022c03500aa00dc129862d06560b6c64b833d008a073c3f5404580aa00dc0228cfb01621d7c02a8037008a4a3a058c05504a6325c01b862d06560b6c024833d00820d9401a92f480ab0cf401b80550162096c6ad40b180aa025415283ea81073efc71d4055808a01041b2803500aa0cf405680c30106134426983f3004a08a485b4055806e01041b280550162096c6d792b7216e4c72058c03700aa192c022804106ca0d9c01a83eb01621bcc2a68589043d02c6623888d188a2cd46258bbf0c7e206a02ac045067a00dc02080350e42015412d862919d202c202ac041006e1c841b38055021a0d3405f410d806e47a4022833d00820d9401a80b1216e1d3c3c14055808200dc02a82870d0101560208367006a00dc3908045067a0d9464b80b1216e0434149833702b6143c02a415b8052009416781b50b061f7c3a7862b23c23c24298410d860e0bda058cc5101064902038d3250482267a036c999025a27b202ac223111a2f7c6388c87088e2f12022c33d0d7e00dc02a804504a632dc22192b3192d011602a803720ea00d419e804106ce061c04a8e710de647a402286530ca219e46758b730fee20845888293056247cc3a0881f23021d9403a806c80ab00dc01a804106ca0154129832b0c5a110c64b82db00920cf435f8bc90bce146c97a4055806a0cf401b80550ca633ac02083650d7e1fdc15891f3211242da036cbdf016205c202ac037008a0cac3404045806a0cf40c3861080730814066403780820d9c01a803704b600e462b8bcf168e316c0228b9d00aa11c4272882d10661e642be8fbb0aaa298a02acb9d168e17847678a631f761e6c2bd864910660d6c1348dde808b0154022824700e1015601b825b192e0cf40208367006a00e45e78c5b168e0d944e18c57030211c4272882d100201546e4819a80ab1394419857d105a20041cc8c5714c6188440d829b077a07ec1c782bb057a28640e78f1a808b056c0ae4039806a00dc020836700722d4c0228055030211c403692c5014604341ee40a384b6101c3188955112e3ffc122840f0d2e1a2c97780a3085504365a9810d149a08ac18782df984e24f202ac03700aa011601a803900820d9c022847107622d4c0c08dd0808b00dc19d8d8b006a01041b3803916a6481c76783dd021a0b7c60d8a4d061e0ef43d687b10f561e64387917f008a19dc6eb84df162d0cee01a804106ce00e45a983b1067600e401b825b00820d941b380350bc2347476790c916a60ec485b82b506be361216fc63b183504365e583f90c7620f201cc04106ce00dc12d8039021a362c16f840712aa091c2388c21067a306471786d5105a20cc400857d1af6297c5248d9714620a6c234838f03562942123c03704b6255412342df806e04346c5804106ce30840208367021a056c238803704b63b0464b81110e0e362c19e82df0c62066c06d829b1282073c1c583930daa20b44008c191b2e306a16fc03500820d9c01b825b007204346c5815b1db611c40c0822b1c5e096c7608c970222362c19e836713ba30bc16f8c51232a37c430c8f0f04cb2fa45ea846917b508ae59e83db14b20e6444e415b806e096c64b81111b163b0419e86bf08363472086c03704b604340ad826500820d9c610415b807201041b28367021a271450e81fb18b22d2c01b825b192e040c0ae8bf108e2315430c884114ce066c14d86211006202440086450c9a15f440a86070c0a0efc84b8359086e056a086c03704b608ac08682658816498a086c22b00e200dc01c825b192e0cf4020836506ce42dc2068c51081e0432038c03704b6325c19e804106ca00d47678265030e01c2115c039006e096c64b833d006a01041b2836702ba11c41158051081a100c2088b3f07de110c210843d07322c5c4ec861907f910f636a82df106618642be843c88430f6c611842088870aac0cd443d93462c5c97989f4884326fc59e92f314211036908838b071e0e4c14d8c19127a20b441988010afa365c5a189c125e62852115c03724ce08aa16fc93d102620bc3878dd3148a137c524422b8082057419e803704b60d9485b8c51021b01041b2803704b642dc64b833d006a21fc8c886970d1618c426b9211008604320aec03704b6325c19e804106ca00d490385e11a3a3b3c76c8187167e08ac30b4039806a010401b83670072362c5d64039806a01041b38bcb081a2f4c01b825b192e0cf41b280391746057496290b718a201c20aec63b04b6325c19e86310336361c14d80f31dfe32441c54039806a01041b38bcb081a2f1c5e98b150c760d944cc803704b6325c081833d0c3200e41c9838905363bfc40188010c8a193440a8c89204a0b7c21d843706b20572206c03704b63b3c123840c8837486420d440d806a01041b380371d9e290419e818704b634749038c9706ca401c206840b00e110365d489ed010a2f4c5e5863b192e0cf476c8b3f0456331a01cc81309be2ea45dc8bac806f00d40208367006e0604238803907622d4c6e8403980820d9c624804106ce312c01a804106ce00e40cd829b177e311c59a8dd724b23bfa0cdc253192e0cf401a8ceb071e02ec18d819b05a6073c87043fd881a26241fe8a32881b0e646408731105e07ec3878dd312dd0ff60fd884087e3069c3f542f784e6) (ReplayFast.packedGroup 6 0x2a61908292814701045dc8dfd06ca00d4022c04512a6088c63489ae808b254c2af40418152010409980a9008a396408891c104b2092c19e8d611016353c3538cb9012a169c2994045815201040b28133015201141298de90d7605740518c1482bb04cc0548045163a048c40582531f2e087a022c0a9174e057412d8c1502ba096c09980a9024e34342c890a7033637746a7804482bb04cc0548de9182a00d40548133069e1a647318de904d104ce0548041015204cc8e08259049605745a0825b1cb21afc0c586a70b5a0c54930418b82ba02a409991c104b2092c19e86bf0b062dd43538b7d0f79057605481332382092c72c833d1016267a099c0a900820594054813302ba3054233930282bb2c7440582531ef604a490e821e82671a9c01a81330dce2f040ae4187a4c2457c12c818682bb04cc0b282410dce1a9c35d80a904b60f3446786291cc601441f68b630cae33a434c849102ba1e54181818a826702a45d38133006a09a2099c2a51f0a02a412084f3006a096c147811502521c1c0ad8121200e040c3538c0b026608aa147ca5706a609fc28c4269964e306c60c8bad16ee0d7c60f8639072a0de2120cbfd188e2e2c5058c290406065c6ce42038406311a115c2230455087e19f828e81530d9c1b280370d4e02a41298269067a325c98882411d8244bc10f82f718a232e4297855f0a6642ac2d88491075a1daa17bc6a705560e3c1c481cf075a0b4c140832917220af2120c26906ca02a41298c97262200dc3538b5d015209a41b2833d04a6325c988803706ce0d0c9928c510552090460a82530d4e18c47ff91910d2e3b6485582bd892214ca120c367048200d41b280a904a609a464b8cfb262200dc35389b309e614bc29d8229a1b608a2120c03506ca02a41298269192e0cf41a18c51048233ec98880370d4e1aec38e85a70e524c9c1988ed90a661b2c34b9191202604fc8844269806e1a9c1b282690b5a4a8413480a9006e1aec1b28367006a3e1403689530abe028c13c834101a509e627d85ad0d4e2f92134c3670152094c1b282691f5a09e41a083491a9e30541a0833f04a600dc353889b0b2245540498b83057a48ec18d849084f309a41b380a904a63eb440f8c1484d30d9c0548253006e1aec1b2803504d20d5413c8953036909a61b380a919f6094c01b86a706ca00d434c833f1ffe09a40da42bda4120a4c3638246815300dc353836501520cf415e85ad09f63d1c26b42bd81520cf401b8365057a0bd4167c0711b120b3a17ac21f01290b3e8af899e857b0af40548c9704b60fa215ec0a9192e096c19e80370e3a025437e80d30361066e2798b252355034e27f926c81530d9c0698c15015200d401b825b0336044409183490d4e1aec383932f1a42398c65c86c704362e44139819e833742e41aa8699068217cc36386cb13f2472a069c0a9057600dc1b28035024e16440c78d8b164a377485d8e31008b01140db40a986ce02a40698c14825b3e140da40d386ce00dc7c280a9057600d41b281b481530aec1b2803704b602a437386291cc636bc32b86970bc604b40cd805101a648449348595092202320cdc0a904b642bc731412d84b6398c34c86971b5e00dc35383651a96143c8cb40a986ce00d415d8365044602a40cd82bd175a04b46548a4d17ea02144ff42bd806e13cc15e8349022a04a43838cde857b096c2ad41018202148c3a142bb806e0a963ba80350dd21d22141cbd1178509e612986311366028c76c919084d31ba417e8291048e0a4c18d819e848f09e48c38fdc84834c942498e1307161ccc5d28292845726644b789ab12d2480c4db41b5977e22340da4229844622346a640a9a5ba416c92480a701520a4c05d8e2a843f1ba43ba85a715be2d7a10dd189249e11aa0dacc2914162e2c8ef8b34833f0ebc330419b9326270c4b78989133241ec4e0418b805632e4078852c830f010c17a41798e123dbc73581491f5505c64d3899c82bb100c28d415b84fe362209bcee91f01043635d86e711f502fe2a2879680db16b435385dd0d921d0a022c6a716b900de036810d04b600dc731869120ea0114051928e80db00d40208367008a00dc086825b16a6398c34c862919d241d46d783b106ca0ad4957806d0de633bc59580bf026e299c50e8e11180e02147924137826e05740ad89d916862cf40fd8aa682b705c40ad8a150b9628420b8ca3302b6271a0aecb0513c605e48474137932625bc4e0829d1b0902fe5a98a41178e2f2c5e985cb16b501b60208367006a00dc086862919d2011415a8b5307620d9411180bf00da34ec096c20503f6281a036c22314822f2c5ad806d252502fe4c9896f138a26644db80bf053a2702086c04106ce312c020810d025a0d9c0c5412d80820d9c59a815d025a010402281370219056e0fd83bf1ed61eb42cb87991f9a1ea41af413786ce2e2c50581fb23aa3dac0c981970b2e30a42c08868821b00d40208367008a2d4c01b8365025a04dc61f810d053620ac708413780820d9c61c815b025a00d40208367008a2d4c1d883650506057459a8205077e1eac8bf87af0c921eb43cc81b923aa3dac7e6835b1cb613941ae81930f26165c09b819f0ea2331448f863f16ce2eda0aec04106ce0d944dd415b80820d9c0228b8a825b00d40208367177d04365d089c51696081418b9178817f))))) (q (q (q (ReplayFast.packedGroup 6 0x365a134c2690f85028635d86e51d0d012e05080190096277217bc5391fed0bd62188e0e82cb49440b242078b26081a175cdcf05ad0b0664f8ee905823e1a167c591024a28dc7f0416d92be05b2166c4e30b7e13c433942c386c230f46018bec857b08fc21542bb8b1e12b2133c04f04cd0abe269868080430aac010415d81320572156c69b1fc9026e2c9809b14b509a604f859311ba09a40ef42a58b26026c204428f834e0e3a057c6a7015d09fe66a81b684f3082c296426981e639fa130ce7f096d097e6428994816b03c405a425d8416353c1a2838a84b70c6410581dc836b3d840da8e4c84b3009c0d8411182224bba129c3350d02188c3e286671cc1092e2c18c168487160c70a424184c23eb2030c4f700c108ae4ef8552845300d4304421fa4b604ba02fc04900bd06d61d482a91e421f5c32a8918833b450c77c419b8c7a2c020c7c6f51e0d062e8318b7c82230124088418789e614fc7e941838d2217da0bccc771cc5059634b92d51fc105762c88019024a45520adc3d50792002c09e41338be61a44366412d864e318a094c5ad1b4d039607282da8247385c015411d89be2a5c54d4119a1ca43a421d8e9c815b02b418f8680822310ac87080bb056d043609f845d2211040634e8243196902e64d884691355029629f8a2e81472ff46148469188d01c65d48bcb08d22ed2036c6a70b5a4a8202ec04b0599011635d823f05f9010661c8a0b04022efa01bc4b520f900d601b8165006e011419e804125ce017401a806d04a6046400f8c9680db0104022833d006e4b9c02e803500da325c749801f012a4bc415685a71c821ba45b9406d808a0cf41618ada80bb0104022833d006e4b9c2d6805d0afe41c441a84810d92120a02ec03700da13ec2d680410d4a3d1a01ac041008a0cf401b92e7006a01741298ecf0232146c60a405d808a0cf403682ce806b011419e803700da325c129825b0dfa082c60a8045192e094c12d8e59006a0a1c145806d0e3a088c03880451cb2010464b833d25ce2b6c12d82870c9e0174913819a80e3312452989bb177e0c3c0bc406d80821a94022833d06ca30b44458d61055e396401485e71c36267a022c041008a34643728036808b01043548037008a01b427d85ad062a01b40228365145a228c60a406d808a01b490280a480db00d40208037057611bc022806d0242040c60f811100821aa4022803700e21a6c18a803508de04841b29207259212fc5d6874116ee0dbc1ca8b2680e3010408e92e7259501b60228365163a28b401a8041006e0aec2378070808b00dc02086a9006a028c02284fb0b5a254c080806d0172048c95e93270abe04349748533078e1172091c0370b5a0104354825d2475040601b85ad0202010205cc037008a16b427d80a300821aa41a8834117c90116051803700820aec02280b9252a4b9c8f381830abd02e602280b901464c9c60a810d8082096c407920712363a6c68e4045806a0aec05c80a3024e01140da40b9814628b460a80a3145a2c7401b80350e3a06d496d818f0b22066c8e540a3806e010435480a309f616b405c93110a6502e601b80a30b5a010405c81018d524a8205cc0a3008200dc01a85ad09f61aa4036853304f2082c51583410d920402051c04101720d2409180a30246010401b803508de0432091c037008213cc08a8129163648e205cc123006a010401b846f0172028a091c035008200dc23780b9021b00d409940b9817200dc02086a9006a04341298b3f025a164485d915501260264091865b015d04b6020810d1d9e00d405c81b48247094c0208fb51de1043601a810d04b631245298203177e2e2c83b8b34821b02e401b8041006a043496181b5031e16444488b3f25be472a086c0410bc2056c68e40b9806e00d4020871d0e8a04cc051cecf182901c65058c4914a6080c61c8bbf17162cd410083c0808b010412d880f04fe3472020c03702ca010401b80450dce1e2426a873880bb18ac3738e59192e0a1c3434045806e011419e80410d4e01746b0807104a6097c42483c312ba325c18d80b926220af2038c04100ba164c0518037008a0cf417a809506a2454c091815c80bb00dc35380a3008a0cf435f804100e2094c61686331092325c988810d24c2027402882db05b20c6c97d84910d92116c02e84ae821b1a9c5ae9325055202be248923a80e300dc3538045067a1afc02080af06ca222c1a88da516fa263c03840af8146305401b812d014700dc022804104b623f46fe862f014602bc2af8f7e808b00dc02080450b2600d435d86a7021a094c1968849013e0bcc4a9802509f60baa0aec6a70d7649cc19891090eba471409f410d806a01040228767021a04ce5bb8b27175a293460f835f20ed04360208045024e3d7c6c5803701aa4b840ce8b9901a62b6a022c045006d028e12d8bb8808b011408680a314723052051c0a3008a1b9c0ae810d0d4e1aec099818682bb011405183cd182a0436022810d008104ce020862b04b637f4651838082232efc5c58a0b185230e409987ff2115011602280411c52028c60a825b101e2e6c088413397162cd47db8c28808b04cc0228c1482670114096c03500821d7c38e8228808b00d4020825b1bfa2ee402241118c5e1a646c884150bed028e1b280350146096c4a9812d1829028e0518c15014600d41b2871d0259) (q (ReplayFast.packedGroup 6 0x3d72281c4fb22f91186230812e89ff009400c85eb0b3504665a9811885f70b4c17d829289fb00d401f40c189ea0304252839e89f31bb491844f7806a2a0a278c6bf19f2008c2c38c8289b71b2c6a944d9806a2ae224ac41307c909c6138914f22e212545ea4373806a0dca26bc5430ead13561c4876886df0dbc92b44679b5e119a264c5e11ff90afe0c082be895f1bdc84944a98dd6252a148c28b052110b63ea86c913cd0e063148ce915ca0cac9cc86808583153c43b419b89e61bdc3bf8539095235642ec91d70a5900fe56982c1159600fc1938ced04ae3c8a08ec1491fdd02a66eb897c807f2b2c01f8acd1d9e0b0201fcad3007e02a437282c1159647345688619135902a601f8a8915962b4c56a82c112fa18fc25a8ad10c322a6c63d811c807f2b4c1f8803f15aa02a45688a8914e632040cd8a9b04562b2a0cdc82f0e1e0b040cd8acb1a8e2aa2054d09107e100fe569803f15a212bc565842d15a61a7c01f8ad10dce0b0431685fb048a091c12b915706563764054403f95a60b04565838115521b9401f438187022a6c26f8dfe870307ac56942c187022b4456984c90dc22a24160897d14e6289456a86e513ce0fc2264cad307022b3435186ff16a22a24160838115a225f431c8ad3144629cc5cb825f097e2b5404a81eb10be2a6c30c884087030e041f844af9b2a2a6a1c0d09115a504761f884f315520ee43348ad315961a8c29e822b023a380c0c085e123da279c1c086d9095e371a25fc03514fd12f62c78e64896b1bb48e644af8dca1bc405844a389ea160c1cf84a3049502fe2c080bf0b46160438a436f86de4c22241c0350837260420d897b12ea279c4bc86c70d821b2498a8cd924ca03d43ea441b897a25cc25a897f097e25dc271898112ea186429e86a323fa25e44b8848308360a1c25790d8897f02244c044bd930225d41158978896b25d48488980895f0c3c12b896c892f39cc0a38e4a8267022401a849702661bcc2548abe895b2854500846913f902e605c89c08953162441144a7806a2a8a1afc61b06be285450089fd08d244b224bc6f311ea169426a445f92fa18fc57741338de618a422f868702661744143828903f2254222fc6290de62ebc22f44438bc617da099c0350c521bcc09985d10b92110a1b7c4a7006a161424b80c106de012456b436f892e18ac1b782ba892f129c24b8411006a334a253c4970dda0ff21b2d0cf21a63e3c1b28e9886df125c37386f5004611f451f836e8537434484e8fe920ce449c3718ec882cf059c14d449980c2488224bc62b1099124e16d8f8d013a0aac015448f8fb60b5a241c53d20c911265c183c086bb11241ae912108823aba203c4030499034e6a780fb01a504ae02480f3039e04aa1f8c03515690f7635683dc877b11ac5a98fdf21dd07be5a9903e837f03b40df81ee86830e149604321897a1cea17cc56109150b7e47a82891cc509ae67185d683ab01240ea826b002a475a14dc0f1086109ce2b08b7e84c31b94547425f87320b7a119c273048d08561de84970ced042e08582f904bd042e1e18233167100fe318838904ae3f8c7758c7b239a3b3c366803f09520c2416c803515722af414d8abb0c72365c4008815080e19d201fc6cd09520b6a00bc017169a2374079825713b9005e00b803f013e164c3188257048a0c84977810b19ad00fe20085e313e5005e00b8029004e007494b4017806a095c00b8025013e18c424188eb007e0d049778d7f07e1005e04f8631129e120c4758593042a11ec3e18411049e46f4130895d002e078210ac2150c621f4c19285cf14f2018c127893289070d0404f85931b42265424186bb040e2f842458245064206a453c81e10db6039c11380f516aa2ce2241c483068236844ca848f0df23a1c5f09340891f26545f083210682368424593410682027c2c981a90a06078407a86a30f86039c34e85ed0785120e2c98cc3071233e2156c0610b1e0e2c1568d8289030614111447788d2187a152c633054a4a5a237c599105111ae01a8ae288cf34740c043eb8a5214c427f814282ff05fc1afc3eb06bd117e01a844288a330c455244438de623948dc8abe887b00d44be44318a1e39fa215c4691be91086139823b19d5106e29e89e707b61b1c36485f30ee631da207c035156d103601a8a9c880f2af430c8a9887fb00d455f43f9844602541d742c195122b441878a22826f2a344bd82051599019e03382c1026d0fce00d8fc687df00d456e43c987920fbc22084391ce90fbe83084531ce509c68b2827122e10fae228843f22410fa6383872683df158c0f743dd8d4e32ba1edc4f30a7a1a8c8cb8160879b00d455042639f760e6c41e424f84c6093c01543c99eee39e21e3c6290dda34a21e0c1e303be03cc504438f812a0aca1c4c6911ffd0e062798403082e3d921bcc3b100150dbe6bf87ea86cf1aa48cb436580621c921b0ce391dde0d8457481551c790d8677789ef1c590846108920e86bf3ab421b8eae86bb114c21c8eac86b7039c0f143558dde46121a9c62f23050d467bc8e7502923ec21a4cc65066210ec1774343a5fe387a1a0c32704ae0f0a19fc9a524e20b5a051c0a323ed0cf627e8def0a660cee26785b286633c648008f190e0a3db2196c63125dd0c86122802b04c6277218dd2851a110c5e11b82bc862b092416943038536) (ReplayFast.packedGroup 6 0x543bf920504160114051802d0aae1dfc03680d50b22481427981611fc200740388403005e1f5410581b921b6103401e821303960c9c169830719b900f604183b907920fec0b890851daa3fbc01e813a80e30c2c03c80dd03c500b62798fe100da0fb420180d5003a009c2ab802f002a058429a85910faa1dfc902820b008a02bc038802d20562bf2057d2050416028e354923b2452422488281ab251634ca038c3b90372436c206803781060b0c76a8fef0062052409d89ab136e270c150803680db155c01784f31fc216443ea877f240a01c4193806d083a4a1c12b86310416400c07281cb0586120c048c28306a101b6017806d064e13cc7f085910132354402382fa80e300bc19384f312be027c319806d0aba00ac0d48b3919962652036c02f0b2213cc35f81a700da18cc4af809f11ba3a0c1eb855c80db069c35f802f0efe16442ab84f300da02642a9802b0c62093c155852d079e0b52036c02f064e069c036824905b501b62c880450faa1dfc017818f035618c4051402f89e63f842c887d50efe481410580450aae0dcc036802f0d7e06ac0388091083a154c6a8835b03c60b4c16d8da1002224e431685b30586198c0578deb138902463bf92050b2213cc319809f02da0d6c2ae402f8b221f5490283730efe01141d88b531b5601c40178633013e23741ad801124fe2ce2038c5910faa1dfc0228557027a4a1c37c402f808a0ec42c887d5240a0dcc2798fe10372155c15c841d0aa6011c797827b005d01b62c887d5240a0dcc3bf84f31fc20584105801d080601b40f18011128a0ed4038811917bd01c62c892050faa13cc7f083730806454c56e406d83962e0c22b40459b1e0112029d2810aae30742394045808a481403680451eb648142c8871d0d4e155c279805306e601c46d080910586302c05c910304ca031c7f091c51085031e05781ff238a143c7e88ea302a2441a057c59102c242ec1858e46812318cc04f894f0f860ffc2454071808a481402983731eb6164438e86a70aae13cc04882c3181615c405c910300e2081461d8c2508d22fea048d20509e618cc04f894f11ba1f0c2878f1c80a7011402983270dd648142c883e104b616444f08c530dd61a9c01a86bb0aae13cc5d983df02ba44147f08113036e324c04883aa80a71a9c02292050b22278438e85571eb60b0c62986eb04260f7490f80d321b63fbc04880c50756014c11991351e062d1a048c0c3015d014e2ab8f5b0b22314c1ee921f21b618dc38e89e10586442437586a7095203141d58e510f7208cc89a85970a6a428c16683591661011604880450a7e171c02983290a7e1a9c279811b1fca1b2417f812280a7024429f804500a6171c06384f301be043408dc6a70236048e248852882370eb41548258821b024429f80c7008a014c08684130b8e02f424383ef00a6037c0a0802b08061502086c0910a7e1a9c61a40df8a7e13cc00e8fe5030e1b2c46940c7812214fc022805301be1a9c063810d004e4a342cd410d8c62014c06f802b0e0e100c46440df803a01340c340c7812214fc0228053092a155c168910880a714fc353855709e6006c0148d6f0cbe171c08d4045812214fc35380350d7613cc063804500360c5c9268adc808b14fc0228053018e1a9c35d855709e6125420980df014a0af412b933081bf14fc20984950d4e00d435d89f7009a2b846828122808b14fc35380350d7613cc11f80450d92144c4fb927c80a714fc06386a7006a1aec2ab82d905ae037c0528c6f00a6095c88240c78c66031a06fc10f023e14fc35380350d76155c27982370512126412b9109220a112a063c6a7006a1aec2ab84f30d9618c47f291050a25024627986a70b1a1bac06380df008a043435d86eb250213cc0da804d0122146436583271a1106d6279832705a61f2c6a8410d80360144027804900860cb408640c781be006435d858d0dd64a041dc871d0d4e1b3c2ab82b906ea369c1d48d4f0b5a320c2d88255064e0bfc06281b1036a2ecc06380e30586437c767910903e2014408640df8d761634375928107721c7435386cf0aae0ae419381bd06ea2ecc6d383a922e608847fc80df0b5a320c063888f22120a4436f8d83068a23c46a78cf3253a142c77682c321be07c62fd835d06360b8c189878b0f460e8c0f681f11f510c6e1b290d8852306c4718810c84b32da412c838c837b155c35d80350d4e16343759281037a13cc0228ced220a0a4408641bd8d76163437592810e3a1a9c01a855709e635cc0228f850366302c19781bd1ff20c6c3189109220a210a0dec2c307c240e480e91030ae206f479a431ba6720c6a197c62d065e0c6c3e0458d8e3a15fe1b9822300aa34da2b8c2c32089157698982da83df0ec40f745578aae157420583ee8aaf155c29d84f30d46065436492a280d3158c034455f908a120a2aec70b0d92065444b83ee8ab700ac6bf900885d7205c77183b126324c8c57c82ea8aaf14ec90045558dea46a22a9d1a31fc109c609f84c104e23d5a15ec2bd022102e63de80b922050af600d82bc837b06f4256455188be11aa24cc4f30b1e12622a4c6cb0a31151686d865881cb2e0c072807888af2f34241407388ae3ca202ac05500e515062f18dee835f06dc78881ae8a5b008404a45218dce23d228bc69b2385141e29b84e30e99141620c841f009a))) (q (ReplayFast.packedGroup 6 0xf473e83350dea23d45298203161900f6178834280771f8c431402f8a721dfc1358589005e011429c8ff70f06155c2958d0f006e307409984031ab21dfc01185970b9e43fc01e80c11b062d4c01d8dcb1b8e10dc6df403d87ca37546c18b5302fe00ee5b28bd517b60f344fa8bf117d2065c496402f8f0614e42c4802f0a5600ec5678fc3014500ee017852b0c661dfc3c185390aae00ec2528d2f04d500ee2ab8023005e14ac3bf803d008243fc29c8d59008a01846ea82ad17be169404b80370c6616245a982bf007648cc1b98ecb00d900ee3548d590efe13cc6de8e3f21ea00ea020c5390efe155c2eb81d50a6100f601786330b1212ca01bc6bf06f100be01b8557005e471401e850f265900f601b802f00461e0c01e8222805f00bc02c8036805f00dc0178023008a155c2798d370106143c71885110386010406080b9015e2f7a05cc7b501721032060c0771a2a2be461591f0817326a40d885cd0fd63e2c8bb40af87622d4c14f40a3808a1fb468583788083008c02040839a6e008c3c18040806f008c3bf80370a7e15fa01bc0370a62155c5178e310046293c017877f006e06c4022808300ee492c0518b530b9a2b72051c61b0b6e281a041c557145e38c42798023005e1dfc52780371a9e06c4022808302de4774294868f0fd62f7c1d8834908ea05fa041ca2f149e2dfc2ab802f0efe00dc041816913522f7a041c557145e38c40118a4f0362011427981c10a521a3c3f582eb08ea406c875903f21da439c7c98f2f0b7213140df40378aae1dfc0228a4f246e13cc28a8a2f0ada1b2c3a78e31005e008c0d882250b6601dc041852f0d1e1fac5ef92ef16a600dc145835e8107293c022877f246e008c1128557145e38c40d884f30a2a15b42cb802f1a9e00dc0b782d113ea2c5c5d18bf1235a2f7201bc1c1095a27d44fe8a0709ba440a017c02307ca155c0178e2300b2020c98880a30f0600da051c50f0abd020e01e802e80b30dcc01ec12115b900be01183e50aae00bc1b9853f265900be3bf802307ca155c017853f03220292017c3e5044600bc01bc055041e2f7a017c22307ca38c46a78456804716449028023005e1dfc6be803d025a008c2c8802f0aae00dc35481e1013e48142798fe10efe01142a98e310182353c91d928b1f6900f62ab8015006e1aa40118591005e0784049809f03ba13cc7f082cf240a003c1ea8ecf094a002c3d2910505960e3201bc0230b2200bc0f08093013e155c90284f302c20b3c7f080710a6a07743bf802d037201141258d0f007a0ee402c800f07aa056c00591a91c62436c2068d4f006d016601e812d0b2200bc2798557004600f49028161059e3f84038802d008a07e42aa8c5d0a8900f601780230b2248143bf8d7c805f00f402c85570b22481401184f3059e00bc016804501060dcc24183b116a643ac74e826d02b207fc0f7408389e601645c285570b22481401182cf005e00b404184032659020e2798023059e044c02c802b170a155c05181ff169a020a051c4f300460b3c089805900562e14051824316f6128c04f831d0ab9028e02c853109e6008c167811300b200ac5c2855723762654041c2450e9d00f627980590226008c16785570ab613cc5c28591240a0b3c0178403007901b68758e9d08aa43ba02cc50f0aae1644902802309e60b3c017802d00b218c48a640598aae16442878023240a13cc167802f022600b402c870722990166287802d0aae17c45ef85570b22143c011920509e60b3c017813e807713cc3549089068e08d491e402fa38a01e406e81de805b48141ed4023a40a13cc10580230a7a1a8c2974023805a049c0e78113024a4814022855709e600bc01186a9074a00ec85f81f9211201b41a38235047e0b643188adc8077011401681cf039200bc092811300460e9401d805901061afc5a98daa810700b40928113074a1aa409381cf008a13cc844806d068e08d48e8406d824a044c1d286a9240a082c0d58d7f253a14e4287833c80b348bc1d88383211100ee1ec8dcf091d008e0178023005a07240e78125240a082c0228557057206040368083217e318c86d91151faa3ce4865904b21f23a94885805903ce0b9401d4083805e008c01681c9240a082c0228557010601b4017884281070604754848280db00bc011802d0392481410585570a1e01b486d817d090501b601681130c62100c1279254805f48141b9802f0a722c1a017d20506e600b40e78557111e0c9c0118113008a00bc59c831505a609f41458efb21b601b40c08270805f48141b9802d039e223c19381c9008a1f6c1ef86c714c20a2c017406d8a1e00f6168840c805f155c5ef82d118da04fa011c32b005a044c017862d024e073c0929205008a157416b802b127200f436086f30dda0dcc0418231004601b2041c02d0c5a073c089855d05ae00bc01e8557008a0ae490286ed06e61bcc3608939024a044c01581270392073c105806d070e2aac6288d6b010637dc659408386e619a404180af1fae41341ac80a2815f11ac1b985ff20960dcc80c80a3962a26241028b308107016c7e78f2f21ce431c81f90f103ce01ec06582e1098e48fa036d06327322d4c555855121e100f691487a4805f164482e8c75036d00b63bf802f00da009c016905d031e06da016c4f31fc201b41f6840301aa00740138557005e) (q (ReplayFast.packedGroup 6 0xd43728cd10e7e165c31b82a70d9a073478b801f10a2212c5b78858803f020403d814702aa3bdc2918f4a803b1afc01e800b010201ec03f80931e4e2eac1c383850552074479e8cf9003a007c021869f0dca4b9c330404380f6020403f8f27107616cc7a88f4d0da2043200fc093003a002c5d581d1010201ec01e8e1300fe3c9c1c282ab003e380409282a721ea3a0200ec6bf00162eac0e88cf9010201ec01e8e131e2e01fc79383851e7a069c15583870156002405983cb003a007c7008125008601447108f41054e1b347408f330d5e1e3c1408f4b1e9e3bdc78f814f06b204e200ec07b010201fc793801d00de0e9420281810f8e0c1c78f4093807a018e24384cf01a900f6005807d00f601fc2c3803d03561fec5d581df1dfa0aac1548093098602646d0802d03562eac03e807f00f63bf415582a9012600d43fd81ab1756161c0ef807d00fe01ec77e82ab0552130c04c82a7199237340314099841a045c23f91bc8127161c0d581df0ff63c1400b847b08fa083400f802d00c615bc06286a31aae1a140ba84ff01e2151c3c040638b0e06ac0ef87fb14f20f8c116869b05b61ccc1c5403d806a00f40508017129a00f4050800b0c661af42c38cf9067e020403d810b12fa018c79e80931ea1018e35e858719f200f400b80a10016018c2ba847d01421af42c38cf9002e018c0d486a304920bca031c07d00f601fc5d58efd1dba26947868f01129a1b4403180938c76024c470406380fa01fc4638ded11bd00f603180350dca00f2031c02d0d7a161c67c800b00fa01ec03f80e507e2018c77e89a51e02024c063812c80c71af42c38cf9005a03941f8800b010201ec03f80631e4e269479e80c1018e024e4b083971195018e35e858719f202e2005c0cb006a1b9401e80351132018c065800b013e0914372869f00fa020403f8d7505fa403a031c0cb0dca002c04f807d0102018c6ba8d1e80c7024c04c8ee700c60b2c2d792d30719032e005860301961bb48d4811b122e1bb4316809f00fa020403f824109e2403c16386868237032c00586030dda46a449280cb0c5a3cdc00586030dda46a41f8891300fa02044eb859909de20c408d88b921e622aa08dc07d0102275c27788310fca15ec2cc807f147a1edc45440cb8196043601689248197032c091809f021a020408d890316ae2422091c07d010224fc47089611262275c2cc84ef1062048a075c4c90809034e1cc88b48197002c069858701962584470807d00fe03ac4658a3d0af620cc434859721e622d2075c00b01a6027c2c380cb12c20264040806309863d144ac85970ab635042808405073e1a842678d988197026404f807d00fe032c07280eb026a40444d29022826b01f4040807f09c2244445e8a3d0f3a13a4502890881d7027c07584e1025b24441cb88bc81d701f4040807f205e40441638edd202a40dc336903481cb00d444440cb80c6165c59d80cb11a2237c02c88e68197229c040807f019624244578399148d032e3fa80590f922db4459400b80fa020403f800b0dca1bb406580e5035603ac46c893b127e250c25f8a050eaa28f2075c1ab013e030406388e11196027c03e807f01d6258448887f50f9226f41bf40eb80fa01fc51e879d0af6139c41980eb0fea37cc2cb81238f6e22d2075c09f01810396065800b0dda1b940e581cf013e06e403e808100f601fc072924301d6048c3e481350fd2234448888bd025a240a09ac07d010201fc4708961119624c4096d1db1479048e03e807f137a048c46b8935147a22fa091c7dd101903ae05580010102350c67e80eb19c1039600586ed0dca027c0728597005a046406089251242046e03e808100f61fa402c87c91cae24ba08cc07d120a24ec49f8943125a249a072c0cb00161bb437286c101ca043601683f081cb027c06086a3005a2494072892f00b224c2072c1a7013201f4040807f13ae16643f090c109ce0b241c3838505561fd44a48e010e0e1cbc84a40cb80161bb4372809f0462034c06a80b9846206ac2ba80cb18ce02e206fd2430d4609bc29940d594061222069c08100fe236449d893f12862814274882f1bae22c2065c0c109ba01f4040807b00fe031c4708961119628f424d84ed0f3d031e03e808100f601fc3f487c9137a031c46388df147a256a063c08100f61fa43e484cd00fe1892060c07d010201fc468890d122224245028b571012240c2bd81ab147a22f205cc8ef120223a447c80590799002e0e9800b00c21b32051cccb036d002e040807b00fe1afc35e8603001632c40518cbc8017180c97c86bd0d7e027c0578341056e002c0618486815f180c929808100fe33c46c6813523c6364a051cccb2451025e93786028107137424d4075922a0102036c7551409018601a82a680b3020403d807f13d61fa2020c035114900f6153832480370cd40a2803d16b2274c00d8c8f19ce1a0404a82211ff237dc14b829904ea3dc4421845d0819006e01e8145008208744e98335164646c490b876f0cfe1a3c659894500363142020c145007a2afc37a83350d0e1b2c3408b49074e0104129854d0ca212ba020c33519ce087433d81330efe0fcc7658267053100f619a8681007a339419a86f50ca6310c343403d8cfe00f403a8713066a1bd434386811cc201d4771873c807b051401e902b13a500f60a28b8319ce) (ReplayFast.packedGroup 6 0x1d403e807f004200b4014803711720df47e68042805b01f403f88cb147a2382014c07d00fe00a451e81f311b100a60f984be80430024006801f010201fc3ce879f09d213ac3138405004201d480288db12921f8c0f989368043002c03a8889114200ec44c8133007d007e005808100fe21e4014879d09d2189c43a8405200a218a006c0090016020403f800d003e21e40368028803f01f4040807f003e1f8c3ad875909d226f45028a3d118d007e03a80811172237c30f839b00850036004808100fe00345028809100e15dc2bd84ed003e00a400080208053002c03a807d00fe219c51e886a803f007c020800b012e01d4468835511b1007e040807f140a13a441788090af601f451e8dd711510036020871712750026020800b012e007c014802d007a002449d858100c23302004c00b010201fc5028809100e13a42bb84ed105e375c457886500030034004800100fa020403d849d0936071c0e284df03f60fdc1908108807b00f402c803710dd00f643c86fb121100b6014801f0082002c04b802d12b233e42c1891c805b00b4020803d0016025c0238cf90b02160c1f84047812e24fc2c08c1d129100f637686ef127d00de040807f0fc61d6c2748624805b020403f8625001616d4020808100f62024403857709da21ec3f18d9510de020c4364029803e010403a88df11a2008447086ed0c5a041c46a402180ea010402c871711b1007e03a80e509f61b3c00f8075068a06b43f5401f803e165c02085850016025c3198cc11a26002c014802126362522014c08100fe00a43058a04805321e449d82010fc61d642bb84eb22fe1fe43d986d3078a170a00fc5850016025c0208d130c66330467a839d08fa007c010c00b010201fc4ac887b0eb613a44a48627049e03aa00fc585073a010400580970c66330400f887912761f8c3ac857722fe1fe463388f90a0e216448e88b3155a02a200fc47b08fa1614319808100fe291c1c98e77013a007c2048633013a12dc20a8d4521ea141200fc09d0c661614666400b808201d4044800a803b00d4449400b803a002c04a401d803e007404083b1004200a446688a90732370a014c00b003a007c01083b1006e01f4040807b00fe00a444288b7072a0dec8108f3d0f3a074c0f4881912c21bb44a8894c8053007400f8021076202041cb8dc2804301f404088b911ce2364455839b25521e7c2bd84ef1066275c36b929f11ad007e03e801f0b2e008401488b911564aa48e790f2805300d4010801f0b2e01f403f8ded110d00860058021003a007c1188943119a2214473860300fa01ec03f83b1116e0e541bd8f010f3a1c7c0f4881912c21bb40ec8ffb040a218403e83712035008600e801f046201f403f802111ce23341d888b7072a4032010c01d003e08c401088b900fa01fc1d888ab07364032010c01d003e08c403e807f00420ec445483992019008603e807f072e0ec4806401f80fe00a400f801d004200b41d890b4804301fc014801f003a008445c83b111520e6485a402180fe007c014801d00420ec4455839b2169008600f807f00fa37b200fc029003e0084023801f00c6074c0e78029039602bc00e800b00fe0ec481d8f8900de00f41058fc5028e120a01ec07f0a960da485982a70b72297401e406f876201fc8564063803e00a4010801d00f601fc02383b11e49011e0218399073622e2021c8ab072e22a2010c01d00f601fc02380210762010c7924047803a074c0e787d51249008646688e700f601fc79583b300423c92014c01f00164bf405185750d46483200fc00b003e0e3c15a80c30052132a01ec07d00f601fc46c8943097e220449f8a3d1022206200fc07f00fa344200ec6bb006a1a7c00e8d63003e00f40c584ca807b00746b1869f006a1aec2d68c7c803f00746b1801f0ae609fa00fccd110a60eba00ec00b0dca1a7c03e808100fe007410d900e803b002c00e86e5006a1aec0e982a70d990076372869f010201ec03f821b1e4d002e040801d00f6002c65d401d808e002c00f8e07003a00f406f4047803e007401e8ca11a062694051801f1a060074005807d00f63c2c7868f0100871b44016c8e7119a00861ca88b6803f00f400e800b003e320c351808100f601fc65e8f27175606dc57880ff004a1a7401085b30dca0bf2010c07b010201fc79380c309a63bcc7a88f43080a17f47a7401f814218cc2d984cf129d007601e800b003a098400f833b00160074130859300422d340f087eb03fe3102010c01d04c200841c28c2b1671008601081a70016007413086bf0672007c2c98f05054a1f0c94b809b00a2011c4ae83c31dba0d6c1b8807b0a9635544d484c11e75007e782894e803b002c03d8081012601fc79382ab17560d0479e801d007a007c2cb8d250ee2046401680c11e92249427080d311c1007e049808100f6002c03f8f2705562eac1c3801d0d7e007c351854b0086033c08b81e307d63cca021cc9900dd007e049808100f6002c7a68bab007a073404f8f16803b00f4031800b00f6007464f86bf007a020403f8f2717560e1404c80431b42078c78b8591013e3d3400f884e813f01f4040807b00fe3d242dd8927195624ea021c00b00f602045d5807f1e4e0e1479e86bf007a16cc0218f4d0dda46a467c831f124a07347968f170776235c2cc88d881332eac03e808100f6)))) (q (q (ReplayFast.packedGroup 6 0x2b202ec0af00ba000420740afa3ea0172056c9f7083d017602e83ee8157137403440a9868a0a3a051c13307dd0286319824921ea124a04fc2171306143c2ef409d8c5e1004221409b8b5a00b204cc4f50059025e2c78ccc81270664016408d980a00b2037c53f0f1901b60bd8a0880730dcc37c805504462dac0f7403783020dcc10c402d80da01bc01a8037007200b43ab853d156500e601b86ff006e106c044808d00d200dc01f85371586000456284e314e20e6401c408d958600dc1158ab281031864034407f8a6e01a203dc6c9089101d626f806880df00d4543406d806a2454563405f82ee017a034c0690112129a034c4a700d21b8427b803500ea2a9427e807f00da120c102839900d20efc3d5917f00de0f346eb843c80df129c000830d17ad01b60348d55094d01a60348035153d01a60368015153a01bc0368015094e1bc403484d5153101be03d806f0c7e01b400a84a710ee01d42fd840d0002060454c854f010501be036801512f901b603783cd00ea17ec260818100da01ec2538db9006a0dc42288a83139602dc241406d887a01d42fd84a700d213e40c0803500f601b431f8081081a3ffc3488dc5010700ec701408180d2005c206406f80de129a03fc03514d901ee03a8035154901a6253840d00020f34034807b061e01d401a8a6d04be2a9203ec6bf1b8a025203dc035143d01a603484f680eb01d46c784a680eb00d454c406d894e01b41e6806f80021032036c03512fa29b40368a830d961b1c36184a7081a30743178a1f061e289403786370c7212c454f406f80da2a0c50f830f0cd201bc03a8095007600fc4e58677040216f203acaa50d963134253406f80de18c4206406f881a1b2c25386c31ace0f340368035150629ec50f897d053a0c3c4628a6c80db129c1b686c71606129a034c915094d00ee01d803e80c73b3c676830308d501661048660803f011400f4053823a3b52000c05d00a6016400085ab078d0166376862923662bd2029c0010dda04cc31492448003014c25a86ed026618a401a8ce9066a0cdc19180630a8e152c29e86a300da2c0c14380db0bf21a5c34886990bc6216c29981670416023403a83b5072201ec000805903b629742ca84a100d10166000813300a60cd419b83230c521bb4031854b0d46151c29e8b0301b61a5c14385e30a6601d41da807b0d3212d4674885b04160e4404680350bf2059c0368059131a01a6246806905ea120c17690571d66054c7ce406985d20d7424183f100de16ec0348eae80df41442128ffa80d3054c72740018266014c19a8337064618a437680630a961a8c2a38b0301b61a5c1438db70bc614cc03a83b500f61a6425a8ce910b6082c1c8808d006a17e40b3828100da01bc4c68d290972000403e904f203e0d747cc8ead00d2447a03ec0c905da02c448783c90b76054c7614001a1363b1c8ac90812052449417a81ed000101ee6d0876c80df18a402986ed00c6152c2a38b0301b61a6425a8ce9050e216c35186970bc614cc105833506460cdc03a83b50722023401a85f902ce01b417781db00de11d48924075884e1db2037c133076a27c41c8847506b901b63768289051a1e14731406394aa0a1c35c40538dda23d2026c38100c6014c0268ecf06560abc05640638d323ffa026c053048a339c318915706563ffc12b86970d16178c16a82db0552013429983b501f1014e3188053063e1482030c0351509017637386290cae2d8c3c480c480b3017407092d10bf1014e37386550cf9011e2c5838916c100ce3178e68803f1bac3538763075204a404a82ff036234e400f4001800200ca021c0010d25010600092d6807b02f4916825080772a5c5574037806a2b1a016c035159100a607d8142804305cc105401f836606c400c8258803b2ac44e88085144d00361a6812f0a1e0a2c20582d11545002e255877d03c603cc218400999ee0dba000c07501ca0004004803510f90026004807b00fe00d4006800b10321e1c27587e3007d002e005803500823494450400b806a007420d800d006a010400582a7007e228401d86ed09d61ecc6d483090d0d0076006800900f601fc40c878703d213ac3d887e322f62152006c08900810026005801e800301040008d8f0039000600089250082003400089430dde002c04b802080030034004807d0102000449380290eb21f742b54029801a000401483f1008201f403d81c7020610b2000c0410dde002403e808100fe00b440384ef007a0004655800912510006004802900821bbc016880709da20242bb800b012e01d4099803711ae24c40008353120500de016880709de2032016c0410dde0024040807f005a00f45028627006e1014099919b0a9e248201ec07d010224bc2b487cd123900de040807f006d00b6020808100fe00b44a380378c4e10143508f13081d00b63f2857b00821bbc03a807d00fe18c401688df147a231c5b58589123900b6040807f0c4e3b3c20240298016003443980410dde002c04b887100431624029400d8016003400fc03510c5003601a88a7006a002403e8081001a1f8c3ac87dd13ae2252006c07511110026004800d0082002c03a8035017e218c444803f0fc6080427587b3100a1c42006c035114d0026020807500fa01fc004801f001a231c46f8a3d0f3e13ac3f1808912750036004800d003e) (q (ReplayFast.packedGroup 6 0xbc59581210161008e00e80130012056409e82c3003e14fc63b8d89027a002400e801302b20b0c00f853f004600d423881810105008e2798780803f0dcc11180552089007600e848306d6002400e84830a7e23cc004801d0906059c0ac853f027a2c4c161853f18ee362409e84f31b661904011401d807a056400a8013027a059c27982c3003e36cc00e86410046011447f80fc803b04f40ac8009003e00e42878015002605141f98ef509e61a3c34c80f5068e3d9484a8049003a047200fc13d02b20b0c0a280150026025c2878d1d0212007c057846708e21a644789095009200747a9410982b2051409e82c3002a004c1f980fd200e18c408840fd911e02c2057c13d012e143c0ac81451a3a04ec161801500260fcc0b3801f08ce11c404f812b1ea6223c00e409f908e0e2c3188752812f04f40ac8015058600fc03f8df880730b0c0424037858636c2009c113024a004c2878f14804711c46b24013827a056400280370226049401c8023260e0b0c3839205090600240b384f30a26100c01580850026025c09e8239047609d46c4846b08e2060409a8ff102a245aa04bc2931cba23cc6bb401380f20a1405d8013071e1a3c6bb40859fa2441c0a8814f1d4647148224037807a04940898783080604f40ac9205000a00ac38e803909e60ec41b9803716a61aa46d580fc8073008c04a813d0f06100c38e8159240a00ac04f8373015e430a004c009240a4c42004d311023e03c4383816700724c440378403023e058c090853f012e1afc0788159027a13cc0428d7f1eca3624320852711da002424284d108e209ac161915d1dae04248b54085827a10f40b38039262201bc201811f02c6048429f809701e20564279815b1ade156c2938b2b0126034c0b68ab113a211a40428f4b1c4204247a1416d827a289a0adc06f080649f204bc0f10c5e283c3838049012d00e609e817102da105c18c834f01e21c1c6c4803902da05c418c834f2622058c14a813d082e03c43838d89080600ac13a815b08d505c60b68417080603c49888163063200ac11d829482db059c037931082cf13cc36585910a2214340b3933d08861a2c2f28d050a3611820b3c16701e21444365804f24b9059e28685110d9631dc2f8415d89e61aa498a8dbd046e0d2c1a3415b887a29dc5138aef1502117c13141598a760564205845882b304f41f7413f9d9a158c769413d8dfe1a8c29e84f3232e10b209dc6c3030504d621e8ed71d2218fc70840ab956202ac01f4129899e350417c8aef023702dc08d411d85863cd2071c6c9061e03a407187b30b2e1de2071c45b085218dc1c982148183034c6e680b90059009e01380190f2a3e4406980928147147c016403d8dee00f43d48134813f15e401ecd31006a027c01e8abe813f34c405185a71a6200d4071809f15de047458c8393087a2bac0608ab0823b34c401a811d01c62afc0ce91eb00ea02c2060c4770181038e01a8d3102522afa04fc0e31a62027c01a86a903362afa04fc09f0e3a04d669883fc813f34c404f8035023a2afc2358335006a47ac080c08115d5027e698846b023a0cd41848d31006a040440a859f157e00d419a8327144e0ccc37b858923d61e0c1fa841125a201d4558849f013e274208ecd3107dd0406577870315d5038e2d2909e80eb2bac03a8ab0819f033c830906b01f239d2067c0cf0216046473c40cf9ce603fc833409981fe046424b403d8582162408e401388160d5c00986c31cf600f2009c013019e0262009c40b06ae038c5c185911ca6033c0f1840b0806105c2848013202603f611e90c2819f3ffc205835701c602f405d8417217e2e0c142828b1cf61b1c3658d71056604044f3837307be0edc067877d171e06ba067c40b0516105c1428fff06ae02ec15981011cf61b1c4f380e31706104401a8fc101fa1dfc161833113a1026620b8035026a105c7e0840b06ae02f46b880e31706104421e8099019e07044fe8a1908d201d488140998906102c1ab80e31706104404c80b70d3a145407e81c1012627f450c852300ea3e5409ccfd1028e411209ac42d13ce1b047e04117a21614e48888117220104b6085910a82530bdc1f74123816600b208ec0390d762d841f7411b8166026c0164069885e01a208cc43900d1045e21b8068821b10d4034410b887601a2084c43f00d1041e223806881ff114c03440f9888201a2075c44f00d10396222806881c310cc03440df889a01a206ec4e300d1036e22a806881ab15842d940d38ac21222067c5610365032e2b081b6805b0f8c01640c9873e00b2063c377005903162d5802c8183168401640bf835600b205cc587005902de2c1802c816713ec01640af8472108200fc71d003d029e26b89b88067163c019403d81ba00f200dc0350035003e0b5800e80c7135c130404d80220fe2025c05d1a51011e02580a680730fbc0268aeb1d9e00e457786690302095c21e846b0c7a19a45588631008e2afc95d852b0105011e0168e43085500e6577804d15d600e40238a93087a29dc1cc861f157e11948f74039809a2bac21e801713a218c4577803f016600b42c28abf0ebe40c425e80af00d2341424185070072018c3f8400580ba0012059c43d01662afa031c80100c502ce6b68ab10ebe01a4271846f1b36258c1f740b1803a32fa057c63307fe2b9a056c0350d76) (ReplayFast.packedGroup 6 0x6c05c8d7c803716d4367859901aa006a028c02300ed006e0118fa51fda051c0a4906913723b4a001c0230372004c02785b50d9e00340a283b100ee0dd4001859901aa3fb407790328007008c36783b10172077400187ea80270024006803500ba008c0098035009e16d4367800d028a04bc00d80690762345403b80b9017e014c89c8af91bcd006e0a286cf0a6a01fc011812f0762345403b846315f202a2009c009004600d40278067028a004c29a807f00c208146ca8abd0092118c07b83670e622ae2009c03500ce0514097804f001a01a405c801b009644c40238fd900261e9c0959053078205347574013806a006c0258067028a04bc02780690172004c386401b806a019c0a2812f009e040c03480b9074233247008051017e44e40fb85c50fe619140af8049001244c488c8547003501a60248a7480cf002401a800d00bb0dc420d40558ab21712029c023044d013e01a8029007d012e0118a6914d501260118061073229ba023c0210a46028a01ed13501c203e488c830b1d5d009601289cc801b002423c800c80731d1c004400d806a003420d403380fe0fc2006c0331d46003401bc791001100ce0048035006600dc09c8f95007205140028547025e01ec58140378046002401c8035006641140a280370d46150c2a3803f170607f410289c91d1e1aca01cc035006641140a29107029e05547e88f95006f03c40028a08806700243a38023028a26e2012c03514de0094015802f806a25d2015c6ff001100962078027004601840fd802507322cb439887ab09b245fc27286371b810096014802300120fc4351806103f619a401a80250dca1d5c0f5853501ba022c066830f07260e545108a7d04ae3ffc264869900b100a60448008804f00242078001006a2af2012c0351581008e48a8008803f037c0708ec2803b007407f80e502323ae200ec01d1d7e01a4764401d820e042c8a2400d801a440407f90fa8037037c083803c802b00242a380d88027165c091400d801a03e408c8ea2801b04b47534009806a2afc002c13d07de0024006853f214e02943658417000a17cc9468706800b002400680a5240a20e412b8b2b027a00140ac877f058600d4058400d89e60024006815900260a2c00e813d06e62e0c447800510721dfc00a801a803b15242fc4015802a2e0c16184170a1601c4058401b82b204f4006837300262e0c447801500121dfc41c8005058613cc0b080b08027056409e800d06e6005424180090efe20e400282c30546004c5178a13082e100c3658ce900362bac01f807f22d23b440408149005611ac7f580fb2629006e71b8fa301b63e9a009c13d001a0dcc0ac80090efe20e400282c30906004c04883d10546005400d801d08d61aa42f0931517e63b3c0eb8615247609f413b84d30fae0ac40338a26803b0564004877f1072001409e82c30906004c029800d06e600540804013801a04f40ac80090efe20e400282c30a4a148c009801b9c6e3e9c07c8f9e8027082c04982a306e60ee4241801322da40d476a915b0ac61c04086916720d6452c13983d52392142c60e8ddc8027024c00980e101f23aec733840301a604fa009c2a31d86456481380df02a6158c89f906122a2050c0148026801b056409e80090efe20e401b80058c520174004813d09e600140528daf18e6318428c801d0d321a2c36480c3017a069434382c51a7e48ec10584bb06220cd41b983bc800b056409e800910721dfc006853f000a323c00f8035015500360048a130d9205643bf862919b2105c05b813d001a004c2f682df000a006c0c4818d0cba1a1a00dc15900121dfc3148cd9082e284c05b813d001a004c0a0801a803b1b24025401b8c523364126401380ba398c2f2928d193246f406a400d800a323c1b980248013056409e80090026120c011800502660074287800d0036009611180552096411c075801e803b18a409980051d1a0072011c13d0026120c004804f02ce056427980230c5e104417b802f08da258c1f48be10e4e11ac01280f101e61a44345801d247600e4024828b07a609f404f875304ae483415d81a10066133c17c8b950536011c08d8069021a068c09a4049a20243e4034910a8073008c208815912c6002402783e9022a04f4037402f95b2008e09e800902ce0564011802f024e044c01c87830092497c0b286c3012a0574037c10108d5012609e815900721e0c161910b027a056401c878305860024145914b008b3b5401ec10d22b500e60178113080e0022017c13d0026120c004815909e611b401c84030a1e00342f685ef005e362401e808501d636d43208722807b03c4683821e8073002401192dd002604f40ac87830586007c00a80fc805f003408b82c32215008e12b80088027059c0378403021e0934004c0130012008c2878178804736bc009c009027a004c5dc8ca5233a283c04e846b0d1610f491d8597006647bc0958465025100761b9822300aa41048218069003d004e011813d003a004c00481670206056401782c3003e14fc090811f00de1f9c2018597027a00fc53b89d1152635fc8d6820115022bbc1ca8d5d013500be011813d003a002429c802f0e3a1f9c2cb803514ee289c5778a9306c62baa011c023027a056401a80748047008c29c801d0012056409e803909060dcc0424039827a008c00e87830026))) (q (ReplayFast.packedGroup 6 0x3f6c037808f1fe5003682a856500da010a004c005028a2b0400d85650b2e166400440038052001401f8001001a081401e803101ba000a006c005157a00140198001007e03742e287ef22fe00340668030801b108c4be4007805200d40008007001700140544007800a00d401f80a5000a00640088001000e01447e48145008a00d401f897d001a02ac00580d5158218ec68d400b8016010a008c005028a00040038045006a00340088269004900460028035000200ec0018ac0800f001401a803f001a051400e8cdb1992004403f80170042001c0099130802f001401d87c3002e3ee2010c005006a00fc03f80a500a9001e0028065000e3a1c74d8022802301c4008401f8cda19ac0414011806a336c00e800d0002001401a8145001e1b1c3608011003e082c01b401f800a016c01a8145042201ac5048015248e01cc44b4011800a00d41d0801100be07240ff801f25de0adc02b82d6803f002c1c5801f0fcd0076002803f028a04bc0208f73003708140fe8046801b00d4056801b003a00a401f80b1000a08140a28a21000a03a43d58a6f22fe01247b58e5b0019007600280011581006e05680b10052001401f803301ba08144c387f90afa03a4510400d8b2e0022005c005001e1b240598009017e031404080c900d233241a280a1018100260598071001e1b2402d827900590006030800f0056001400d8005001a01dc35d8061009e002c0008e45014e00241038005009e029c03086bb183a00d40988da28013001403b80090a46013c006800b0002391405380350d96164c09882e700a601344ba4009800a003400580011c8a013c35d80090b2647943ca8d4f18810026027800d0016000401a81dd000a31ac73f4001800a00240fb8077006a14d4030804f000202242cb804b07e217043fc857d077e29bc1ca8a7c8003001400680610002002404980a303ee002c03b8035009e018c20c8d9f0262091c040829304ae00140048035009e012c1f88abd0076038c510400b80120084005800100220164031801c80b30184027809680430184027809b017e0222005c077001a00d435d806100160076002800d00121aec030804f083247940658095183a3b3c7ff825709b61a6403a80588017164c00586cc801b0014006801d00a62e0c051803500321df441f4019800a006a006c005010e01dc00e80531706017405180350d7601840278021001a1a5c299807b003201e405d80af0c82025c0d3802480f7001404d80a3006a3ecc06583c10d96463403e400d8d76013c34e800d23f214740598503019601ec0f183850d961f2c0424087800a00d400e80530d3217d455b400d800a00d435d804f1b7a0032042c6bb009e076c03e91f901950136042804d01210216067828301320fea041c205010e261a037c63f087901b62cc808c801b01b4006405f80be0032010c021001901ae142800c80bb0a340064057850e0032029c28b0019004e009800c803b117400e404d809a046407f8e34809b38ec0858fa08047008c02680e5020e3ad2026ceaf01be44d2011d1191d5603fc88e4001806a00040028ab6800300340298013001e00347678053030a000435d800901463704011804d012a01ec04f862f000a147464a801d23ca08a2000c05300de003402981850106178400080571b31014e02b806b00ba01dc01580398106021402e80410d92014a00fc08301a9007600e801e806f1b2405a8d68801b00dc05b8039006a00fc06e800c816f02bc00080ac8163001402540af800a103a056c0350157001455e40a980922b02042c05b0a5e14c406a80b280a707fc0454045810a014a00fc0a9003e0112054cebb229603e489f40a78832018c05640a5840a012a004c4d70011008e011848080fb01f4004400180020022008c0230021028e01180a70011018e0318008813f46cc004409d804604da026c0230099025e011819e8127008c073408f80461cb2045c023217502260118742810b008c68a408380463682040c0231af901ee668800880ef1d5c0044075804624e2038c547001101be2a1800880d71ac400440618dca002202ec6ef0011016e351800880af1a84004404f8d3e0022025c02300c1011e01189c88087008c1d840418046088a01ec023152100c60118a9480271abc004400f832a0022001c035009200240078003002600d4027800d1f363f6402e80230b6a05140a481471d5e26e4829400f804600240018013006a013c2da800d001e05ac0b4841b04ba012c7cd8eaf02ae44c42a3803d2241003e00d81b90006004c01a804f0b6a003c02486cf001a3e6c82991330a4644c40aa841b02de3abc02b80d10062011c81181e501da010c08280d50e6a167425c84d3099e49ec0209121226e44ac32383e6808f148c8988231224201ac895404381da329c762400f801a165c2cc80b9011a012c02385b680070024009804f001a000c00783710415003e0048023001a1b3c68a800f07620dd41da830506020b7403b8af91856010c351805b0a4601a41b8851680d3008c3f5405b801202cc0638a030995010e2da86cf0b32035481990691f4a435c85090c522de079406b81bb03ea03b402d822f011e4a0c32180428007013c001801b00cf008c0c983930d9e0ec405f85990ace396a00dc0350049000e01a80250046004c01a804f0b6a1b3c001841b00a2) (q (ReplayFast.packedGroup 2 0x4005800700060514000802900e200e40074007800a000c0a2800702060004014800f007e1b240048155029600945608d690116019c7d740098006003c3648029007e01c40a2800702060004004808b06c201ac00a800d15da00c4102906d20aa007c047906e801b051408186c9011600fc0068147013a) (ReplayFast.packedGroup 0 0xa00043348026800300ac002802f006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39714 : (runProg 6 (evenMask 217) (s39714,get4 s39714 0) p39714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 54] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [36, 43] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h79 h84 h91 h94 h99 h104 h107 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s39714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3803,(R Z7302 u104 104),(R u1 Z4 1)⟩,⟨Z774,(R Z5034 u60 60),Z774,Z774⟩,⟨Z1744,(R (R Z5748 u60 60) u117 117),Z1744,Z1744⟩,⟨Z2623,(R (R Z6684 u104 104) u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4227,(R Z7549 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5338 u26 26) u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1918 u117 117),Z5972,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6811 u99 99),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z436,Z4511,(R (R (R Z7752 u28 28) u99 99) u116 116),Z436⟩,⟨(R u71 Z1172 71),(R (R Z5427 u91 91) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),(R Z6216 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z6923,Z3320,Z3320⟩⟩,⟨⟨Z589,(R (R Z4797 u26 26) u60 60),Z589,Z589⟩,⟨Z1484,Z5563,Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z6452,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3525,Z7083,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3861,Z7364,(R u65 Z26 65)⟩,⟨(R Z806 u79 79),(R (R Z5198 u26 26) u42 42),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1763,(R (R Z5788 u42 42) u60 60),Z1763,Z1763⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z6725,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4303 u26 26),(R Z7624 u104 104),(R Z294 u69 69)⟩,⟨Z1044,(R Z5360 u26 26),Z1044,Z1044⟩,⟨Z1955,Z6032,Z1955,Z1955⟩,⟨(R u121 Z3046 121),(R (R Z6841 u28 28) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z482,(R Z4579 u42 42),(R (R Z7777 u99 99) u104 104),Z482⟩,⟨(R u84 Z1213 84),(R (R Z5462 u60 60) u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2221 107),Z6272,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3375,(R Z6966 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z623,Z4846,Z623,Z623⟩,⟨Z1574,(R Z5586 u60 60),Z1574,Z1574⟩,⟨(R u107 Z2428 107),(R Z6516 u104 104),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3596,(R (R Z7156 u99 99) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3986 u26 26),(R Z7445 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R Z5245 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,(R (R Z5853 u50 50) u117 117),Z1828,Z1828⟩,⟨Z2837,Z6751,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z329 71),Z4403,Z7675,(R u71 Z329 71)⟩,⟨Z1088,(R (R Z5381 u26 26) u42 42),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R Z6084 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3195 126),(R Z6863 u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4666 u60 60),(R Z7799 u99 99),(R u107 Z523 107)⟩,⟨(R u121 Z1271 121),(R (R Z5503 u91 91) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2273 107),(R Z6324 u99 99),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3425,Z7010,Z3425,Z3425⟩⟩,⟨⟨Z663,(R (R Z4899 u60 60) u117 117),Z663,Z663⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5642 u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6576 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3647,(R Z7225 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4047,(R (R Z7469 u99 99) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z908,(R Z5309 u117 117),Z908,Z908⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R u58 Z5890 58),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R Z2874 u117 117),Z6771,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4459,(R Z7732 u116 116),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5408 u26 26) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,(R u58 Z6145 58),Z2044,Z2044⟩,⟨Z3259,Z6888,Z3259,Z3259⟩⟩,⟨⟨Z573,Z4727,(R (R Z7828 u99 99) u116 116),Z573⟩,⟨Z1432,Z5527,Z1432,Z1432⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,⟨Z3469,Z7049,Z3469,Z3469⟩⟩,⟨⟨(R Z703 u94 94),Z4971,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1658 u94 94),(R Z5698 u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2535 121),(R (R Z6636 u99 99) u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3738,(R Z7270 u116 116),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3809,(R Z7330 u116 116),(R u1 Z12 1)⟩,⟨Z780,Z5041,Z780,Z780⟩,⟨Z1751,(R (R Z5762 u42 42) u50 50),Z1751,Z1751⟩,⟨Z2652,(R Z6704 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z269,(R Z4263 u26 26),Z7577,Z269⟩,⟨(R u84 Z1008 84),(R Z5345 u26 26),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5988,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),Z6820,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4539 u117 117),(R (R Z7760 u28 28) u104 104),(R (R Z464 u26 26) u42 42)⟩,⟨Z1182,(R Z5432 u91 91),Z1182,Z1182⟩,⟨Z2171,Z6232,Z2171,Z2171⟩,⟨Z3325,(R Z6927 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z594,(R (R Z4811 u60 60) u91 91),Z594,Z594⟩,⟨(R Z1495 u94 94),(R (R Z5573 u50 50) u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u126 Z2386 126),Z6464,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3534,Z7109,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z7380 u99 99),(R u65 Z33 65)⟩,⟨Z811,(R Z5208 u91 91),Z811,Z811⟩,⟨(R Z1790 u43 43),(R (R Z5826 u50 50) u60 60),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 Z2809 126),Z6731,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4315 u91 91),(R Z7636 u99 99),(R Z298 u69 69)⟩,⟨Z1051,(R Z5366 u26 26),Z1051,Z1051⟩,⟨Z1968,(R u58 Z6041 58),Z1968,Z1968⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6847 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z486,(R Z4627 u50 50),(R Z7781 u99 99),Z486⟩,⟨(R u84 Z1220 84),(R (R Z5472 u42 42) u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6288 u116 116),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3382,(R Z6977 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z632,Z4856,Z632,Z632⟩,⟨Z1583,(R Z5606 u60 60),Z1583,Z1583⟩,⟨Z2435,Z6532,Z2435,Z2435⟩,⟨Z3613,(R Z7183 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4006,(R Z7450 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R Z5266 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,(R (R Z5860 u50 50) u60 60),Z1832,Z1832⟩,⟨Z2848,Z6755,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z335 7),Z4409,(R Z7693 u28 28),(R u7 Z335 7)⟩,⟨Z1108,(R Z5396 u26 26),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z6100,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),(R (R Z6867 u99 99) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z548,(R Z4683 u50 50),(R Z7809 u104 104),Z548⟩,⟨Z1317,(R Z5507 u91 91),Z1317,Z1317⟩,⟨(R u107 Z2277 107),(R u58 Z6333 58),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3434,(R Z7022 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z679,(R Z4939 u26 26),Z679,Z679⟩,⟨Z1638,(R Z5647 u117 117),Z1638,Z1638⟩,⟨Z2484,(R Z6584 u104 104),Z2484,Z2484⟩,⟨Z3671,(R Z7241 u99 99),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z163,Z4069,(R Z7480 u104 104),Z163⟩,⟨Z917,(R (R Z5313 u26 26) u91 91),Z917,Z917⟩,⟨Z1879,(R u58 Z5906 58),Z1879,Z1879⟩,⟨Z2878,(R Z6777 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4471,(R (R Z7736 u28 28) u104 104),Z387⟩,⟨(R u7 Z1143 7),(R (R Z5414 u26 26) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,Z6168,Z2052,Z2052⟩,⟨(R u126 Z3293 126),(R Z6894 u99 99),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z577,(R Z4749 u60 60),(R (R Z7844 u104 104) u116 116),Z577⟩,⟨Z1436,Z5534,Z1436,Z1436⟩,⟨(R (R Z2319 u46 46) u61 61),Z6408,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3488,Z7060,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z713 7),(R Z4985 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5703 u60 60) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6652 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3754,(R (R Z7276 u99 99) u116 116),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3825,(R Z7338 u104 104),(R u1 Z16 1)⟩,⟨Z797,(R Z5049 u60 60),Z797,Z797⟩,⟨Z1755,(R (R (R Z5775 u42 42) u50 50) u117 117),Z1755,Z1755⟩,⟨(R (R Z2662 u99 99) u116 116),Z6713,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z285,(R (R Z4274 u26 26) u42 42),(R (R Z7595 u28 28) u116 116),Z285⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5349 u26 26),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1928,Z6008,Z1928,Z1928⟩,⟨(R u121 Z2958 121),(R Z6824 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z472,Z4551,(R (R Z7764 u28 28) u116 116),Z472⟩,⟨Z1198,(R (R Z5437 u50 50) u91 91),Z1198,Z1198⟩,⟨Z2180,(R u58 Z6245 58),Z2180,Z2180⟩,⟨Z3337,Z6937,Z3337,Z3337⟩⟩,⟨⟨Z598,Z4818,Z598,Z598⟩,⟨Z1499,Z5578,Z1499,Z1499⟩,⟨(R u126 Z2393 126),Z6480,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,Z7127,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,Z7387,(R u1 Z37 1)⟩,⟨(R u65 Z840 65),(R (R Z5218 u91 91) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5832 u117 117),Z1820,Z1820⟩,⟨(R u126 Z2816 126),Z6737,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4343 u91 91),(R Z7655 u104 104),(R u7 Z306 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5371 u26 26) u60 60),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z1973 u104 104),Z6056,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6852,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z490,Z4639,(R Z7787 u104 104),Z490⟩,⟨Z1224,(R (R Z5492 u60 60) u91 91),Z1224,Z1224⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6300,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3388,(R Z6993 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4881 u60 60),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1602 u79 79) u91 91),Z5625,(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨(R u107 Z2444 107),(R (R u58 (R Z6549 u28 28) 58) u104 104),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3617,(R Z7197 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4019,Z7455,(R u65 Z70 65)⟩,⟨Z899,(R Z5290 u60 60),Z899,Z899⟩,⟨Z1836,(R Z5866 u60 60),Z1836,Z1836⟩,⟨Z2857,Z6760,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z339 7),Z4427,(R (R Z7716 u99 99) u116 116),(R u7 Z339 7)⟩,⟨Z1121,(R Z5400 u26 26),Z1121,Z1121⟩,⟨(R u71 Z2019 71),Z6116,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R Z6874 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z555,Z4699,(R (R Z7818 u99 99) u104 104),Z555⟩,⟨(R (R Z1337 u94 94) u122 122),Z5513,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2281,Z6348,Z2281,Z2281⟩,⟨Z3445,Z7026,Z3445,Z3445⟩⟩,⟨⟨Z685,(R (R Z4950 u26 26) u60 60),Z685,Z685⟩,⟨Z1649,Z5651,Z1649,Z1649⟩,⟨Z2493,(R u58 Z6597 58),Z2493,Z2493⟩,⟨Z3679,(R (R Z7252 u28 28) u104 104),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4083 u42 42),Z7487,(R u84 Z183 84)⟩,⟨Z943,(R (R Z5319 u26 26) u91 91),Z943,Z943⟩,⟨Z1893,(R (R u58 Z5926 58) u99 99),Z1893,Z1893⟩,⟨Z2897,Z6785,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z415 65),(R Z4490 u50 50),(R Z7740 u28 28),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),(R Z5418 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2056,Z6188,Z2056,Z2056⟩,⟨(R u126 Z3303 126),Z6904,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z581,(R Z4786 u26 26),(R (R Z7848 u104 104) u116 116),Z581⟩,⟨(R u84 Z1440 84),(R Z5540 u60 60),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2334,Z6420,Z2334,Z2334⟩,⟨Z3501,(R Z7072 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),Z4994,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R Z5707 u60 60),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6664,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3759,(R Z7286 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7352,(R u65 Z21 65)⟩,⟨Z801,(R Z5054 u60 60),Z801,Z801⟩,⟨Z1759,(R (R Z5781 u42 42) u60 60),Z1759,Z1759⟩,⟨Z2672,Z6717,Z2672,Z2672⟩⟩,⟨⟨Z290,(R (R Z4291 u26 26) u50 50),(R (R Z7613 u99 99) u104 104),Z290⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5353 u26 26) u42 42),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1946 u46 46),(R (R u58 Z6021 58) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2962 121),(R Z6834 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z478,(R Z4570 u42 42),(R Z7771 u104 104),Z478⟩,⟨(R Z1207 u20 20),(R Z5453 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2187 u122 122),Z6260,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3353,(R Z6941 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z4836 u60 60),Z615,Z615⟩,⟨Z1560,(R (R Z5582 u60 60) u117 117),Z1560,Z1560⟩,⟨Z2404,(R Z6496 u28 28),Z2404,Z2404⟩,⟨Z3591,(R Z7138 u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3931,(R Z7397 u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z5224,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,(R (R Z5841 u50 50) u60 60),Z1824,Z1824⟩,⟨Z2826,Z6744,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z319 71),Z4371,Z7659,(R u71 Z319 71)⟩,⟨Z1076,(R (R Z5377 u26 26) u42 42),Z1076,Z1076⟩,⟨Z1977,(R Z6076 u99 99),Z1977,Z1977⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6856 u99 99),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z514,Z4655,Z7791,Z514⟩,⟨Z1228,(R (R Z5499 u91 91) u117 117),Z1228,Z1228⟩,⟨(R u107 Z2269 107),(R Z6312 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3415,(R (R Z6999 u28 28) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z652,Z4888,Z652,Z652⟩,⟨Z1606,(R Z5632 u50 50),Z1606,Z1606⟩,⟨Z2461,(R u58 (R Z6565 u28 28) 58),Z2461,Z2461⟩,⟨Z3641,Z7203,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4035 u117 117),(R Z7459 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z5305 u60 60),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R Z5871 u60 60) u117 117),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨Z2868,Z6765,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),Z4443,(R (R Z7725 u104 104) u116 116),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5404 u26 26) u50 50) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2035,(R Z6132 u28 28),Z2035,Z2035⟩,⟨Z3246,Z6878,Z3246,Z3246⟩⟩,⟨⟨Z564,(R Z4711 u117 117),(R (R Z7824 u99 99) u104 104),Z564⟩,⟨Z1358,Z5518,Z1358,Z1358⟩,⟨Z2285,Z6368,Z2285,Z2285⟩,⟨Z3451,Z7038,Z3451,Z3451⟩⟩,⟨⟨Z693,(R (R Z4964 u60 60) u91 91),Z693,Z693⟩,⟨(R Z1653 u94 94),(R (R Z5670 u42 42) u60 60),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2503,Z6616,Z2503,Z2503⟩,⟨Z3694,(R Z7260 u104 104),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z189,(R Z4107 u117 117),(R Z7534 u104 104),Z189⟩,⟨(R Z969 u91 91),(R Z5327 u26 26),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1898,Z5956,Z1898,Z1898⟩,⟨Z2908,(R Z6791 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z424 65),(R Z4499 u117 117),(R (R Z7746 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R u71 Z1165 71),(R Z5423 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6204,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3315,(R Z6912 u104 104),Z3315,Z3315⟩⟩,⟨⟨Z585,(R (R Z4793 u26 26) u50 50),Z585,Z585⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z5550 u42 42),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨Z2344,Z6436,Z2344,Z2344⟩,⟨Z3519,(R Z7077 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z765,Z5005,Z765,Z765⟩,⟨Z1739,Z5731,Z1739,Z1739⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R u58 Z6673 58) u104 104),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3764,(R Z7297 u28 28),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3805,Z7321,(R u1 Z5 1)⟩,⟨Z776,(R Z5036 u50 50),Z776,Z776⟩,⟨Z1746,(R Z5750 u60 60),Z1746,Z1746⟩,⟨Z2632,(R (R u58 Z6685 58) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z247,Z4235,(R (R Z7550 u99 99) u116 116),Z247⟩,⟨(R u84 Z1002 84),(R Z5340 u26 26),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1919 u69 69),Z5976,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2928 u104 104),(R Z6813 u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z440,Z4523,(R (R Z7754 u28 28) u104 104),Z440⟩,⟨(R u71 Z1174 71),(R Z5428 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z6220,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z6924,Z3321,Z3321⟩⟩,⟨⟨Z590,(R Z4799 u91 91),Z590,Z590⟩,⟨Z1485,Z5565,Z1485,Z1485⟩,⟨(R u126 Z2380 126),(R Z6456 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,Z7084,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7365 u104 104),(R u65 Z27 65)⟩,⟨(R Z807 u79 79),(R Z5201 u26 26),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1764,(R Z5819 u117 117),Z1764,Z1764⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6726 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4306 u26 26) u60 60),(R (R Z7625 u104 104) u116 116),(R Z295 u69 69)⟩,⟨Z1046,(R (R Z5361 u26 26) u60 60),Z1046,Z1046⟩,⟨Z1956,Z6036,Z1956,Z1956⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z6843 u28 28) u104 104),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z483,(R (R Z4582 u42 42) u60 60),(R Z7778 u99 99),Z483⟩,⟨(R u84 Z1215 84),(R Z5463 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2222 107),(R Z6276 u104 104),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3376,(R Z6972 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z624,(R Z4847 u60 60),Z624,Z624⟩,⟨Z1577,(R Z5596 u60 60),Z1577,Z1577⟩,⟨Z2430,Z6520,Z2430,Z2430⟩,⟨Z3606,(R Z7163 u104 104),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u91 91),(R (R Z7446 u28 28) u99 99),(R u65 Z63 65)⟩,⟨Z859,Z5246,Z859,Z859⟩,⟨Z1829,(R Z5854 u50 50),Z1829,Z1829⟩,⟨Z2839,Z6752,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z332 71),(R Z4405 u117 117),(R Z7678 u104 104),(R u71 Z332 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5391 u26 26) u50 50),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z6092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3197 126),(R (R Z6864 u99 99) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4671,(R Z7800 u99 99),(R (R Z540 u79 79) u91 91)⟩,⟨(R u121 Z1279 121),(R (R (R Z5504 u60 60) u91 91) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2274 107),(R u58 Z6325 58),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3427,(R Z7016 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4901 u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5643 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R u58 Z6577 58),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3649,Z7227,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4059 u26 26),(R Z7470 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z909,(R Z5310 u60 60),Z909,Z909⟩,⟨(R (R Z1870 u104 104) u116 116),(R u58 Z5894 58),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2875 u117 117),(R Z6772 u99 99),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4462 u60 60),(R Z7733 u28 28),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5410 u26 26) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z6148,Z2047,Z2047⟩,⟨Z3260,Z6889,Z3260,Z3260⟩⟩,⟨⟨Z574,(R Z4735 u26 26),(R (R Z7830 u99 99) u116 116),Z574⟩,⟨Z1433,(R Z5528 u117 117),Z1433,Z1433⟩,⟨Z2310,(R Z6396 u116 116),Z2310,Z2310⟩,⟨Z3470,(R Z7051 u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z704 u94 94),(R Z4977 u60 60),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z5699,Z1659,Z1659⟩,⟨(R u121 Z2541 121),(R Z6640 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3739,(R (R Z7273 u99 99) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3821,Z7331,(R u1 Z13 1)⟩,⟨Z782,(R (R Z5045 u50 50) u60 60),Z782,Z782⟩,⟨Z1752,(R (R Z5766 u42 42) u60 60),Z1752,Z1752⟩,⟨Z2657,Z6708,Z2657,Z2657⟩⟩,⟨⟨Z270,(R Z4266 u26 26),(R Z7583 u104 104),Z270⟩,⟨(R u84 Z1010 84),(R (R Z5346 u26 26) u50 50),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5992 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),Z6821,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z467,Z4542,(R (R (R Z7761 u28 28) u104 104) u116 116),Z467⟩,⟨Z1184,(R (R Z5433 u42 42) u91 91),Z1184,Z1184⟩,⟨Z2173,Z6236,Z2173,Z2173⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨Z595,(R Z4812 u91 91),Z595,Z595⟩,⟨(R Z1496 u94 94),(R (R Z5575 u50 50) u60 60),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2388 126),(R Z6468 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3545,(R Z7113 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R Z7381 u99 99) u116 116),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z814 1),(R Z5209 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),(R Z5828 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 Z2812 126),Z6732,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4319 u91 91),(R Z7638 u104 104),(R u7 Z302 7)⟩,⟨Z1054,(R (R Z5367 u26 26) u50 50),Z1054,Z1054⟩,⟨Z1969,Z6044,Z1969,Z1969⟩,⟨Z3103,Z6848,Z3103,Z3103⟩⟩,⟨⟨Z487,Z4630,(R Z7782 u104 104),Z487⟩,⟨(R u84 Z1221 84),(R (R Z5482 u50 50) u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R u58 Z6289 58),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3384,Z6981,Z3384,Z3384⟩⟩,⟨⟨Z635,(R Z4857 u60 60),Z635,Z635⟩,⟨Z1588,(R (R Z5611 u42 42) u50 50),Z1588,Z1588⟩,⟨(R u107 Z2438 107),(R Z6536 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3614,Z7191,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4007,(R (R Z7451 u28 28) u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R (R Z5271 u42 42) u50 50),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,(R (R Z5862 u50 50) u60 60),Z1833,Z1833⟩,⟨Z2849,(R Z6757 u99 99),Z2849,Z2849⟩⟩,⟨⟨(R u7 Z336 7),Z4411,(R (R Z7695 u28 28) u116 116),(R u7 Z336 7)⟩,⟨Z1112,(R (R Z5397 u26 26) u50 50),Z1112,Z1112⟩,⟨(R u7 Z1996 7),Z6104,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3207 126),(R Z6868 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z550,(R (R Z4686 u50 50) u60 60),(R (R Z7810 u104 104) u116 116),Z550⟩,⟨Z1322,(R (R Z5508 u60 60) u91 91),Z1322,Z1322⟩,⟨(R u107 Z2278 107),Z6340,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3439,Z7023,Z3439,Z3439⟩⟩,⟨⟨Z680,(R Z4940 u26 26),Z680,Z680⟩,⟨Z1639,(R (R Z5648 u60 60) u117 117),Z1639,Z1639⟩,⟨Z2486,(R u58 Z6585 58),Z2486,Z2486⟩,⟨Z3672,(R Z7243 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4071,(R (R Z7481 u104 104) u116 116),(R Z164 u20 20)⟩,⟨(R Z938 u20 20),(R (R Z5314 u26 26) u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1883,(R u58 Z5910 58),Z1883,Z1883⟩,⟨Z2884,Z6782,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u42 42),(R Z7737 u28 28),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R (R Z5415 u26 26) u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,Z6176,Z2053,Z2053⟩,⟨(R u126 Z3294 126),Z6895,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z578,Z4750,(R Z7845 u104 104),Z578⟩,⟨(R u84 Z1437 84),Z5537,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R u58 (R Z6409 u28 28) 58),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3491,(R Z7061 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R Z4987 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5704 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2556 u117 117),(R (R u58 Z6653 58) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3756,(R Z7283 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R Z7346 u99 99),(R u1 Z17 1)⟩,⟨Z798,Z5050,Z798,Z798⟩,⟨Z1756,(R (R Z5776 u42 42) u50 50),Z1756,Z1756⟩,⟨(R (R Z2663 u99 99) u116 116),Z6714,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨Z287,(R (R Z4275 u26 26) u42 42),Z7604,Z287⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5350 u26 26) u60 60),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,(R Z6012 u104 104),Z1931,Z1931⟩,⟨(R u121 Z2959 121),Z6831,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z473,(R Z4559 u42 42),(R Z7765 u28 28),Z473⟩,⟨(R Z1203 u20 20),(R (R Z5439 u91 91) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2183 u122 122),Z6248,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3341,Z6938,Z3341,Z3341⟩⟩,⟨⟨Z599,(R Z4824 u60 60),Z599,Z599⟩,⟨Z1553,(R Z5579 u60 60),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6484,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3572,(R Z7128 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7389 u104 104),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z5220 u60 60) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R Z5833 u60 60) u117 117),Z1821,Z1821⟩,⟨(R u126 Z2818 126),(R Z6738 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4355 u91 91) u117 117),Z7656,(R u7 Z308 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5374 u26 26) u42 42),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R Z1974 u104 104),Z6060,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6853,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z492,Z4646,(R Z7788 u104 104),Z492⟩,⟨(R u84 Z1225 84),(R Z5493 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6304,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3390,(R Z6995 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4883 u50 50),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1603 u79 79),Z5627,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2451 u79 79),(R (R Z6552 u28 28) u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3618,Z7198,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R Z7456 u104 104),(R u65 Z71 65)⟩,⟨(R u84 Z901 84),(R (R Z5301 u50 50) u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1837,Z5867,Z1837,Z1837⟩,⟨Z2858,Z6761,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z340 7),(R Z4430 u42 42),(R Z7718 u104 104),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R (R Z5401 u26 26) u60 60),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),Z6120,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z6875 u104 104),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z557,(R Z4702 u60 60),(R (R Z7821 u99 99) u116 116),Z557⟩,⟨(R Z1338 u122 122),Z5514,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2282,Z6356,Z2282,Z2282⟩,⟨Z3446,(R Z7030 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z687,(R Z4952 u91 91),Z687,Z687⟩,⟨Z1650,(R Z5652 u60 60),Z1650,Z1650⟩,⟨Z2499,Z6600,Z2499,Z2499⟩,⟨Z3689,(R Z7253 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4095,(R Z7488 u116 116),(R u84 Z184 84)⟩,⟨(R u84 Z944 84),(R (R Z5320 u26 26) u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1894,(R u58 Z5930 58),Z1894,Z1894⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6786 u99 99),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4494,(R (R Z7741 u28 28) u99 99),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),(R Z5419 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6192,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3304 126),Z6905,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z582,(R Z4787 u26 26),(R Z7851 u116 116),Z582⟩,⟨(R Z1443 u91 91),Z5541,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2336,(R Z6424 u99 99),Z2336,Z2336⟩,⟨Z3503,Z7073,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z4995,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1706 u99 99),(R (R Z5711 u42 42) u50 50),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6668 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3760,Z7289,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R Z7353 u28 28),(R u65 Z22 65)⟩,⟨Z803,Z5055,Z803,Z803⟩,⟨Z1760,(R (R (R Z5784 u42 42) u60 60) u117 117),Z1760,Z1760⟩,⟨(R (R (R Z2692 u20 20) u50 50) u60 60),Z6719,(R (R (R Z2692 u20 20) u50 50) u60 60),(R (R (R Z2692 u20 20) u50 50) u60 60)⟩⟩,⟨⟨Z291,(R Z4294 u26 26),(R Z7615 u99 99),Z291⟩,⟨Z1023,(R Z5356 u26 26),Z1023,Z1023⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6024 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6838,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z479,(R Z4571 u42 42),Z7772,Z479⟩,⟨(R u84 Z1209 84),(R Z5456 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2188 u122 122),Z6264,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3357,Z6958,Z3357,Z3357⟩⟩,⟨⟨Z618,Z4837,Z618,Z618⟩,⟨Z1566,(R Z5583 u117 117),Z1566,Z1566⟩,⟨(R Z2423 u43 43),Z6500,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3593,(R Z7140 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,Z7425,(R u1 Z42 1)⟩,⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R (R Z5848 u60 60) u117 117),Z1825,Z1825⟩,⟨Z2827,(R Z6746 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u71 Z321 71),Z4374,(R Z7667 u99 99),(R u71 Z321 71)⟩,⟨Z1077,(R (R (R Z5378 u26 26) u42 42) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R u58 Z6077 58),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6858 u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4659 u117 117),Z7793,(R Z515 u43 43)⟩,⟨Z1232,(R Z5500 u91 91),Z1232,Z1232⟩,⟨(R u107 Z2270 107),(R u58 Z6313 58),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3420,(R Z7000 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z653,(R (R Z4892 u50 50) u60 60),Z653,Z653⟩,⟨Z1614,(R Z5636 u60 60),Z1614,Z1614⟩,⟨Z2463,(R Z6568 u28 28),Z2463,Z2463⟩,⟨Z3642,Z7204,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R Z7461 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),Z5306,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5872 u60 60),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2869,Z6766,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R Z4447 u50 50),(R Z7726 u104 104),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R (R Z5405 u26 26) u50 50),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2036,(R u58 Z6133 58),Z2036,Z2036⟩,⟨Z3247,(R Z6879 u116 116),Z3247,Z3247⟩⟩,⟨⟨(R Z569 u28 28),(R Z4719 u117 117),(R (R (R Z7825 u99 99) u104 104) u116 116),(R Z569 u28 28)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z5519 u60 60),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2286,(R Z6376 u99 99),Z2286,Z2286⟩,⟨Z3455,Z7042,Z3455,Z3455⟩⟩,⟨⟨(R Z699 u94 94),(R Z4965 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1654 u94 94),(R Z5685 u60 60),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2504 u104 104),(R (R u58 Z6621 58) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3696,Z7261,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4111,(R Z7539 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),(R Z5328 u26 26),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1899,Z5960,Z1899,Z1899⟩,⟨Z2913,Z6794,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z427 65),Z4502,(R (R (R Z7749 u28 28) u99 99) u104 104),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),(R Z5424 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6208 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3317,Z6916,Z3317,Z3317⟩⟩,⟨⟨Z586,(R Z4794 u26 26),Z586,Z586⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5559,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨Z2345,Z6440,Z2345,Z2345⟩,⟨Z3521,Z7078,Z3521,Z3521⟩⟩,⟨⟨Z770,Z5007,Z770,Z770⟩,⟨Z1740,(R Z5736 u60 60),Z1740,Z1740⟩,⟨Z2613,(R Z6676 u104 104),Z2613,Z2613⟩,⟨Z3787,Z7298,Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R Z7325 u99 99),(R u1 Z6 1)⟩,⟨Z777,Z5037,Z777,Z777⟩,⟨Z1749,Z5751,Z1749,Z1749⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z6688 u104 104),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩⟩,⟨⟨Z267,Z4251,(R (R Z7559 u104 104) u116 116),Z267⟩,⟨(R u84 Z1004 84),(R (R Z5342 u26 26) u42 42),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5980,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6816 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R Z461 u26 26),Z4527,(R Z7755 u28 28),(R Z461 u26 26)⟩,⟨(R u71 Z1175 71),(R (R Z5429 u60 60) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,Z6224,Z2164,Z2164⟩,⟨Z3322,(R Z6925 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z591,(R Z4800 u91 91),Z591,Z591⟩,⟨Z1487,(R Z5568 u117 117),Z1487,Z1487⟩,⟨(R u126 Z2382 126),(R u58 Z6457 58),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3531,Z7096,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R Z7370 u99 99),(R u65 Z31 65)⟩,⟨(R Z808 u79 79),(R (R Z5202 u26 26) u50 50),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1787 u43 43),(R Z5821 u60 60),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),Z6728,(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4307 u26 26) u60 60),(R Z7628 u116 116),(R Z296 u69 69)⟩,⟨Z1047,(R Z5362 u26 26),Z1047,Z1047⟩,⟨Z1957,(R u58 Z6037 58),Z1957,Z1957⟩,⟨(R u121 Z3055 121),(R Z6844 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z484,(R Z4587 u42 42),(R Z7779 u99 99),Z484⟩,⟨Z1217,(R (R (R Z5467 u42 42) u50 50) u91 91),Z1217,Z1217⟩,⟨(R u107 Z2225 107),Z6280,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3378,Z6973,Z3378,Z3378⟩⟩,⟨⟨Z625,Z4848,Z625,Z625⟩,⟨Z1578,Z5597,Z1578,Z1578⟩,⟨(R u107 Z2432 107),Z6524,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3610,(R Z7164 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R (R Z7448 u28 28) u104 104),(R u65 Z64 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5256 u60 60),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1830,(R (R Z5855 u50 50) u60 60),Z1830,Z1830⟩,⟨Z2842,Z6753,Z2842,Z2842⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4406 u117 117),(R Z7679 u104 104),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1103,(R Z5394 u26 26),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z6096 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3198 126),(R Z6865 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z546,(R Z4675 u50 50),(R (R Z7801 u99 99) u116 116),Z546⟩,⟨(R u121 Z1280 121),(R (R Z5505 u91 91) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2275 107),Z6328,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3428,(R (R Z7017 u99 99) u104 104),Z3428,Z3428⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4903 u60 60),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5644,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6580,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3651,Z7229,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,(R Z4063 u91 91),(R Z7471 u99 99),Z141⟩,⟨Z910,Z5311,Z910,Z910⟩,⟨Z1871,(R u58 Z5898 58),Z1871,Z1871⟩,⟨Z2876,Z6773,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z366 71),Z4466,(R (R Z7734 u28 28) u99 99),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R (R Z5412 u26 26) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R Z6152 u104 104),Z2048,Z2048⟩,⟨(R u126 Z3291 126),(R Z6891 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z575,(R Z4741 u42 42),(R (R Z7832 u99 99) u116 116),Z575⟩,⟨(R u84 Z1434 84),(R Z5530 u60 60),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z6400,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3471,(R Z7058 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z707 7),Z4978,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5701,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6644 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3741,(R Z7274 u99 99),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,Z7334,(R u1 Z14 1)⟩,⟨Z795,(R Z5047 u117 117),Z795,Z795⟩,⟨Z1753,(R (R Z5768 u42 42) u50 50),Z1753,Z1753⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R u58 Z6709 58) u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨Z271,(R Z4267 u26 26),(R Z7588 u28 28),Z271⟩,⟨(R u84 Z1013 84),(R Z5347 u26 26),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨(R u121 Z2956 121),(R Z6822 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z469,Z4543,(R (R Z7762 u28 28) u104 104),Z469⟩,⟨Z1196,(R Z5435 u91 91),Z1196,Z1196⟩,⟨Z2175,Z6240,Z2175,Z2175⟩,⟨Z3328,Z6931,Z3328,Z3328⟩⟩,⟨⟨Z596,Z4813,Z596,Z596⟩,⟨(R Z1497 u94 94),(R Z5576 u50 50),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2390 126),Z6472,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3546,(R Z7121 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3882,(R Z7382 u99 99),Z35⟩,⟨(R u1 Z817 1),(R Z5214 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,Z5829,Z1818,Z1818⟩,⟨(R u126 Z2813 126),Z6733,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4322 u91 91),(R Z7643 u28 28),(R u7 Z303 7)⟩,⟨Z1060,(R (R Z5369 u26 26) u117 117),Z1060,Z1060⟩,⟨(R Z1971 u104 104),Z6048,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3107,(R Z6849 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z488,Z4631,Z7783,Z488⟩,⟨Z1222,(R Z5483 u91 91),Z1222,Z1222⟩,⟨(R u107 Z2238 107),Z6292,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3385,Z6986,Z3385,Z3385⟩⟩,⟨⟨Z644,(R (R Z4862 u42 42) u50 50),Z644,Z644⟩,⟨Z1594,(R (R Z5615 u42 42) u60 60),Z1594,Z1594⟩,⟨(R u107 Z2439 107),(R (R Z6544 u28 28) u99 99),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3615,(R Z7192 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4010 u42 42),(R Z7452 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),(R (R Z5275 u42 42) u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1834,(R Z5863 u117 117),Z1834,Z1834⟩,⟨Z2850,Z6758,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z337 7),Z4419,(R Z7698 u99 99),(R u7 Z337 7)⟩,⟨Z1114,(R Z5398 u26 26),Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6108,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6869 u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z551,(R Z4691 u50 50),(R Z7813 u116 116),Z551⟩,⟨Z1328,Z5509,Z1328,Z1328⟩,⟨Z2279,(R (R u58 Z6341 58) u116 116),Z2279,Z2279⟩,⟨Z3441,Z7024,Z3441,Z3441⟩⟩,⟨⟨Z682,(R (R Z4942 u26 26) u42 42),Z682,Z682⟩,⟨Z1640,(R Z5649 u117 117),Z1640,Z1640⟩,⟨Z2487,Z6592,Z2487,Z2487⟩,⟨Z3675,Z7247,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4075,(R Z7484 u116 116),(R Z166 u20 20)⟩,⟨(R Z940 u20 20),(R (R Z5315 u26 26) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R u58 (R Z5914 u28 28) 58),Z1885,Z1885⟩,⟨Z2885,(R Z6783 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z392 1),Z4486,(R Z7738 u28 28),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),(R Z5416 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,Z6180,Z2054,Z2054⟩,⟨(R u126 Z3301 126),Z6900,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z579,(R Z4768 u26 26),(R (R Z7846 u104 104) u116 116),Z579⟩,⟨(R u84 Z1438 84),(R Z5538 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2323,(R Z6412 u28 28),Z2323,Z2323⟩,⟨Z3498,(R Z7063 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),(R Z4989 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5705 u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2596,(R Z6656 u104 104),Z2596,Z2596⟩,⟨Z3757,(R Z7284 u104 104),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7348 u104 104),(R u1 Z18 1)⟩,⟨Z799,(R (R Z5052 u60 60) u117 117),Z799,Z799⟩,⟨Z1757,(R (R (R Z5777 u42 42) u50 50) u60 60),Z1757,Z1757⟩,⟨(R (R Z2664 u99 99) u116 116),Z6715,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨Z288,(R Z4283 u26 26),(R Z7605 u99 99),Z288⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5351 u26 26),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1937,Z6016,Z1937,Z1937⟩,⟨(R u121 Z2960 121),(R Z6832 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z476,(R Z4562 u42 42),(R (R Z7768 u28 28) u116 116),Z476⟩,⟨(R Z1205 u20 20),(R (R Z5441 u60 60) u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2185 u122 122),Z6252,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3351,(R Z6939 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z606,Z4825,Z606,Z606⟩,⟨Z1554,Z5580,Z1554,Z1554⟩,⟨Z2396,(R Z6488 u116 116),Z2396,Z2396⟩,⟨Z3575,(R (R Z7132 u28 28) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3895,(R (R Z7390 u104 104) u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R Z5221 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5834 u117 117),Z1822,Z1822⟩,⟨(R Z2821 u117 117),(R Z6741 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4359 u91 91),Z7657,(R u7 Z315 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5375 u26 26) u42 42),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1975,(R Z6064 u28 28),Z1975,Z1975⟩,⟨(R Z3120 u122 122),(R Z6854 u116 116),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z493,Z4647,(R (R Z7789 u104 104) u116 116),Z493⟩,⟨(R u84 Z1226 84),(R (R (R Z5497 u50 50) u60 60) u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2242,Z6308,Z2242,Z2242⟩,⟨Z3412,(R (R Z6996 u28 28) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R Z650 u69 69),Z4886,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5630 u60 60),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨Z2454,(R Z6556 u28 28),Z2454,Z2454⟩,⟨Z3619,Z7199,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,Z4023,Z7457,Z88⟩,⟨(R u84 Z902 84),(R Z5303 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1838,(R Z5868 u60 60),Z1838,Z1838⟩,⟨Z2859,(R Z6762 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z341 7),(R Z4431 u42 42),(R Z7723 u104 104),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),(R Z5402 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6124,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z6876 u104 104) u116 116),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z559,(R Z4703 u60 60),(R Z7822 u99 99),Z559⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5515 u50 50),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2283,Z6360,Z2283,Z2283⟩,⟨Z3447,(R Z7032 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z689,(R Z4953 u91 91),Z689,Z689⟩,⟨Z1651,(R Z5661 u60 60),Z1651,Z1651⟩,⟨(R Z2501 u104 104),(R Z6604 u99 99),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3690,(R (R Z7255 u28 28) u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4099 u50 50),(R Z7502 u28 28),(R u84 Z186 84)⟩,⟨(R u84 Z947 84),(R (R (R Z5323 u26 26) u91 91) u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1895,(R (R u58 Z5934 58) u104 104),Z1895,Z1895⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6788 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4495,(R Z7742 u28 28),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),(R Z5420 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),(R Z6196 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3305 126),Z6906,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z583,(R (R Z4789 u26 26) u42 42),Z583,Z583⟩,⟨Z1447,(R (R Z5545 u42 42) u50 50),Z1447,Z1447⟩,⟨Z2339,Z6428,Z2339,Z2339⟩,⟨Z3505,Z7074,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),(R Z5000 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5715 u42 42) u60 60),Z1712,Z1712⟩,⟨(R (R Z2610 u116 116) u122 122),(R u58 Z6669 58),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3762,(R Z7290 u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R (R Z7357 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z804,(R Z5056 u60 60),Z804,Z804⟩,⟨Z1761,(R (R Z5785 u42 42) u117 117),Z1761,Z1761⟩,⟨Z2735,Z6720,Z2735,Z2735⟩⟩,⟨⟨Z292,(R Z4295 u26 26),(R (R Z7616 u99 99) u116 116),Z292⟩,⟨Z1032,(R (R Z5357 u26 26) u50 50),Z1032,Z1032⟩,⟨(R (R Z1949 u46 46) u54 54),Z6028,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6839 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z480,(R (R Z4575 u42 42) u117 117),(R Z7774 u116 116),Z480⟩,⟨Z1210,(R Z5459 u91 91),Z1210,Z1210⟩,⟨(R u107 Z2216 107),(R Z6268 u99 99),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3372,Z6959,Z3372,Z3372⟩⟩,⟨⟨Z620,Z4838,Z620,Z620⟩,⟨Z1568,(R Z5584 u60 60),Z1568,Z1568⟩,⟨Z2425,(R Z6508 u99 99),Z2425,Z2425⟩,⟨Z3594,Z7142,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3963,Z7435,(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R Z5231 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5850 u60 60),Z1826,Z1826⟩,⟨Z2830,Z6749,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z322 71),Z4379,(R (R Z7668 u99 99) u104 104),(R u71 Z322 71)⟩,⟨Z1079,(R (R Z5379 u26 26) u42 42),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6080,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6859,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z517 u43 43),Z4662,(R Z7796 u116 116),(R Z517 u43 43)⟩,⟨(R u121 Z1268 121),(R (R Z5501 u60 60) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2271 107),Z6316,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3422,Z7003,Z3422,Z3422⟩⟩,⟨⟨Z654,Z4895,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5637,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2472,Z6572,Z2472,Z2472⟩,⟨Z3644,Z7216,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4042 u60 60),(R Z7463 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z906 84),(R Z5307 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R u58 Z5874 58),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R Z2872 u117 117),Z6767,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4451,(R Z7728 u116 116),(R u71 Z361 71)⟩,⟨Z1129,(R (R (R Z5406 u26 26) u50 50) u60 60),Z1129,Z1129⟩,⟨Z2041,Z6136,Z2041,Z2041⟩,⟨Z3257,(R Z6881 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z570 u28 28),(R Z4722 u60 60),(R (R Z7826 u99 99) u104 104),(R Z570 u28 28)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5520,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2287,Z6380,Z2287,Z2287⟩,⟨Z3456,(R Z7043 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R Z701 u94 94),Z4966,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5691 u60 60),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2505 u104 104),Z6628,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3733,(R Z7265 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4191 u26 26),(R Z7541 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z998 84),(R (R Z5330 u26 26) u42 42),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z5964,Z1902,Z1902⟩,⟨(R (R Z2925 u104 104) u116 116),Z6795,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4506 u60 60),(R (R Z7750 u28 28) u99 99),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),(R (R Z5425 u50 50) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R u58 Z6209 58),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3318,Z6920,Z3318,Z3318⟩⟩,⟨⟨Z587,(R (R Z4795 u26 26) u117 117),Z587,Z587⟩,⟨(R (R Z1471 u30 30) u61 61),Z5561,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2346,(R Z6444 u116 116),Z2346,Z2346⟩,⟨Z3522,Z7079,Z3522,Z3522⟩⟩,⟨⟨Z771,(R Z5010 u60 60),Z771,Z771⟩,⟨Z1741,(R (R Z5741 u50 50) u60 60),Z1741,Z1741⟩,⟨Z2619,(R Z6680 u104 104),Z2619,Z2619⟩,⟨Z3799,Z7299,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R Z7327 u104 104),(R u1 Z7 1)⟩,⟨Z779,(R Z5040 u60 60),Z779,Z779⟩,⟨Z1750,(R Z5752 u60 60),Z1750,Z1750⟩,⟨(R (R Z2635 u49 49) u59 59),(R u58 Z6697 58),(R (R Z2635 u49 49) u59 59),(R (R Z2635 u49 49) u59 59)⟩⟩,⟨⟨Z268,(R Z4259 u26 26),(R Z7562 u116 116),Z268⟩,⟨(R u84 Z1007 84),(R Z5344 u26 26),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5984,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6818,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R Z462 u42 42),Z4535,(R (R Z7759 u28 28) u104 104),(R Z462 u42 42)⟩,⟨Z1177,(R Z5431 u91 91),Z1177,Z1177⟩,⟨Z2166,(R Z6228 u116 116),Z2166,Z2166⟩,⟨Z3324,Z6926,Z3324,Z3324⟩⟩,⟨⟨Z593,(R Z4801 u91 91),Z593,Z593⟩,⟨Z1490,Z5571,Z1490,Z1490⟩,⟨(R u126 Z2384 126),Z6460,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3533,Z7107,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R (R Z7378 u99 99) u104 104),(R u65 Z32 65)⟩,⟨(R Z809 u79 79),(R (R Z5206 u26 26) u60 60),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1788,Z5822,Z1788,Z1788⟩,⟨(R (R Z2745 u49 49) u61 61),Z6730,(R (R Z2745 u49 49) u61 61),(R (R Z2745 u49 49) u61 61)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4311 u26 26),(R Z7633 u28 28),(R Z297 u69 69)⟩,⟨Z1049,(R (R Z5363 u26 26) u42 42),Z1049,Z1049⟩,⟨Z1960,Z6040,Z1960,Z1960⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z6846 u28 28) u116 116),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z485,Z4623,(R (R Z7780 u99 99) u116 116),Z485⟩,⟨(R u84 Z1219 84),(R (R (R Z5471 u42 42) u60 60) u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2234 107),Z6284,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3380,Z6976,Z3380,Z3380⟩⟩,⟨⟨Z631,Z4852,Z631,Z631⟩,⟨Z1581,Z5601,Z1581,Z1581⟩,⟨(R u107 Z2433 107),(R Z6528 u116 116),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3611,(R (R Z7165 u104 104) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R Z7449 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5258 u42 42),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1831,(R (R (R Z5858 u50 50) u60 60) u117 117),Z1831,Z1831⟩,⟨Z2843,(R Z6754 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z334,(R Z4407 u117 117),(R Z7688 u28 28),Z334⟩,⟨Z1105,(R (R Z5395 u26 26) u60 60),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R u58 Z6097 58),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3201 126),(R Z6866 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z547,(R (R Z4679 u50 50) u117 117),(R Z7808 u104 104),Z547⟩,⟨(R Z1282 u91 91),(R (R Z5506 u60 60) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u107 Z2276 107),(R Z6332 u104 104),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3430,(R (R Z7020 u99 99) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4935 u60 60),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1637,(R Z5645 u60 60),Z1637,Z1637⟩,⟨Z2481,(R (R u58 Z6581 58) u104 104),Z2481,Z2481⟩,⟨Z3663,(R Z7233 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4067,(R (R Z7472 u99 99) u116 116),(R Z162 u20 20)⟩,⟨Z915,(R Z5312 u60 60),Z915,Z915⟩,⟨Z1876,(R u58 Z5902 58),Z1876,Z1876⟩,⟨(R Z2877 u117 117),(R Z6774 u104 104),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z368 71),Z4467,(R Z7735 u28 28),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2051,Z6160,Z2051,Z2051⟩,⟨(R u126 Z3292 126),Z6892,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z576,(R Z4745 u50 50),(R (R Z7835 u104 104) u116 116),Z576⟩,⟨(R u84 Z1435 84),Z5531,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z6404,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3472,Z7059,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z710 7),Z4983,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5702 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R (R Z6648 u99 99) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3752,(R Z7275 u99 99),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3824,Z7337,(R u1 Z15 1)⟩,⟨Z796,Z5048,Z796,Z796⟩,⟨Z1754,(R (R Z5772 u42 42) u60 60),Z1754,Z1754⟩,⟨(R Z2661 u116 116),(R Z6712 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z272,(R Z4271 u26 26),(R Z7593 u28 28),Z272⟩,⟨(R u84 Z1017 84),(R (R Z5348 u26 26) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1925,(R Z6004 u99 99),Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6823,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z470,(R Z4546 u60 60),(R Z7763 u28 28),Z470⟩,⟨Z1197,(R Z5436 u91 91),Z1197,Z1197⟩,⟨Z2177,Z6244,Z2177,Z2177⟩,⟨Z3335,(R Z6936 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z597,Z4814,Z597,Z597⟩,⟨(R Z1498 u94 94),(R Z5577 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6476 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,(R Z7123 u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,(R Z7383 u104 104),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R (R Z5216 u50 50) u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1819,Z5831,Z1819,Z1819⟩,⟨(R u126 Z2815 126),Z6736,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4327 u91 91),(R Z7648 u28 28),(R u7 Z304 7)⟩,⟨(R Z1070 u69 69),(R Z5370 u26 26),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1972 u104 104),Z6052,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3116,(R Z6851 u104 104),Z3116,Z3116⟩⟩,⟨⟨Z489,(R Z4635 u117 117),(R Z7785 u116 116),Z489⟩,⟨Z1223,(R Z5487 u91 91),Z1223,Z1223⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6296,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3386,(R Z6992 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4866 u42 42) u60 60),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5616 u42 42),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2441,(R Z6548 u28 28),Z2441,Z2441⟩,⟨Z3616,Z7193,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4011 u42 42),(R Z7454 u99 99),(R u65 Z69 65)⟩,⟨Z897,Z5287,Z897,Z897⟩,⟨Z1835,(R (R Z5864 u60 60) u117 117),Z1835,Z1835⟩,⟨Z2856,(R Z6759 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z338 7),Z4422,(R (R Z7713 u99 99) u104 104),(R u7 Z338 7)⟩,⟨Z1118,(R (R Z5399 u26 26) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2018 71),Z6112,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,(R Z6872 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z553,(R Z4695 u117 117),(R Z7817 u116 116),Z553⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5511 u42 42),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2280,(R Z6344 u116 116),Z2280,Z2280⟩,⟨Z3443,(R Z7025 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4945 u26 26),Z683,Z683⟩,⟨Z1641,(R Z5650 u60 60),Z1641,Z1641⟩,⟨Z2490,(R Z6596 u116 116),Z2490,Z2490⟩,⟨Z3677,(R Z7248 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4079,Z7485,(R u84 Z179 84)⟩,⟨(R Z942 u20 20),(R (R (R Z5317 u26 26) u42 42) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,(R u58 Z5918 58),Z1888,Z1888⟩,⟨Z2888,Z6784,Z2888,Z2888⟩⟩,⟨⟨(R u1 Z398 1),Z4487,(R (R Z7739 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),(R (R Z5417 u26 26) u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,Z6184,Z2055,Z2055⟩,⟨(R u126 Z3302 126),Z6903,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z580,(R Z4782 u60 60),(R Z7847 u104 104),Z580⟩,⟨Z1439,Z5539,Z1439,Z1439⟩,⟨Z2332,Z6416,Z2332,Z2332⟩,⟨Z3500,Z7071,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),Z4990,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),Z5706,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2605,(R u58 Z6657 58),Z2605,Z2605⟩,⟨Z3758,(R (R Z7285 u104 104) u116 116),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R Z7351 u116 116),(R u65 Z19 65)⟩,⟨Z800,(R Z5053 u117 117),Z800,Z800⟩,⟨Z1758,(R (R Z5778 u42 42) u50 50),Z1758,Z1758⟩,⟨(R Z2665 u99 99),Z6716,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z289,(R Z4287 u26 26),(R Z7612 u99 99),Z289⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5352 u26 26),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6020,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6833,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z477,(R (R Z4567 u42 42) u50 50),(R Z7769 u99 99),Z477⟩,⟨Z1206,(R (R Z5452 u60 60) u91 91),Z1206,Z1206⟩,⟨(R Z2186 u122 122),(R Z6256 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩,⟨⟨Z609,(R Z4832 u50 50),Z609,Z609⟩,⟨Z1557,(R Z5581 u117 117),Z1557,Z1557⟩,⟨Z2401,Z6492,Z2401,Z2401⟩,⟨Z3589,(R Z7133 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3915 u91 91),(R Z7391 u104 104),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z5222,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z5836,Z1823,Z1823⟩,⟨Z2825,(R Z6743 u104 104),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),(R Z4367 u91 91),(R Z7658 u116 116),(R u7 Z317 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5376 u26 26) u42 42) u50 50),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R Z1976 u104 104),Z6068,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6855,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z496,(R Z4651 u50 50),(R Z7790 u104 104),Z496⟩,⟨(R u84 Z1227 84),(R (R Z5498 u50 50) u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2260,(R u58 (R Z6309 u28 28) 58),Z2260,Z2260⟩,⟨Z3413,(R Z6997 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4887 u60 60),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R Z1605 u79 79) u91 91),Z5631,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2459,(R Z6560 u28 28),Z2459,Z2459⟩,⟨Z3620,(R Z7200 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4031,Z7458,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),Z5304,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1859,(R (R Z5869 u60 60) u117 117),Z1859,Z1859⟩,⟨Z2860,Z6764,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z342 7),Z4439,(R Z7724 u104 104),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R (R Z5403 u26 26) u50 50),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2031,Z6128,Z2031,Z2031⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6877 u104 104),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨Z561,Z4707,(R (R Z7823 u99 99) u104 104),Z561⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5517 u117 117),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2284,(R Z6364 u28 28),Z2284,Z2284⟩,⟨Z3449,(R Z7036 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z691,(R Z4955 u91 91),Z691,Z691⟩,⟨Z1652,(R (R Z5666 u42 42) u50 50),Z1652,Z1652⟩,⟨(R Z2502 u104 104),(R Z6612 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3691,(R Z7256 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4103,(R Z7507 u104 104),(R u84 Z187 84)⟩,⟨(R u84 Z950 84),(R (R (R Z5325 u26 26) u60 60) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1897,(R u58 Z5942 58),Z1897,Z1897⟩,⟨(R (R Z2902 u54 54) u64 64),Z6789,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4498 u117 117),(R (R Z7743 u28 28) u104 104),(R u65 Z422 65)⟩,⟨(R u71 Z1163 71),(R (R Z5421 u42 42) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z6200,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3306 126),Z6911,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z584,(R Z4792 u26 26),Z584,Z584⟩,⟨Z1461,(R (R Z5549 u42 42) u60 60),Z1461,Z1461⟩,⟨Z2342,(R Z6432 u104 104),Z2342,Z2342⟩,⟨Z3517,(R Z7075 u99 99),Z3517,Z3517⟩⟩,⟨⟨Z758,Z5001,Z758,Z758⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z5730 u60 60),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2611 u122 122),Z6672,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3763,(R Z7292 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R Z7363 u99 99),(R u65 Z25 65)⟩,⟨(R Z805 u79 79),(R Z5196 u26 26),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1762,(R (R Z5786 u42 42) u60 60),Z1762,Z1762⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z6724 u99 99),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨Z293,(R (R Z4299 u26 26) u117 117),Z7622,Z293⟩,⟨Z1038,(R Z5358 u26 26),Z1038,Z1038⟩,⟨(R (R Z1950 u46 46) u54 54),(R u58 Z6029 58),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z3045 121),(R Z6840 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z481,(R Z4578 u42 42),(R Z7776 u99 99),Z481⟩,⟨Z1212,(R (R Z5460 u91 91) u117 117),Z1212,Z1212⟩,⟨(R u107 Z2219 107),(R u58 Z6269 58),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3373,Z6965,Z3373,Z3373⟩⟩,⟨⟨Z621,Z4842,Z621,Z621⟩,⟨Z1569,Z5585,Z1569,Z1569⟩,⟨(R Z2427 u43 43),Z6512,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3595,(R (R Z7153 u99 99) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R Z7444 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),Z5234,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5852 u60 60),Z1827,Z1827⟩,⟨Z2836,Z6750,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z328 71),Z4391,(R (R Z7671 u99 99) u116 116),(R u71 Z328 71)⟩,⟨Z1082,(R (R (R Z5380 u26 26) u42 42) u60 60),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R (R u58 Z6081 58) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6861 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4663,(R (R Z7798 u99 99) u104 104),(R Z519 u43 43)⟩,⟨(R u121 Z1270 121),(R Z5502 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2272 107),(R (R u58 Z6321 58) u99 99),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3424,(R Z7004 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z4896 u60 60),Z657,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5641 u50 50) u60 60),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R u58 Z6573 58) u99 99),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3645,(R Z7222 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R Z7466 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R (R Z5308 u60 60) u117 117),Z907,Z907⟩,⟨(R (R Z1868 u99 99) u116 116),(R u58 Z5878 58),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R Z2873 u117 117),Z6768,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4455 u117 117),Z7729,(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R (R Z5407 u26 26) u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R Z6144 u99 99),Z2042,Z2042⟩,⟨Z3258,(R Z6883 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R Z572 u28 28),Z4725,(R Z7827 u99 99),(R Z572 u28 28)⟩,⟨(R u84 Z1431 84),Z5524,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2294,(R Z6384 u104 104),Z2294,Z2294⟩,⟨Z3458,(R Z7048 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R Z702 u94 94),Z4968,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1656 u94 94),(R (R Z5696 u50 50) u60 60),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2506 u104 104),(R Z6632 u99 99),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3735,(R Z7267 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4214 u42 42),(R (R Z7547 u99 99) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),(R Z5333 u26 26),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1908,Z5968,Z1908,Z1908⟩,⟨(R Z2926 u116 116),(R Z6799 u99 99),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4510,(R (R Z7751 u28 28) u99 99),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),(R Z5426 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6212,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,(R Z6922 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z588,(R Z4796 u26 26),Z588,Z588⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z5562 u117 117),(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2347,Z6448,Z2347,Z2347⟩,⟨Z3524,(R Z7080 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z773,(R (R Z5019 u42 42) u60 60),Z773,Z773⟩,⟨Z1743,Z5746,Z1743,Z1743⟩,⟨Z2620,(R (R (R u58 Z6681 58) u104 104) u116 116),Z2620,Z2620⟩,⟨Z3801,(R Z7300 u99 99),Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39714 ok39714)
