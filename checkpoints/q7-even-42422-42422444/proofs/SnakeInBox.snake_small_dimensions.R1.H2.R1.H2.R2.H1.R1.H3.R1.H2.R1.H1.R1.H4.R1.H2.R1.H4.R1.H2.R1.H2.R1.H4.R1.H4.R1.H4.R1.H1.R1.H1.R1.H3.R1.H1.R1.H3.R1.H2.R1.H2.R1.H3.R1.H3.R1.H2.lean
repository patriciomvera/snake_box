import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s33244 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026906483658555403) (lf 90117) (lf 90117)) (node (lf 3422871587) (lf 9150620974244193681436) (lf 3422871587) (lf 3422871587)) (node (lf 125907840344261) (lf 6493992579054663139336) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 7453340380972290916390) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13490069641) (lf 1117002667811340360) (lf 13490069641) (lf 13490069641)) (node (lf 2885984269) (lf 7527172404258653405242) (lf 2885984269) (lf 2885984269)) (node (lf 8634058123378647646346) (lf 6272640659568023879692) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9372022478413690945710)) (node (node (lf 1450129) (lf 136351656640566) (lf 1450129) (lf 1450129)) (node (lf 34638307581975) (lf 8855392028460266979400) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569875) (lf 8781559987581718446100) (lf 14698569875) (lf 14698569875)) (lf 3227907)) (node (node (lf 18143888236557) (lf 139653412798566) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372719) (lf 9150639019429028773972) (lf 106115691372719) (lf 106115691372719)) (node (lf 17114587355) (lf 101165405372442) (lf 17114587355) (lf 17114587355)) (lf 3227973))) (node (node (node (lf 1204359) (lf 981884780365135883) (lf 1204359) (lf 1204359)) (node (lf 827429) (lf 8265006136212335362102) (lf 827429) (lf 827429)) (node (lf 12027628456416746422278) (lf 7453277314084833198088) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 60480320782378) (lf 8781505956480817807402) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 112710479126669) (lf 1117009265149542484) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 8486529196882861523002) (lf 7449600047) (lf 7449600047)) (node (lf 7449731147) (lf 7305766414088694906892) (lf 7449731147) (lf 7449731147)) (lf 2023635)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8855464086054305038408) (lf 135802505322647) (lf 135802505322647)) (node (lf 16577716375) (lf 828753600967917590) (lf 16577716375) (lf 16577716375)) (lf 3211535)) (node (node (lf 10537312397) (lf 8855256896282189807644) (lf 10537312397) (lf 10537312397)) (node (lf 9371810785588483047582) (lf 8855473106447699329120) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7181459523) (lf 7305676353091263610912) (lf 7181459523) (lf 7181459523)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 900822189384204346) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8486421108292781178934) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1071931485487693832) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856897103) (lf 891809490222497840) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81605370723245044590002182) (lf 1117018061242564708) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 8043735284817523802176) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174932173) (lf 7453178241490100633620) (lf 16174932173) (lf 16174932173)) (lf 16712130743)) (node (node (lf 116558702747780) (lf 123158993305676) (lf 116558702747780) (lf 116558702747780)) (node (lf 34088820293658) (lf 8855392030659290234956) (lf 34088820293658) (lf 34088820293658)) (node (lf 52232909840411) (lf 7453340372176197894166) (lf 52232909840411) (lf 52232909840411)) (lf 3195163)) (node (node (lf 14966595743) (lf 8412616103305648078876) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 9150666050922397696102) (lf 106115288670369) (lf 106115288670369)) (node (lf 57181383442468) (lf 8191264183819008819232) (lf 57181383442468) (lf 57181383442468)) (lf 10470121500))) (node (node (node (lf 73735) (lf 1035933476740448320) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 9150593966940080570422) (lf 1400875) (lf 1400875)) (node (lf 58829040083011) (lf 5682272791614206427148) (lf 58829040083011) (lf 58829040083011)) (node (lf 132507192058063) (lf 891817186803892286) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 119857237147676) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 9371972915721065496640) (lf 3959840803) (lf 3959840803)) (node (lf 1080977173958426768) (lf 6494019607249497178132) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 69826438225983)) (node (node (lf 85231410240267290920763402) (lf 131956025983066) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12886425756) (lf 9371927890719907987540) (lf 12886425756) (lf 12886425756)) (node (lf 53332690034767) (lf 6125057707475405668378) (lf 53332690034767) (lf 53332690034767)) (lf 3244331)) (node (node (lf 10625756967207516209168) (lf 8412697168098940895260) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 42336097181763) (lf 7453151213295266594824) (lf 42336097181763) (lf 42336097181763)) (node (lf 4353927054535982596166) (lf 7453367401470543560740) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 15435874315)))) (node (node (node (node (lf 155659) (lf 1116978478823964700) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 9371999917527620468764) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 828753600028393480) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642341) (lf 8191264187117543702566) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 221195) (lf 954875280517398604) (lf 221195) (lf 221195)) (node (lf 2818867212) (lf 8412616119798322495546) (lf 2818867212) (lf 2818867212)) (node (lf 5167988804) (lf 747674510937079820) (lf 5167988804) (lf 5167988804)) (lf 62129789796400)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (node (lf 531458844581576726) (lf 8412697192288196706376) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 46734747664404) (lf 7305604289999667413014) (lf 46734747664404) (lf 46734747664404)) (lf 3326211)) (node (node (lf 17594132414476) (lf 136355548954736) (lf 17594132414476) (lf 17594132414476)) (node (lf 140200686117023) (lf 9372062998708729348180) (lf 140200686117023) (lf 140200686117023)) (node (lf 17114587295) (lf 7453376403172240179226) (lf 17114587295) (lf 17114587295)) (lf 3227975))) (node (node (node (lf 1335435) (lf 1008906381418037302) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 7527172402059630149686) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 101164197412872) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411765419) (lf 891806191687614506) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 918820095555379338) (lf 1026940568519524363) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16040468655) (lf 9371981919621785370682) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 891789699013197836) (lf 1695947) (lf 1695947)) (lf 1728691)) (node (node (lf 1946329093) (lf 139650862661696) (lf 1946329093) (lf 1946329093)) (node (lf 9076626847213796245654) (lf 8855473093253559795784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135254830104726) (lf 828755799991205910) (lf 135254830104726) (lf 135254830104726)) (lf 3326223)) (node (node (lf 2214846487) (lf 8264979100320919928860) (lf 2214846487) (lf 2214846487)) (node (lf 4362584112) (lf 9372063005305799114848) (lf 4362584112) (lf 4362584112)) (node (lf 15369789635) (lf 7305703374689027883040) (lf 15369789635) (lf 15369789635)) (lf 3342697))) (node (node (node (lf 9463472261) (lf 1035930178205564986) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 8412670160794827784246) (lf 12416589991) (lf 12416589991)) (node (lf 7047028805) (lf 6051198665889813790732) (lf 7047028805) (lf 7047028805)) (node (lf 69826438324271) (lf 909831590682116158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433745) (lf 1080990363735162982) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 8634031095177303195712) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101173961) (lf 7305631310497920057364) (lf 15101173961) (lf 15101173961)) (lf 2023655)) (node (node (lf 1252030384766599174) (lf 136353133035596) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12819325099) (lf 8486529206778466173004) (lf 12819325099) (lf 12819325099)) (node (lf 51683154018330) (lf 8191246163922941165590) (lf 51683154018330) (lf 51683154018330)) (lf 3178785)) (node (node (lf 12819095703) (lf 9150485866255372320796) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 9372063010803357253738) (lf 5033730115) (lf 5033730115)) (node (lf 15369781444) (lf 7453232293481722200100) (lf 15369781444) (lf 15369781444)) (lf 13422878792))) (node (node (node (lf 1122439) (lf 918844280247222279) (lf 1122439) (lf 1122439)) (node (lf 7181131819) (lf 8855464076158700388406) (lf 7181131819) (lf 7181131819)) (node (lf 99740291179273090748661770) (lf 6125012663782550487052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485287) (lf 891820485338775620) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214731785) (lf 131951865233436) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 8043699260418551283784) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 7453277320681902964756) (lf 1728595) (lf 1728595)) (lf 140204310388959)) (node (node (lf 120407194837147) (lf 128657893703776) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 8855446078252865290324) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913153249393756454942) (lf 7010501423015074758682) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211569)) (node (node (lf 123708011454621) (lf 8486511165991677591580) (lf 123708011454621) (lf 123708011454621)) (node (lf 55531042054213) (lf 675614717875765256) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941383) (lf 8781559996377811468324) (lf 135805726941383) (lf 135805726941383)) (lf 16107233392)))) (node (node (node (node (lf 548883) (lf 864791188308672523) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 8264979114614571089974) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 6494019600652427411464) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196226605860044900) (lf 7231916403891613597738) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1269899) (lf 1080976068271767559) (lf 1269899) (lf 1269899)) (node (lf 3288719399) (lf 9150485882748046737466) (lf 3288719399) (lf 3288719399)) (node (lf 13758980293) (lf 7453250294686092181516) (lf 13758980293) (lf 13758980293)) (lf 16175186096)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957911) (lf 9150566955237920948296) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112082825364) (lf 7305631311597431685142) (lf 117112082825364) (lf 117112082825364)) (lf 3260681)) (node (node (lf 88521223397517) (lf 7084369465202851627036) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866543) (lf 8855473103149164445786) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510329888) (lf 6272631663363885400096) (lf 6510329888) (lf 6510329888)) (lf 3162443))) (node (node (node (lf 1597603) (lf 1053942377691824182) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8412616117599299239990) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 7453367386077380771848) (lf 127007486189767) (lf 127007486189767)) (node (lf 130857655943338) (lf 855785096081817648) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 647185) (lf 1117012563684425818) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 8412616123096857378880) (lf 12819226791) (lf 12819226791)) (node (lf 13893198023) (lf 8781559983183671934988) (lf 13893198023) (lf 13893198023)) (lf 8121147495)) (node (node (lf 10182981046450943836164) (lf 123158724870216) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 9150639012831959007304) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510256201) (lf 7453250300183650320406) (lf 6510256201) (lf 6510256201)) (lf 3326229)) (node (node (lf 4228112411) (lf 7822284264148849655836) (lf 4228112411) (lf 4228112411)) (node (lf 12953575601) (lf 9371981942711529554020) (lf 12953575601) (lf 12953575601)) (node (lf 15504007331) (lf 101165808025632) (lf 15504007331) (lf 15504007331)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 1116994971498381370) (lf 10000375941) (lf 10000375941)) (node (lf 12416491657) (lf 9150539923744552026166) (lf 12416491657) (lf 12416491657)) (node (lf 13490512069) (lf 828743704692031500) (lf 13490512069) (lf 13490512069)) (node (lf 110621361578709332567638062) (lf 108864000032838) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695883) (lf 1117021359777448042) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 9150566950839874437184) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101173905) (lf 6493992585651732906004) (lf 15101173905) (lf 15101173905)) (lf 8121147497)) (node (node (lf 12282159251) (lf 126458065109076) (lf 12282159251) (lf 12282159251)) (node (lf 12550758555) (lf 9371972922318135263308) (lf 12550758555) (lf 12550758555)) (node (lf 122610245066907) (lf 909809595080851478) (lf 122610245066907) (lf 122610245066907)) (lf 3162407)) (node (node (lf 35736342749213) (lf 8633995046589074866204) (lf 35736342749213) (lf 35736342749213)) (node (lf 13624713411) (lf 5903588682303826657288) (lf 13624713411) (lf 13624713411)) (node (lf 15369535652) (lf 7010555471708161441828) (lf 15369535652) (lf 15369535652)) (lf 14630871130))) (node (node (node (lf 1122313) (lf 954873081225707592) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 8855473083357955145782) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 7305604284502109274124) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773485231) (lf 999907975907491910) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10805715085) (lf 109963377180726) (lf 10805715085) (lf 10805715085)) (node (lf 3422855189) (lf 8633995070778330677320) (lf 3422855189) (lf 3422855189)) (node (lf 1745107) (lf 101165002719252) (lf 1745107) (lf 1745107)) (lf 140204243271902)) (node (node (lf 120409073901723) (lf 126459138850916) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 8634103163766457532500) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101321435) (lf 828753601236353050) (lf 15101321435) (lf 15101321435)) (lf 3162431)) (node (node (lf 1008911880453079196) (lf 9371954881531346681884) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115941660810297348) (lf 7453178234893030866952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 7453277330577507614758) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 16644137080)))) (node (node (node (node (lf 1138821) (lf 918834388870463542) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 9150422830154240180278) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 7453250292487068925960) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1925227) (lf 909828291207708714) (lf 1925227) (lf 1925227))) (node (node (lf 1946296333) (lf 1008922873824018516) (lf 1946296333) (lf 1946296333)) (node (lf 4228243499) (lf 8855392020763685584954) (lf 4228243499) (lf 4228243499)) (node (lf 112713499443340) (lf 855785093665898508) (lf 112713499443340) (lf 112713499443340)) (lf 811059)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8855446071655795523656) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005335) (lf 7010501420816051503126) (lf 14967005335) (lf 14967005335)) (lf 3195149)) (node (node (lf 10537361549) (lf 8264961085922410414108) (lf 10537361549) (lf 10537361549)) (node (lf 7084410014100092207262) (lf 8634103170363527299168) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 828753601639006240) (lf 6913040483) (lf 6913040483)) (lf 3277145))) (node (node (node (lf 1409359877) (lf 1144014369366392843) (lf 1409359877) (lf 1409359877)) (node (lf 15503581351) (lf 9371846809433940754486) (lf 15503581351) (lf 15503581351)) (node (lf 8486430125394151096454) (lf 8781541966586139164680) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 7231979457584931782704) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 385031) (lf 1053965467436007520) (lf 385031) (lf 385031)) (node (lf 4362477615) (lf 9371846814931498893376) (lf 4362477615) (lf 4362477615)) (node (lf 16040714439) (lf 6272586620770541846548) (lf 16040714439) (lf 16040714439)) (lf 7986798647)) (node (node (lf 954848892909928580) (lf 131954818023496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115739) (lf 9372062992111659581512) (lf 34638576115739) (lf 34638576115739)) (node (lf 189122443116616) (lf 792716004769005590) (lf 189122443116616) (lf 189122443116616)) (lf 3277079)) (node (node (lf 6375858207) (lf 8855301932278463594524) (lf 6375858207) (lf 6375858207)) (node (lf 106115691323553) (lf 9150666049822886068324) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 7453367399271520305184) (lf 1876069) (lf 1876069)) (lf 3219847))) (node (node (node (lf 13221666949) (lf 918839886428602432) (lf 13221666949) (lf 13221666949)) (node (lf 96768164659336) (lf 8412724203990356328502) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514207752328) (lf 7453151215494289850380) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203907735787) (lf 1071967774337515594) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433759) (lf 1144050654123114616) (lf 1433759) (lf 1433759)) (node (lf 483379) (lf 9150593972437638709312) (lf 483379) (lf 483379)) (node (lf 16174882961) (lf 7453223277486374420500) (lf 16174882961) (lf 16174882961)) (lf 16712122552)) (node (node (lf 32437673631771) (lf 139652204838996) (lf 32437673631771) (lf 32437673631771)) (node (lf 855786745484361882) (lf 9150666036628746534988) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122060489179290) (lf 6493974574551758274586) (lf 122060489179290) (lf 122060489179290)) (lf 3309863)) (node (node (lf 10625756950164884652048) (lf 8634031075386093895708) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235342531) (lf 7305541231908302716936) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 909828290805055524) (lf 61029942616103) (lf 61029942616103)) (lf 15301927012))) (node (node (node (lf 1188989884648439812) (lf 1035937874518523976) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1053944578863022218) (lf 7822284280641524072506) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 129207314768067) (lf 7305631306099873546252) (lf 129207314768067) (lf 129207314768067)) (lf 9372026984762366017710)) (node (node (lf 11879456905) (lf 125356540198966) (lf 11879456905) (lf 11879456905)) (node (lf 294932) (lf 8265096218100487585864) (lf 294932) (lf 294932)) (node (lf 1794259) (lf 882786897804951572) (lf 1794259) (lf 1794259)) (lf 1148553160883421374)) (node (node (lf 8043618172539944263818) (lf 139653278580836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 96114251527134608588390430) (lf 8634112170965712289876) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101321375) (lf 765696606027989018) (lf 15101321375) (lf 15101321375)) (lf 3309887)) (node (node (lf 1335331) (lf 9150611967044938924060) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 7305631303900850290696) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720617126) (lf 909828290939273254) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 918820095219302428))))) (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 9371981903129110954012) (lf 6644097059) (lf 6644097059)) (node (lf 125908377215173) (lf 7010501413119470108680) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642343) (lf 7453367402570055188518) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 1117002668079775816) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288637453) (lf 7822320309438543102010) (lf 3288637453) (lf 3288637453)) (node (lf 8634058124478159274122) (lf 828753600296828940) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974385)) (node (node (lf 1204243) (lf 139650191573046) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 9150539933640156676168) (lf 65425170161703) (lf 65425170161703)) (node (lf 1744981) (lf 6051225692985136201750) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 15944730714125) (lf 131957099724906) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 9371999948313946046548) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967070879) (lf 7453340374375221149722) (lf 14967070879) (lf 14967070879)) (lf 3342661))) (node (node (node (lf 1335431) (lf 981884783653765174) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 8412580088802280210486) (lf 15369281699) (lf 15369281699)) (node (lf 98531217785703672605851654) (lf 792708308187611144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830449360938) (lf 7453367404769078444074) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 702640716170477700) (lf 1144030862041055243) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 8855464078357723643962) (lf 11879702699) (lf 11879702699)) (node (lf 6375989319) (lf 7453340366678639755276) (lf 6375989319) (lf 6375989319)) (lf 2023603)) (node (node (lf 1946329107) (lf 128655746220096) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 9150611991234194735176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577519767) (lf 7305658333195195957270) (lf 16577519767) (lf 16577519767)) (lf 3244303)) (node (node (lf 720662262378037388) (lf 9150404801462079504412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 9371806279240076607646) (lf 9150621011627589025888) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 7181459491) (lf 7453250305681208459296) (lf 7181459491) (lf 7181459491)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 954865384912748602) (lf 2483200005) (lf 2483200005)) (node (lf 11879637157) (lf 8855355989767643299894) (lf 11879637157) (lf 11879637157)) (node (lf 7047028807) (lf 5534689831825006821388) (lf 7047028807) (lf 7047028807)) (node (lf 69826572574799) (lf 8191264192615101841456) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187979) (lf 1144039658134208523) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 8265096213702441074752) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101190345) (lf 8781343814799604269076) (lf 15101190345) (lf 15101190345)) (lf 17114783975)) (node (node (lf 1237015) (lf 125358016593996) (lf 1237015) (lf 1237015)) (node (lf 34088820228122) (lf 9371900864724097204300) (lf 34088820228122) (lf 34088820228122)) (node (lf 50033349713947) (lf 7305793441184017317910) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 10671579287) (lf 8486403079600620503068) (lf 10671579287) (lf 10671579287)) (node (lf 869299194036617376) (lf 9372026979807314968678) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 55531914428452) (lf 909815092638990368) (lf 55531914428452) (lf 55531914428452)) (lf 12214951990))) (node (node (node (lf 188423) (lf 1053947875249963072) (lf 188423) (lf 188423)) (node (lf 3154468899) (lf 9371954895824997842998) (lf 3154468899) (lf 3154468899)) (node (lf 58829979623499) (lf 7305586270103599759372) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192058031) (lf 8191264200311683235902) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 3959840787) (lf 9150639008433912496192) (lf 3959840787) (lf 3959840787)) (node (lf 1080987069697327248) (lf 828755799856988180) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 69826908110942)) (node (node (lf 85232590831888008332066826) (lf 136354072559706) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 8412724220483030745172) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 6272631660065350516762) (lf 69825498701915) (lf 69825498701915)) (lf 3260715)) (node (node (lf 123705863954589) (lf 8634058096983858167836) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734412128323) (lf 666607518621007880) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526599) (lf 7453376408669798318116) (lf 131407143526599) (lf 131407143526599)) (lf 15436177510)))) (node (node (node (node (lf 286731) (lf 1144000076588236828) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 9372026939125384740892) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 7305658325498614562824) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454227529) (lf 909818391173873702) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 352267) (lf 981896878281670732) (lf 352267) (lf 352267)) (node (lf 3221520396) (lf 8486403096093294919738) (lf 3221520396) (lf 3221520396)) (node (lf 5167988748) (lf 8781397853597086302220) (lf 5167988748) (lf 5167988748)) (lf 7584202800)) (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (node (lf 531454995955236886) (lf 8486484168583169130568) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 117112149942421) (lf 7453178242589612261398) (lf 117112149942421) (lf 117112149942421)) (lf 3178761)) (node (node (lf 15944663597068) (lf 139654083887216) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911309487) (lf 8486529214475047567450) (lf 105015911309487) (lf 105015911309487)) (node (lf 9371954918371161129118) (lf 8191264180520473935898) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260743))) (node (node (node (lf 1597579) (lf 1026920777309929479) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 7822320307239519846454) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512067) (lf 7305766411889671651336) (lf 13490512067) (lf 13490512067)) (node (lf 129207851638955) (lf 8191264189316566958122) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 139275) (lf 1026940571136852058) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 7822320312737077985344) (lf 11745452199) (lf 11745452199)) (node (lf 1695943) (lf 8781541968785162420236) (lf 1695943) (lf 1695943)) (lf 135255098540210)) (node (node (lf 46731190509573) (lf 112163608428616) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 9150620998433449492552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135254024700054) (lf 7010528442413815775254) (lf 135254024700054) (lf 135254024700054)) (lf 3178773)) (node (node (lf 4228128799) (lf 8855274910680699322396) (lf 4228128799) (lf 4228128799)) (node (lf 4362584096) (lf 8634112179761805312100) (lf 4362584096) (lf 4362584096)) (node (lf 15369789603) (lf 7453277327278972731424) (lf 15369789603) (lf 15369789603)) (lf 3162479))) (node (node (node (lf 10000343173) (lf 1053944576715079738) (lf 10000343173) (lf 10000343173)) (node (lf 12416508041) (lf 8486457137089800208438) (lf 12416508041) (lf 12416508041)) (node (lf 4899512329) (lf 6124985642184786214924) (lf 4899512329) (lf 4899512329)) (node (lf 69826438291535) (lf 104465953521726) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 1117019160754192486) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 8855392024062220468288) (lf 12953460881) (lf 12953460881)) (node (lf 16174915785) (lf 7453205263087864905748) (lf 16174915785) (lf 16174915785)) (lf 16577781943)) (node (node (lf 1252030385236402182) (lf 119860995244116) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 12819325083) (lf 8634103159368411021388) (lf 12819325083) (lf 12819325083)) (node (lf 50033282596890) (lf 891795196571336726) (lf 50033282596890) (lf 50033282596890)) (lf 3211553)) (node (node (lf 14966579351) (lf 9371846795140289593372) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 9372063014101892137072) (lf 5033746499) (lf 5033746499)) (node (lf 15369781412) (lf 6494019616045590200356) (lf 15369781412) (lf 15369781412)) (lf 13422911560))) (node (node (node (lf 1237127) (lf 918844280247222283) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 9150611981338590085174) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 6272586616372495335436) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407411994831) (lf 909834883848290372) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473609) (lf 136349911810076) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 8265060189303468556360) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 855785094202769428) (lf 6107603027) (lf 6107603027)) (lf 140204310388927)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956079) (lf 9150593983432754987092) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913288357932669026334) (lf 7231862351899992031258) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3244337)) (node (node (lf 123708011454609) (lf 8634085118581622439964) (lf 123708011454609) (lf 123708011454609)) (node (lf 55531042086981) (lf 5903651732698609958920) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941351) (lf 828755801064947750) (lf 135805726941351) (lf 135805726941351)) (lf 16107266160)))) (node (node (node (node (lf 548899) (lf 864791193341919286) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8412553067204515938358) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 7010528434717234380808) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282160193960349040712) (lf 7453277332776530870314) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1400971) (lf 1080976068271767563) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 9371846811632964010042) (lf 4228259887) (lf 4228259887)) (node (lf 13758980237) (lf 765688909446594572) (lf 13758980237) (lf 13758980237)) (lf 974947)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (node (lf 105015777091751) (lf 8412724213885960978504) (lf 105015777091751) (lf 105015777091751)) (node (lf 117112082825364) (lf 7453205264187376533526) (lf 117112082825364) (lf 117112082825364)) (lf 3293449)) (node (node (lf 10805813403) (lf 7379517370382741323804) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866527) (lf 8855491117547673960538) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101321377) (lf 6493992592248802672672) (lf 15101321377) (lf 15101321377)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 1080963973643681803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282290339) (lf 8486403093894271664182) (lf 12282290339) (lf 12282290339)) (node (lf 15503794375) (lf 882780300735184904) (lf 15503794375) (lf 15503794375)) (node (lf 129207784521898) (lf 909828291610361904) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253963) (lf 1144034161448697946) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 8486403099391829803072) (lf 16040452263) (lf 16040452263)) (node (lf 14966972619) (lf 1071933684510949388) (lf 14966972619) (lf 14966972619)) (lf 8121147447)) (node (node (lf 117108525670547) (lf 125357748158536) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711688377) (lf 9371999941716876279880) (lf 16711688377) (lf 16711688377)) (node (lf 8120967253) (lf 765694407004733462) (lf 8120967253) (lf 8120967253)) (lf 3162391)) (node (node (lf 6375596059) (lf 8265006121918684200988) (lf 6375596059) (lf 6375596059)) (node (lf 12953575585) (lf 8855491123045232099428) (lf 12953575585) (lf 12953575585)) (node (lf 15772442819) (lf 7305766425083811184672) (lf 15772442819) (lf 15772442819)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 1144016568389681163) (lf 11074117765) (lf 11074117765)) (node (lf 12416589961) (lf 9371900852629469298742) (lf 12416589961) (lf 12416589961)) (node (lf 110514274869385) (lf 7010429357724455305228) (lf 110514274869385) (lf 110514274869385)) (node (lf 110621361578709332299202606) (lf 1071965575314260038) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302663) (lf 1144042956669141003) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 8412724209487914467392) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16174915729) (lf 828752501322055700) (lf 16174915729) (lf 16174915729)) (lf 8121139304)) (node (node (lf 12282224791) (lf 128657088397396) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276715) (lf 8855473095452583051340) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 8781559988681230073878) (lf 122610245001371) (lf 122610245001371)) (lf 3211559)) (node (node (lf 35736342732817) (lf 8855355975473992138780) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 6051162634893771505672) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 7231916400593078714404) (lf 1892455) (lf 1892455)) (lf 15033491552))) (node (node (node (lf 1188959098322862084) (lf 954873081494143048) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 837765199679471754) (lf 9371981917422762115126) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129206375243971) (lf 7453178237092054122508) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773452495) (lf 1071965570348154950) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11879456909) (lf 112162400469046) (lf 11879456909) (lf 11879456909)) (node (lf 409636) (lf 8855355999663247949896) (lf 409636) (lf 409636)) (node (lf 14698586323) (lf 1071957876316946452) (lf 14698586323) (lf 14698586323)) (lf 140204243271870)) (node (node (lf 120409073868947) (lf 128658162139236) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705591) (lf 8855464092651374805076) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 7453232287984164061210) (lf 140202833862875) (lf 140202833862875)) (lf 3211583)) (node (node (lf 8265006124671624773776) (lf 8486529180390187106332) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115943860034904068) (lf 693629116385280008) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846502) (lf 855785095410728998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 17046790270)))) (node (node (node (node (lf 1204357) (lf 954863182198259719) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 9371783759039157452854) (lf 303139) (lf 303139)) (node (lf 56629748359235) (lf 765686710423339016) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076604459) (lf 101166479114282) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1946263557) (lf 1026937272601968724) (lf 1946263557) (lf 1946263557)) (node (lf 7449468971) (lf 9371900854828492554298) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 909828289194442764) (lf 1695823) (lf 1695823)) (lf 679987)) (node (node (lf 12013756563) (lf 116561118134336) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 9371954905720602493000) (lf 100617327796375) (lf 100617327796375)) (node (lf 14161600663) (lf 7231862349700968775702) (lf 14161600663) (lf 14161600663)) (lf 3244301)) (node (node (lf 88521223348365) (lf 8412535038512355262492) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588751548590) (lf 8855464099248444571744) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 7181475939) (lf 7305658338692754096160) (lf 7181475939) (lf 7181475939)) (lf 3162463))) (node (node (node (lf 2483101701) (lf 864793387331960843) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 7822338321638029361206) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 8191264170624869285896) (lf 1646665) (lf 1646665)) (node (lf 69826572574827) (lf 7453340386469849055280) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385055) (lf 1117015861950873696) (lf 385055) (lf 385055)) (node (lf 4362477585) (lf 7822338327135587500096) (lf 4362477585) (lf 4362477585)) (node (lf 16040845519) (lf 6493947549655459119124) (lf 16040845519) (lf 16040845519)) (lf 17114800375)) (node (node (lf 116558702747794) (lf 136352864600136) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576050203) (lf 8412670172889455689804) (lf 34638576050203) (lf 34638576050203)) (node (lf 189124053729352) (lf 891813891356016662) (lf 189124053729352) (lf 189124053729352)) (lf 3293463)) (node (node (lf 10805829787) (lf 9371810766343270563868) (lf 10805829787) (lf 10805829787)) (node (lf 12953526449) (lf 9372026978707803340900) (lf 12953526449) (lf 12953526449)) (node (lf 57731139264549) (lf 882793494874718240) (lf 57731139264549) (lf 57731139264549)) (lf 85771235328007))) (node (node (node (lf 13221798021) (lf 981890281211904064) (lf 13221798021) (lf 13221798021)) (node (lf 101166211170440) (lf 8486511180285328752694) (lf 101166211170440) (lf 101166211170440)) (node (lf 1663051) (lf 8191020978444014092300) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 130854232637544) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (node (lf 417827) (lf 9371954901322555981888) (lf 417827) (lf 417827)) (node (lf 16175079569) (lf 738671709728833556) (lf 16175079569) (lf 16175079569)) (lf 16712122552)) (node (node (lf 50031738724379) (lf 123159932829786) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581243) (lf 9372026965513663807564) (lf 1581243) (lf 1581243)) (node (lf 120410617757850) (lf 828750302701420570) (lf 120410617757850) (lf 120410617757850)) (lf 3326247)) (node (node (lf 10625756967207516225564) (lf 8855392004271011168284) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14161633475) (lf 7453115184498247565320) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127207) (lf 101166076461092) (lf 65427989127207) (lf 65427989127207)) (lf 15301640203))) (node (node (node (lf 1188989885118226438) (lf 1035937874786959432) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 8633913991695749628042) (lf 8265006138411358617658) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 7453205258689818394636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8855513644349823500462)) (node (node (lf 1187977) (lf 126456051843126) (lf 1187977) (lf 1187977)) (node (lf 1499191) (lf 8412670170690432434248) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 7453376399873705295892) (lf 1728707) (lf 1728707)) (lf 3162371)) (node (node (lf 8043618172539877081226) (lf 128658296356966) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251522628260181950494) (lf 8855473099850629562452) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202833862863) (lf 828759098794573850) (lf 140202833862863) (lf 140202833862863)) (lf 3350935)) (node (node (lf 2617548835) (lf 9371972895929856196636) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 7453205256490795139080) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 999900283486847014) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954848892238331932))))) (node (node (node (node (node (lf 286725) (lf 1053928084040663068) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8855491083462813499420) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 7305649318299359805448) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129454243913) (lf 7453376409769309945894) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1138699) (lf 1144024264971190283) (lf 1138699) (lf 1138699)) (node (lf 3221569572) (lf 8043681238323460374586) (lf 3221569572) (lf 3221569572)) (node (lf 1679437) (lf 7305658327697637818380) (lf 1679437) (lf 1679437)) (lf 62129856913457)) (node (node (lf 1543675923) (lf 105565599039546) (lf 1543675923) (lf 1543675923)) (node (lf 279253416822489110) (lf 9371900862525073948744) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 5704933397) (lf 6272586621870053474326) (lf 5704933397) (lf 5704933397)) (lf 3260675)) (node (node (lf 18143888187405) (lf 136355146301546) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117047) (lf 9150666041026793046100) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612319) (lf 7453367395972985421850) (lf 140202699612319) (lf 140202699612319)) (lf 3162439))) (node (node (node (lf 1597575) (lf 1008906378532012039) (lf 1597575) (lf 1597575)) (node (lf 15369281669) (lf 8486367065097252634678) (lf 15369281669) (lf 15369281669)) (node (lf 12027736542807803314182) (lf 891813890416492552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407411962059) (lf 882798992432857130) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7526974222789667537028) (lf 1144030862913814612) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 9371972912422530613306) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 7453367388276404027404) (lf 7449731143) (lf 7449731143)) (lf 1859795)) (node (node (lf 46731190509587) (lf 131954281152576) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651925158) (lf 9371972920119112007752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135254830104774) (lf 7453232285785140805654) (lf 135254830104774) (lf 135254830104774)) (lf 3260687)) (node (node (lf 1302559) (lf 9371765730346996776988) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 9150639026026098540640) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 765699904562872352) (lf 15504023779) (lf 15504023779)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 981886979388424203) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 8043735279319965663286) (lf 12416508069) (lf 12416508069)) (node (lf 4899528713) (lf 5682263784414951669772) (lf 4899528713) (lf 4899528713)) (node (lf 69826438324327) (lf 909823888732012592) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1187975) (lf 1053968765702455398) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 8412670166292385923136) (lf 12953460911) (lf 12953460911)) (node (lf 16174932169) (lf 6272613642368306118676) (lf 16174932169) (lf 16174932169)) (lf 2089207)) (node (node (lf 10256632915856606773254) (lf 126457528238156) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 32438948806682) (lf 8412724216084984234060) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154083914) (lf 7453367393773962166294) (lf 51683154083914) (lf 51683154083914)) (lf 3277083)) (node (node (lf 12819095707) (lf 8633977032190565351452) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 9372063008604333998182) (lf 1597507) (lf 1597507)) (node (lf 57181383196708) (lf 8781559994178788212768) (lf 57181383196708) (lf 57181383196708)) (lf 12483387450))) (node (node (node (lf 319495) (lf 1144019866924613643) (lf 319495) (lf 319495)) (node (lf 3959775267) (lf 8486529194683838267446) (lf 3959775267) (lf 3959775267)) (node (lf 58829979607107) (lf 7453160222693544607756) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203907735759) (lf 909831585313407038) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 9372062987713613070400) (lf 12550856883) (lf 12550856883)) (node (lf 1080987069697294480) (lf 7453250299084138692628) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 69826908110910)) (node (node (lf 85232590957989897477251082) (lf 125359358771296) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 8486511196778003169364) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701903) (lf 6493992588950267789338) (lf 69825498701903) (lf 69825498701903)) (lf 3309867)) (node (node (lf 123708011454623) (lf 8855419025868775440412) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042021443) (lf 7305586267904576503816) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 8191264186018032074788) (lf 131407143526567) (lf 131407143526567)) (lf 15704580202)))) (node (node (node (node (lf 548875) (lf 837769590141796363) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 7379535399074901999670) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 7453232278088559411208) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 8781559997477323096102) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 614411) (lf 1026932874555457612) (lf 614411) (lf 614411)) (node (lf 1433647) (lf 8633977048683239768122) (lf 1433647) (lf 1433647)) (node (lf 42336164282380) (lf 828755799320117260) (lf 42336164282380) (lf 42336164282380)) (lf 7584153648)) (node (node (lf 10134659219) (lf 125356808634426) (lf 10134659219) (lf 10134659219)) (node (lf 531458844581478422) (lf 8634058121173113978952) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 14295908548) (lf 6051252714582900473878) (lf 14295908548) (lf 14295908548)) (lf 3211529)) (node (node (lf 17594132365324) (lf 139654620758136) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911309471) (lf 8855464095949909688410) (lf 105015911309471) (lf 105015911309471)) (node (lf 1843297) (lf 909811794104107034) (lf 1843297) (lf 1843297)) (lf 3293511))) (node (node (node (lf 1335443) (lf 1026920777309929483) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8043681236124437119030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 7453340364479616499720) (lf 127007083520195) (lf 127007083520195)) (node (lf 130857656139978) (lf 909820590197129258) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 253969) (lf 1053962168901124186) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8043681241621995257920) (lf 12819226795) (lf 12819226795)) (node (lf 1827023) (lf 8191264172823892541452) (lf 1827023) (lf 1827023)) (lf 2023543)) (node (node (lf 5704491029) (lf 116561655005256) (lf 5704491029) (lf 5704491029)) (node (lf 9076653868811560468630) (lf 9371981927318366765128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135254830006422) (lf 7231889371298733047830) (lf 135254830006422) (lf 135254830006422)) (lf 3195157)) (node (node (lf 6375612447) (lf 9371783744745506291740) (lf 6375612447) (lf 6375612447)) (node (lf 4362469408) (lf 8855473108646722584676) (lf 4362469408) (lf 4362469408)) (node (lf 15772475619) (lf 891813892027105312) (lf 15772475619) (lf 15772475619)) (lf 3244399))) (node (node (node (lf 11074084997) (lf 1080966172666970123) (lf 11074084997) (lf 11074084997)) (node (lf 12416589989) (lf 8634031089679745056822) (lf 12416589989) (lf 12416589989)) (node (lf 57729259970569) (lf 6272559594774731063308) (lf 57729259970569) (lf 57729259970569)) (node (lf 110621361578709332567834670) (lf 909834889216999492) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1302667) (lf 1080992562489983082) (lf 1302667) (lf 1302667)) (node (lf 16174817457) (lf 9150539929242110165056) (lf 16174817457) (lf 16174817457)) (node (lf 13758963857) (lf 8781370836397368541204) (lf 13758963857) (lf 13758963857)) (lf 2023607)) (node (node (lf 10256632915856606773254) (lf 123159530176596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824107) (lf 8855464088253328293964) (lf 12550824107) (lf 12550824107)) (node (lf 423388398255423514) (lf 8781541974282720559126) (lf 423388398255423514) (lf 423388398255423514)) (lf 3244321)) (node (node (lf 14966841503) (lf 8265060165114212745244) (lf 14966841503) (lf 14966841503)) (node (lf 3615931174303144902723) (lf 5460866824533992112136) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 125909249589412) (lf 7231889378995314442276) (lf 125909249589412) (lf 125909249589412)) (lf 14228185172))) (node (node (node (lf 1368199) (lf 918844284475113544) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 9371972910223507357750) (lf 102816082649251) (lf 102816082649251)) (node (lf 99740291233317385788735498) (lf 828747003226963980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994799) (lf 999906876395864132) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 3288604689) (lf 139648446742556) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 8412634141893413404744) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 909828289731313684) (lf 5704933443) (lf 5704933443)) (lf 140204310257855)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823350956063) (lf 9371954912317672259668) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913288357932668928030) (lf 7453223280784909303834) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260721)) (node (node (lf 864779649745649808) (lf 8855446047466539712540) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 97926090784102505085681668) (lf 6051225685288554807304) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143297191) (lf 7453250308979743342630) (lf 131407143297191) (lf 131407143297191)) (lf 16644104312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900819990092513334) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8633913996089433210934) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 7231889363602151653384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282196226605860044872) (lf 792726999885283370) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1663115) (lf 1117004867103031372) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 8265096210403906191418) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 7010555458514021908492) (lf 112713566560397) (lf 112713566560397)) (lf 974931)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 8486511190180933402696) (lf 105015777091735) (lf 105015777091735)) (node (lf 14295793812) (lf 6272631657866327261206) (lf 14295793812) (lf 14295793812)) (lf 3326217)) (node (node (lf 86322065875085) (lf 7527091322972686172188) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833775) (lf 9150639022727563657306) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101313184) (lf 7305649331493499338784) (lf 15101313184) (lf 15101313184)) (lf 3342667))) (node (node (node (lf 1089541) (lf 1080963975456096310) (lf 1089541) (lf 1089541)) (node (lf 15503515811) (lf 8855337975369133785142) (lf 15503515811) (lf 15503515811)) (node (lf 15503777987) (lf 7453376393276635529224) (lf 15503777987) (lf 15503777987)) (node (lf 1071985919098699946) (lf 101166881767472) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385035) (lf 1026943867054456843) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 8855337980866691924032) (lf 16040583343) (lf 16040583343)) (node (lf 16040714443) (lf 7453160227091591118868) (lf 16040714443) (lf 16040714443)) (lf 8523800679)) (node (node (lf 117108525670533) (lf 126457259802696) (lf 117108525670533) (lf 117108525670533)) (node (lf 136352328261814) (lf 9150666034429723279432) (lf 136352328261814) (lf 136352328261814)) (node (lf 8120868937) (lf 7231916392896497319958) (lf 8120868937) (lf 8120868937)) (lf 3211543)) (node (node (lf 4228112407) (lf 8412580074508629049372) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 9150639028225121796196) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 7453340377673756033056) (lf 15772442787) (lf 15772442787)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 900825487650652224) (lf 13221601413) (lf 13221601413)) (node (lf 828759099600830600) (lf 8486484158687564480566) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13490512009) (lf 7231790286609372577804) (lf 13490512009) (lf 13490512009)) (node (lf 110621361574202983892762670) (lf 999910180299456586) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433735) (lf 1117024658312331376) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 8486511185782886891584) (lf 1466419) (lf 1466419)) (node (lf 16175079625) (lf 7231862348601457147924) (lf 16175079625) (lf 16175079625)) (lf 2040054)) (node (node (lf 819742003734659206) (lf 131955623329876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 9150621000632472748108) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060489244874) (lf 6051252716781923729434) (lf 122060489244874) (lf 122060489244874)) (lf 3227943)) (node (node (lf 53330676293661) (lf 8412670146501176623132) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235326147) (lf 6272523563778688778248) (lf 15235326147) (lf 15235326147)) (node (lf 65428391796839) (lf 7453277329477995986980) (lf 65428391796839) (lf 65428391796839)) (lf 15033171979))) (node (node (node (lf 9740205138888510980100) (lf 1008916277022687304) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 8855491097756464660534) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314784459) (lf 6272613637970259607564) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203773452463) (lf 8781650089261079969866) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187981) (lf 116560447045686) (lf 1187981) (lf 1187981)) (node (lf 409620) (lf 9150503904843137646664) (lf 409620) (lf 409620)) (node (lf 14295916739) (lf 7453340371076686266388) (lf 14295916739) (lf 14295916739)) (lf 140204243140798)) (node (node (lf 6862900449933387776138) (lf 131956697071716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96111964126363120197550110) (lf 9150611997831264501844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321423) (lf 828755800259641370) (lf 15101321423) (lf 15101321423)) (lf 3244351)) (node (node (lf 1008911880453079184) (lf 8634103132980131954716) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853827) (lf 6051252706886319079432) (lf 117111478853827) (lf 117111478853827)) (node (lf 1071983720075411622) (lf 882806693175001126) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 819740903416971292)))) (node (node (node (node (lf 1335429) (lf 954863182198259723) (lf 1335429) (lf 1335429)) (node (lf 6778298403) (lf 7379562420672666271798) (lf 6778298403) (lf 6778298403)) (node (lf 56630151028807) (lf 7231916385199915925512) (lf 56630151028807) (lf 56630151028807)) (node (lf 60480320979018) (lf 7231979454286396899370) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 5167620109) (lf 1053958870366240852) (lf 5167620109) (lf 5167620109)) (node (lf 4228243495) (lf 8486511182484352008250) (lf 4228243495) (lf 4228243495)) (node (lf 5302214727) (lf 101164465848332) (lf 5302214727) (lf 5302214727)) (lf 64877763379250)) (node (node (lf 14161240211) (lf 123158187999296) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 8486529204579442917448) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577716423) (lf 7453223278585886048278) (lf 16577716423) (lf 16577716423)) (lf 3260685)) (node (node (lf 10805813397) (lf 8486322014807327686684) (lf 10805813397) (lf 10805813397)) (node (lf 9371810785588751548574) (lf 9150612004428334268512) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7181492323) (lf 7453232291282698944544) (lf 7181492323) (lf 7181492323)) (lf 3211615))) (node (node (node (lf 4630585349) (lf 864793392365174842) (lf 4630585349) (lf 4630585349)) (node (lf 127005875298467) (lf 8265060179407863906358) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528773) (lf 909801898499457032) (lf 4899528773) (lf 4899528773)) (node (lf 62129856929839) (lf 7453367408067613327408) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647199) (lf 1117015862219309152) (lf 647199) (lf 647199)) (node (lf 7583834161) (lf 8855355995265201438784) (lf 7583834161) (lf 7583834161)) (node (lf 13893214409) (lf 828747003763834900) (lf 13893214409) (lf 13893214409)) (lf 16712130791)) (node (node (lf 116558232961156) (lf 139651399532616) (lf 116558232961156) (lf 116558232961156)) (node (lf 32439015923739) (lf 8486457149184428113996) (lf 32439015923739) (lf 32439015923739)) (node (lf 189124053827656) (lf 909828289865531414) (lf 189124053827656) (lf 189124053827656)) (lf 3326231)) (node (node (lf 10805829783) (lf 7822320292945868685340) (lf 10805829783) (lf 10805829783)) (node (lf 12953526433) (lf 9372063007504822370404) (lf 12953526433) (lf 12953526433)) (node (lf 57731139018789) (lf 7453376406470775062560) (lf 57731139018789) (lf 57731139018789)) (lf 100064886702087))) (node (node (node (lf 7231862348606289805445) (lf 1026926274868150283) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166882275464) (lf 8634085132875273601078) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829174317131) (lf 666609717644263436) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507192090799) (lf 7453367415764194721854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 109961632350236) (lf 1695919) (lf 1695919)) (node (lf 417811) (lf 8634103152771341254720) (lf 417811) (lf 417811)) (node (lf 1080987069697327304) (lf 828753600833699860) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 2039992)) (node (node (lf 32437673615379) (lf 126458467762266) (lf 32437673615379) (lf 32437673615379)) (node (lf 1532061) (lf 8412697198885266473044) (lf 1532061) (lf 1532061)) (node (lf 999919527894007962) (lf 7305631313796454940698) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162411)) (node (node (lf 87046201075363972919820304) (lf 9371900838335818137628) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 630578721601978376) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 7231979450987862016036) (lf 57731273252903) (lf 57731273252903)) (lf 15301959780))) (node (node (node (lf 9731907717) (lf 1053952273296474184) (lf 9731907717) (lf 9731907717)) (node (lf 3288686629) (lf 8412580091001303466042) (lf 3288686629) (lf 3288686629)) (node (lf 8634004080183119200394) (lf 7010501415318493364236) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762365821102)) (node (node (lf 11879587985) (lf 128655075131446) (lf 11879587985) (lf 11879587985)) (node (lf 34638307680295) (lf 8486457146985404858440) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728659) (lf 891794097059708948) (lf 1728659) (lf 1728659)) (lf 3187075)) (node (node (lf 1286173) (lf 131956831289446) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 9150621005030519259220) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202833862815) (lf 7453277323980437848090) (lf 140202833862815) (lf 140202833862815)) (lf 3178821)) (node (node (lf 2885984291) (lf 8634112140179386712092) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 720650714149552136) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243941) (lf 101166210678822) (lf 62129454243941) (lf 62129454243941)) (lf 981870490002604060))))) (node (node (node (node (node (lf 548869) (lf 1116978478555529244) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 9150638988642703196188) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 7453223270889304653832) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 891803992664358950) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 106507) (lf 1144024265844047944) (lf 106507) (lf 106507)) (node (lf 3221569548) (lf 8265042167208377647162) (lf 3221569548) (lf 3221569548)) (node (lf 42336231399437) (lf 7453232280287582666764) (lf 42336231399437) (lf 42336231399437)) (lf 7584202856)) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (node (lf 531458844581576742) (lf 8265123239698251857992) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 5704818709) (lf 828747003898052630) (lf 5704818709) (lf 5704818709)) (lf 3318163)) (node (node (lf 17594132414484) (lf 139653681234026) (lf 17594132414484) (lf 17594132414484)) (node (lf 140200686117039) (lf 9372026969911710318676) (lf 140200686117039) (lf 140200686117039)) (node (lf 17114587343) (lf 882790196339834906) (lf 17114587343) (lf 17114587343)) (lf 3211591))) (node (node (node (lf 1204363) (lf 1008906378532012043) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 9150449851752004452406) (lf 125355399856260) (lf 125355399856260)) (node (lf 12027736546106405347334) (lf 909828288926007304) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407411962027) (lf 7453376411968333201450) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 918813498284261508) (lf 1008926172627337306) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 8855473085556978401338) (lf 12819243183) (lf 12819243183)) (node (lf 7449862223) (lf 7453376395475658784780) (lf 7449862223) (lf 7449862223)) (lf 1859763)) (node (node (lf 5704425491) (lf 136352327729216) (lf 5704425491) (lf 5704425491)) (node (lf 9076653869361651925142) (lf 8634112164368642523208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122059885166742) (lf 6494019608349008805910) (lf 122059885166742) (lf 122059885166742)) (lf 3293455)) (node (node (lf 2214846491) (lf 7084387479601361141788) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 9371999954911015813216) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772459235) (lf 7231916398394055458848) (lf 15772459235) (lf 15772459235)) (lf 3309929))) (node (node (node (lf 4630814725) (lf 1026922976333217803) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 8265096208204882935862) (lf 11208532105) (lf 11208532105)) (node (lf 57729259986953) (lf 5903624713299868942348) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324303) (lf 1071953475720249392) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1302673) (lf 1080990363466727526) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 8486457142587358347328) (lf 16174686383) (lf 16174686383)) (node (lf 16175079631) (lf 828750302298767380) (lf 16175079631) (lf 16175079631)) (lf 17114783927)) (node (node (lf 1252017190627065862) (lf 131955086458956) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819325107) (lf 8486511192379956658252) (lf 12819325107) (lf 12819325107)) (node (lf 51683154083866) (lf 7453376400973216923670) (lf 51683154083866) (lf 51683154083866)) (lf 3293467)) (node (node (lf 14966579355) (lf 8855337961075482624028) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 9150666053121420951658) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 828753601907441700) (lf 125909316706469) (lf 125909316706469)) (lf 12886040640))) (node (node (node (lf 581639) (lf 1144019867797536832) (lf 581639) (lf 581639)) (node (lf 7181000739) (lf 8634103147273783115830) (lf 7181000739) (lf 7181000739)) (node (lf 99739700883462732043010058) (lf 6051225687487578062860) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735727) (lf 8781560010671462629438) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3288473613) (lf 126454307012636) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 7822338331533634011208) (lf 12282388643) (lf 12282388643)) (node (lf 1080987069563076752) (lf 828759098391920660) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 69826907979838)) (node (node (lf 85232590957989897410068490) (lf 126458870415456) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 8634085149367948017748) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 828752501724708890) (lf 69825364451407) (lf 69825364451407)) (lf 3178801)) (node (node (lf 123705863938193) (lf 8412724189696705167388) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505183301) (lf 7453160220494521352200) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008828350631) (lf 909817291662245924) (lf 127008828350631) (lf 127008828350631)) (lf 15704612970)))) (node (node (node (node (lf 286739) (lf 837769595577647158) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 7822257256844736544822) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 747672311913824264) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 66528037642313) (lf 828759099868315690) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155211) (lf 1053954472319729740) (lf 1155211) (lf 1155211)) (node (lf 3288719403) (lf 8855337977568157040698) (lf 3288719403) (lf 3288719403)) (node (lf 5167939596) (lf 7305676342096147333132) (lf 5167939596) (lf 5167939596)) (lf 16175194289)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957927) (lf 8855419050058031251528) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295908500) (lf 6493974572352735019030) (lf 14295908500) (lf 14295908500)) (lf 3227913)) (node (node (lf 88521223397525) (lf 6863008536317934354460) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866551) (lf 9150612001129799385178) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338081) (lf 8781559990880253329434) (lf 6510338081) (lf 6510338081)) (lf 3342663))) (node (node (node (lf 1597587) (lf 1053942377423388726) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 8265042165009354391606) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893181639) (lf 7305793433487435923464) (lf 13893181639) (lf 13893181639)) (node (lf 130857656139946) (lf 8781559999676346351658) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 385041) (lf 1080983766665396314) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 8265042170506912530496) (lf 16040452267) (lf 16040452267)) (node (lf 1958095) (lf 909804097522712588) (lf 1958095) (lf 1958095)) (lf 8523817079)) (node (node (lf 5704425477) (lf 119860189937736) (lf 5704425477) (lf 5704425477)) (node (lf 12953526455) (lf 8855491107652069310536) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568218308758) (lf 7305676347593705472022) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3227925)) (node (node (lf 2080595991) (lf 7379562406379015110684) (lf 2080595991) (lf 2080595991)) (node (lf 12953575609) (lf 9150621013826612281444) (lf 12953575609) (lf 12953575609)) (node (lf 15504007363) (lf 909828290536620064) (lf 15504007363) (lf 15504007363)) (lf 3285391))) (node (node (node (lf 13221568645) (lf 1080966174479351866) (lf 13221568645) (lf 13221568645)) (node (lf 11879620745) (lf 8855392018564662329398) (lf 11879620745) (lf 11879620745)) (node (lf 7047028745) (lf 6493920523659648335884) (lf 7047028745) (lf 7047028745)) (node (lf 110620845065368920025317422) (lf 909835988728627270) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 1080992562758418538) (lf 1433739) (lf 1433739)) (node (lf 16174686353) (lf 9371900858127027437632) (lf 16174686353) (lf 16174686353)) (node (lf 16175079629) (lf 6272631656766815633428) (lf 16175079629) (lf 16175079629)) (lf 2039929)) (node (node (lf 10671546515) (lf 125358553464916) (lf 10671546515) (lf 10671546515)) (node (lf 12550824091) (lf 9150611993433217990732) (lf 12550824091) (lf 12550824091)) (node (lf 122610245066955) (lf 8191264178321450680342) (lf 122610245066955) (lf 122610245066955)) (lf 3277089)) (node (node (lf 1318945) (lf 8412634117704157593628) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 5682227753418909384712) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 7453250307880231714852) (lf 125909249589412) (lf 125909249589412)) (lf 14228217940))) (node (node (node (lf 1630343) (lf 954873077803057159) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 8634112154473037873206) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 7010456379322219577356) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485263) (lf 909835983359918150) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9731940489) (lf 102266795671606) (lf 9731940489) (lf 9731940489)) (node (lf 837769598262853778) (lf 8486421118188385828936) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107586627) (lf 999900282278887444) (lf 6107586627) (lf 6107586627)) (lf 140203773386943)) (node (node (lf 120409073885339) (lf 139653010145376) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 8486529211176512684116) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357382577569822) (lf 738675008263716890) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309873)) (node (node (lf 1008894837821505680) (lf 9150593952646429409308) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681079912863791333380) (lf 7305604282303086018568) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 828759099599880230) (lf 135805189808295) (lf 135805189808295)) (lf 16643981323)))) (node (node (node (node (lf 1106053) (lf 900819985864507403) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8855274924974350483510) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 7305676339897124077576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196226605860028488) (lf 855785095679164458) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1155085) (lf 981901276328181844) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 8486457139288823463994) (lf 3154468903) (lf 3154468903)) (node (lf 13758931085) (lf 7453277316283856453644) (lf 13758931085) (lf 13758931085)) (lf 974899)) (node (node (lf 12013723795) (lf 139650460008506) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8634085142770878251080) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005383) (lf 6493992586751244533782) (lf 14967005383) (lf 14967005383)) (lf 3178765)) (node (node (lf 10537361557) (lf 7822239228152575868956) (lf 10537361557) (lf 10537361557)) (node (lf 140200551833759) (lf 8486529217773582450784) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859683) (lf 7453223284083444187168) (lf 1859683) (lf 1859683)) (lf 3178841))) (node (node (node (lf 872488965) (lf 1116992772475125814) (lf 872488965) (lf 872488965)) (node (lf 12282355879) (lf 9150485880549023481910) (lf 12282355879) (lf 12282355879)) (node (lf 15503843527) (lf 891787499989942280) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 1071957878195994672) (lf 1957999) (lf 1957999))) (node (node (lf 647179) (lf 1026943869671735392) (lf 647179) (lf 647179)) (node (lf 1450033) (lf 9150485886046581620800) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 6051225691885624573972) (lf 14966972615) (lf 14966972615)) (lf 8523800631)) (node (node (lf 85771907383428) (lf 128656283091016) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 9372026963314640552008) (lf 1531963) (lf 1531963)) (node (lf 8120967241) (lf 7453277321781414592534) (lf 8120967241) (lf 8120967241)) (lf 3227927)) (node (node (lf 6375596055) (lf 8486367050803601473564) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 9371999957110039068772) (lf 106115691389089) (lf 106115691389089)) (node (lf 8634112179769926238370) (lf 7305793446681575456800) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3187075))) (node (node (node (lf 11074183301) (lf 900825487919087680) (lf 11074183301) (lf 11074183301)) (node (lf 101166882275492) (lf 8855419040162426601526) (lf 101166882275492) (lf 101166882275492)) (node (lf 13490495625) (lf 7305577262904345001996) (lf 13490495625) (lf 13490495625)) (node (lf 132507192090855) (lf 111063023288394) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695879) (lf 1144046255204073483) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 8634085138372831739968) (lf 450611) (lf 450611)) (node (lf 15101141137) (lf 7305649324896429572116) (lf 15101141137) (lf 15101141137)) (lf 16712122552)) (node (node (lf 1269787) (lf 136353669906516) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 9150639015030982262860) (lf 102816351084699) (lf 102816351084699)) (node (lf 122060489244826) (lf 6272613645666841002010) (lf 122060489244826) (lf 122060489244826)) (lf 3260711)) (node (node (lf 10625612834976808796176) (lf 8486457122796149047324) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 13624729795) (lf 6493884492663606050824) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 855785095276511268) (lf 61029942616135) (lf 61029942616135)) (lf 15033524320))) (node (node (node (lf 9740205138888510980100) (lf 1026930675532202056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944579064422538) (lf 9372026953419035902006) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314800843) (lf 828750301761896460) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017742)) (node (node (lf 10805715081) (lf 123157516910646) (lf 10805715081) (lf 10805715081)) (node (lf 3355738132) (lf 8043735289215570313288) (lf 3355738132) (lf 3355738132)) (node (lf 14295916691) (lf 7453367392674450538516) (lf 14295916691) (lf 14295916691)) (lf 140203706269886)) (node (node (lf 8043492070650799079562) (lf 136354743648356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608856825886) (lf 9371972926716181774420) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 17114603743) (lf 7453250302382673575962) (lf 17114603743) (lf 17114603743)) (lf 3277119)) (node (node (lf 1008911880453062800) (lf 8855464061865049227292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571876035) (lf 6272613635771236352008) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108012517094375590) (lf 891813892429758502) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 864776899690758172)))) (node (node (node (node (lf 1597573) (lf 954863185889493046) (lf 1597573) (lf 1597573)) (node (lf 303109) (lf 7822284278442500816950) (lf 303109) (lf 303109)) (node (lf 56630151012419) (lf 7305703361494888349704) (lf 56630151012419) (lf 56630151012419)) (node (lf 60480320978986) (lf 7453340383171314171946) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 81000833945388945089052676) (lf 1080980466318344203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9371954898024021098554) (lf 7449468967) (lf 7449468967)) (node (lf 6375989323) (lf 7231979437793722482700) (lf 6375989323) (lf 6375989323)) (lf 2023651)) (node (node (lf 7748434236364146507923) (lf 125357211287616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 8634103157169387765832) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 738672809240461334) (lf 14966907031) (lf 14966907031)) (lf 3162383)) (node (node (lf 10805813389) (lf 8633895967397272535068) (lf 10805813389) (lf 10805813389)) (node (lf 9371810785588751483038) (lf 9371972933313251541088) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 6913024067) (lf 7231889376796291186720) (lf 6913024067) (lf 6913024067)) (lf 3277151))) (node (node (node (lf 1409392645) (lf 900822189115768890) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 8412634131997808754742) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 8781559980984648679432) (lf 57729259987013) (lf 57729259987013)) (node (lf 69826572574823) (lf 7453376415266868084784) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 647215) (lf 1080989262411497483) (lf 647215) (lf 647215)) (node (lf 7583703057) (lf 9150503900445091135552) (lf 7583703057) (lf 7583703057)) (node (lf 15101190349) (lf 7305604288900155785236) (lf 15101190349) (lf 15101190349)) (lf 2040055)) (node (node (lf 954848892909928580) (lf 116561923440716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34088820293674) (lf 8634031101774372962380) (lf 34088820293674) (lf 34088820293674)) (node (lf 1794139) (lf 7305766419586253045782) (lf 1794139) (lf 1794139)) (lf 3162395)) (node (node (lf 12819112095) (lf 8265042150715703230492) (lf 12819112095) (lf 12819112095)) (node (lf 12953460897) (lf 8855491124144743727206) (lf 12953460897) (lf 12953460897)) (node (lf 57181383442500) (lf 891800694129475616) (lf 57181383442500) (lf 57181383442500)) (lf 10470088732))) (node (node (node (lf 1105927) (lf 1026926277485690944) (lf 1105927) (lf 1105927)) (node (lf 101166882259080) (lf 8855446061760190873654) (lf 101166882259080) (lf 101166882259080)) (node (lf 50032947060803) (lf 8781316788803793485836) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203907735783) (lf 882809987549134910) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7600842271574581133446) (lf 116558702215196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 9150611986836148224064) (lf 3959873587) (lf 3959873587)) (node (lf 1008919579920498832) (lf 7453232284685629177876) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 2089087)) (node (node (lf 50031738740763) (lf 128657491050586) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581213) (lf 9150566961834990714964) (lf 1581213) (lf 1581213)) (node (lf 1826911) (lf 7453205266386399789082) (lf 1826911) (lf 1826911)) (lf 3195179)) (node (node (lf 10625756967207516225552) (lf 8265123215508996046876) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 7305577260705321746440) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7453340379872779288612) (lf 61029808136231) (lf 61029808136231)) (lf 15436144742))) (node (node (node (lf 13490004101) (lf 1080973871060746312) (lf 13490004101) (lf 13490004101)) (node (lf 3288686605) (lf 9150449853951027707962) (lf 3288686605) (lf 3288686605)) (node (lf 8634058124478226456714) (lf 7453223273088327909388) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9372026984762097385646)) (node (node (lf 1319057) (lf 131953610063926) (lf 1319057) (lf 1319057)) (node (lf 30239992635415) (lf 8634031099575349706824) (lf 30239992635415) (lf 30239992635415)) (node (lf 14698569923) (lf 909808495569223700) (lf 14698569923) (lf 14698569923)) (lf 3195139)) (node (node (lf 18143888236565) (lf 136354877866086) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117051) (lf 9371981933915436531796) (lf 140200686117051) (lf 140200686117051)) (node (lf 14967070927) (lf 909828290133966874) (lf 14967070927) (lf 14967070927)) (lf 3195205)) (node (node (lf 2886000675) (lf 8855473069064303984668) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 6272631650169745866760) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500755045) (lf 1071957877524906022) (lf 66527500755045) (lf 66527500755045)) (lf 1008892087766876188))))))
set_option maxRecDepth 524288 in
private def p33244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424381c26b0e061d827ffc29d00ca02247ff833b03fe403613587610f6a1d547724fff853a06c47ff8d30a0173c843ba50099c76387c803c27f194540166be900398e609fc6bb50019ed609aa7ffcc1901d63bda7fec58b1ff713e42ad4ff98cb21bda7b5cf6b0e893fde1808d371a623fd613f8c649fe703fc2704fef9e4e1de63d087789f2f0a7403281b11f2e3fbc7724ff1853a06c419d8ee506f63fbe3aa87b50ee93fb66fc83011a791e563bd87949fd71edc39f4fe9820a05127f3c091038e3f4a7f2c10f00653f8e0de80de9fc300c420b4fdf886614aa7a6cf4d04d53a2e0498e8a9d27013c7494fdd8b1a03bc024806903ba05f405284c901053f6e032822c8e4b1c940604fd982fa05827c1c0651f053f5e0808fd58956037a7e9c1011fa312b406f49a7931e0da44d34fcf83f608aa7e6c2c701bd3f2e1d381d69f93022c78e4fc78f0a1c2a7e2c17d03d93db67b681de9f870f2c7d04fc1800a01ca78fcf1f01813efe14b8ee49f7b04047dc4fbb8f0e1e4e3dc87929f73024c15180de88ff025423f478980c2030438f87b70e1601dc00287588e47030438f87230f6e1ed4385878900ea001c2104483812a120a7dbc06d054a037a7d9c1b101123eca7dac3011ded3ece0848fb186023c727d7c26b001e05827d6c3030d393e76075849d1f393eae07584a30bba3e72394c72901811cde3b087b50e6e3e8a7d4c6e10add3e9e370837a9f4b030438f87b70e1601da7d1c061028d3e8630d846c9f27031c0668f929f3f0d940eb4f9d888e3cce0308f329f370cf434e4ee98e3e03023accee9045905363ac87a10e7605327ccc057026d3e3e0308f8e9f2f0cec1ba4f958e161edc39981469f27125c0524f9180c201ea7c7c03b00e53e3607482911ded3e2e0308f149f13018401e844d00e93e1e1d382c29def018479387a10eb208ac00780051ded3c9e03087130e763c9a78fcf1f045d3e16030814a8eef1ebc3bb4f83821206bc045833b060205847b98f819e421d0a781c01501823c0c37f4f7f8f421d927bdc1b101123dea3c0c7b50f013df60868f528f1f1dec3c74f7b86ea05843bc87a10e8d3de639080c09e0b0cec0608f0502c13dde7a381d69eeb3d1438d4f73821205125c5cb8b08c62d227b8c0c10ac207727b7c06101d206a40eb81451edb3c843a64f6b8f5e1d8a7b4c08f01e63ce27b3cf210ec11c9e39380c09ecb0b6417a4f63838a0e8a7b0c5ff0da53d7e16f837306813c660788f189ebb1cb43dc870c9eb712bc06f4f59856e09727abc4bb0b153d5607787069dc3031c0668ee09ea701ac0e4831502a93d461db80f703d93d3e16c82f29e9b0304781875e8ebb1edc3ae4f4b874a0b0a7a4c7b50ea93d1e3a68f458f6a1c3a79fc0651e7d3d0e2c681dc9e3b018c78e47038e061cdc0a64f4180963ad279fc03900e53cf63dc871882bf1c7c3ae80c102be09aa79dc0f51e73014c0514f378f721d7a78fcf1f0ea93c6e0328f2a8e2f069c0c080c1013e1c7c3db87168e0f023c02480a28dfb1d443ac86fd0e0e1c2c3c68f1a9e6b1c8c0604f3381821c7c39186fd0e061c2c3c48f1b9e3601da798c7b50f113cbe2c585249e5b1d643d0878c9e5707fc1164f29879610a2793c07300060512792c0951e4712a406f4f1d9e3a0302790c7b50e6d3c7e3da87229e3b1c9475881448edf1c1c3b74f1b800e108a78cc08f03363b8278bc7b70e653bf60318efc9e2b01cc771c0c11dc61c2a789c7af0e893c4622884129de73bcc3a84f0f835e0512786c2b106513c2e3db87509e131ee43a047858f6e1e12783c0c11e0b1d04781c7b90e413c063a481d89dff075c0608ee30e9105e604881789dfb042477dc0c10e461c0c39b81469df304340aa47398e721ebc3ab4ef7828a01cc77ac7331de71edc3854ef18e963bbe3dc872c9dcf024c7734eab812a3aaa776c7070eb13bae2cd861c9dd31d6406087070e4d3b9e156827682f702440bd4ee583fe08aa0bdc11502f53b8e3db871e9dc301440514edf8d6a1b9276ec09102f50e7635786d287370e7406c839a9db7197c3794ed987fe143276bc20f04221aaa76ac6af0dcd3b4e36086d49da33ab40194ecf8d6e1b9a766c1d507553b2e19986d89d931aec3794ec7805a00bc2db4ec5855a09ca273c2ab04e9137626e80cb09cd3b0e35b8369060d3b0600d802f08213afe10382729d7b147c28b811e9d77044409b4e9f87ae3a7a75cc09509620f5c2414b59821a04da5aaceb916a72d4c2fe860916a92d4e5ac85ff16a53ae65a78b4d0c062d223b8c7b70ee13ade03786c908713ad603480f701053ace3c58eb18f5e1ce2757c0d101ae00ca756c20904161aaa293c6c90a4e01bc25884389d5712cc2414ea98d7e1b52753c0f71d4b06f40f64ea38976037a3cdc69f0d4a14a236dc6bd0db507de3db879a83e307dc06381f09d430efc07e82d29d3f0254258847a8a5b14b435085269d3b14a429386c91d353a4604a83d11d213a6e255806f08a20f3c21c4e8f89563a3a74cc1c10b263a5e256858a9d2b01a4255845508713a4e03480fb08ae020a748c491095211ea747c45509c93a3623185449d170abc13b4e89841a09ca743c4630c413a16231854a9d0717b473c4e818986135c06f4e7f89ea13dc0194e7d857a1a3273dc2df06ca0cfa73cc20d0556090273bc2bd0509) (ReplayFast.packedGroup 6 0x22c19d81ff04d61d7c3dc87210ec21ed43aa870f0e0201940d8802f020640043b480eb01823cac24d85d319d2060c01c801500ee107c21d8439194d33a62e9849b18b200dc00a8077083e10ec21c8cfa8ed32f840c18bda8acb06f40358ef880f70774321807b1afa30846f88e13011206c419d8061053a07fc135875f0eca1ee43d087210e961d1c2b28dab01d203043208ce9021a03a4044806b02aa072c8098e4302fa0594383c56103b11906044810702fe05822b2c06b037a055400d81030e0d01ee0ee86430aca35dc6f68c19036201943208da3074e1da4672810d00d605540e58e2b01b6031c1d380eb00f6163c0ef407b81d60a4c3a6874f0f6a1ebc387876d00f601cc7c3843b007a1a0c711849709c11da6075817f1eee3cfa320c1bd1bda01ac0aa801b206a06f40358155021a33940be8103007203ac0d8808905263cfc385870d0f6e1ee437d873f0ea21cb40b0816302620ce4275822d03f63d3a116c065002a08ac116859f1f5915960ee8643207601ac2b2864117e2357c3258cc1021a0554063810d00a2023c053813d09e2125c286464b874e06ac075808f1e7e1c3c3da874d03ae09f40be8f3b1ad919060ff806501160a4c03581b1067609ac3b0875f0eca1ed43dc87a10e1e1d5439087690ee61d1c3a08641021a05540e58e0901d6030479585d30c960e9c6e084a31b7a3a6c6dc803d089601da325c5d301b603640d8829306ee0b0c36f864b0d063b8433f817d1cea159c0b24e098396043402881b105262fec61d80ed074e03041bb84a30ace30d40b2851b02fa04e47c9850c8e830a4c04581ff067609ac3af87b90e421d843da87550e1e1c040d88065020e40040bf8bfb01d600e40608f2b002a01dc24d85d3078a106c21d84391b791906149808b03fe0cec135875f0f721dcc3b487210ec21ed43aa81b100ca01ac5f08ccb01d60e9c0608f2b1f0e0ddc24d85d30d06190436f8d010cfe032406c903302a91596045829300d630346b98d9d01d606c419d83a7207e337c0868155018e072c70485650f721d043af826b1e72003c7ec456580c21c843a5877301820ddc2b281dea07f05fc7d781d6a07740ec321503d81d63cfa81dc1bd00d6055400d9039833e40d2383c0f10e0d40de01c80eb00c206f404583a503da05f40b087430f6a1c3c039503581e2028e04780a2a067040c00d82930e0f023c800817d0145077632181dd1afa37c47098707192e0a046ea82511c6540be03581bd02a9406e0448103021a05840c18ce88e0f384c14e808903fe0cec13587610f6a1d5402480ef00ca01ac0418f2b1c8a177422a8e3e83bb190c80d81dd205e1c1c70c503189461154713470781de1c1c1af9020a05f3244816ce19205709441418dcea0433aa419a41dda0420774812d02504fe326a814c103021a4004813d027030205fc62c502798f6060c665502584fe3dc613e825118fd077680481ff0116019414981b1067609ac3af87650f721e84390874b0e8e3fdc800816502063dc4149806b1b5e03b41d381dd02aa03040e585611ca93dc63af87b90e961c840458065052601ac0aa827d04a2072c6cb8de501da0e9c7b84ff781de3fda811cdaf02fe33b2810c06b037a0554081810d204240340ff8293200205f475383bd1936060c676502180d606f40aa810303fe0a4c80e817d2002402280fc25104fa35b2800c08b03620cec8008160a03b03dc383501b9bda406680c8df89f5f022c3a7874b0f5e1ee43b187411f5d4066128827d1b911c0e07b819f0e0d190e3218703202f38ec7fa8e1ea02b377c1288e489feb39247b9c25104fa377a381cf731afa37c47098d37011206c419d810900ca0a740ff83010e053dce1498737202240547fa8f73201b09fc6394f73860207fc045806505260cec806473785261cdc7b990159aee34c40d883011c3204240a6c065029a3f3e03282511f9e373a7b9cf73201309f47ffcd6d04a235fa7fbc17d0e0d3dce0ff808b05260cec13587610f6a1d5403282931dca3fb4180825120111d160d8806506023dca39bcd731a4a04240d88ded0676022c1498f5502fa05843a287af0ec609ac0fe8dc904a237e2321cff70c86380471d8d83185a350439b8cf500a2019439980f51f291cce08481af0e161edc3998fa29f2b03ac039803d1cba35160478497014d1cde08481af01d601947ca8f3e8c873fdc3218df11bda30346b98d2501160cec0d881091a8a05840be873705263f0607a8f398116023c13581fd1e7237226a2c0eb00c20cec04582930e861d143da87af0e1e1d8c6a24f4380c201ca6a8c1b101d6018419d82931ee61ccc3db870b00c2022c79387a10eca35167e0826a8c873fdc0478065053a3ffc1808d0b1a6e2f9c6988089036203ac19d81ff04d61d843af87650f6a1ee43d0870f0eaa1c843a587690ee61d1c11680c10ba6126c80a853f1a8a353c6a88d13074e3e1c1bb86830c861b7c13e8d531a3a19fc02980c901b2028c2c5817d1e8535460758f191e7e32d26a2c0eb0182128c6a38e9b1a8a00f403b844d1aa14056044816702ca040c083817d196a404e0288136a01309f468e4fff853a3ffc5f88d7d1a1603ac0da8ef6a00b3c646604ff7a01240147fb9012a00b40148048fff202737c4808cded201f09fc6434fff83620224032829d1ffe384c69b833b03fe)) (q (ReplayFast.packedGroup 6 0x3e62101c77303ba01dc17d900d03fe0a44195826b0676401a0eec77300ee0bec75d82030ee601dc3258d771c3e30640d881dd1b460e9c3a08e6319c93afe0be80a29cc70bec3d18d311c3e0e9c1488ebf045600140fd8e6300e53afe17d87a31a62387c1d380eb0eae3bb43a7871303ae3e3c731c17d1cc6373a0eec2fb03ba07ec6e78e7980a640e20eec29104563bb438980eb207a3d0c672803503b91cde366832c8c971dcc101807705f61cdc3258c2d1b0636d4060873f19ea3bb4389805101ea39e2325c1ff05220bec39f87530eae3cdc3a7826b067609f45f88d5f1ada03ac32583a70f4606ac6608d0b1cc605f40eb4e63821a014c09b473785f61cdc616873f1dda1c4c78c903d19e91cde17d80f103fe0a4439f87531e6e09ac19d827d1ada014c0cf80a284071dcc03b82fb1d76080c3b9807705f61cdc75f8da31c3e38640778049010635dc04480ed034e0e9c148806504a2373c0fd822b0eae3bb43a787770e4e0de424d90310dbe38ac0e58e631ff93afe75f90089d8b041c6744ebf83fe0a4439f87531e6e09ac19d8ff48e6f01dc39b83231ee6387a101c77300ee0bec1018ebb9c7635f47098299067607fc741c26b06571d847a4822a86470c8c351832a84070124077877300ca01dc17d82911d0635dc70f808903621cdc0de901d02fa020c75d8203074a38640fa8fcf1dda1c9c81885931c553aee21d829101623a4c22a8e231c5a389c1e385dd1d1f08bc744cf2d0845080e1018ce5020e03bc02480831c3206c4044829100ca3f3c3a987571dda3c243bb872702c60de4818853f0dbe3a647154e838ee60a4403b82fb03fe1cfc3a98f3704d609f47fa833b1ffd1dce6f68df1201e35cc70081b11bda0a6419d8df100ee0bec7418c0d1d1236741d383750ee63cdc135800f1ef605f47e04e899ae6354469281bd03620cec7478e890336337a744cd73067606c46a88d25037a3a24747c0f1053207b479c83a50ec61ddc1ba4e899ae6041c0788d511a4a06c414c833b02fa40dc7bd4e839bda40646f84e7980c23e5273ac1b31df9398e0478fdc8eb301943ac4e4380ca3c7a38bc0e50e2d38260468f9c99f70a447d546fd80ce1bf2293c5270a5133a614c900092bf01947f847b985263e1a3dbc08d1f411ed60468fc28f67129c7d447b1853a3eca3d7c49f1e511eae0d48fe88f5301bc7eb47a783523e8a3d1c1a91f1901e6030807880eb018403a416181120582115c0650455058e044816282cf02240b3442580ce1092211c067084511a604684688843019c210442980ce10a2213c067084d0596044816484630194118422f80ca08ba0a3c063028d052603181488297018c0a5414580c60512233c08d08cd11ae046846a813f021c04f426b811609aa236c08d08d91c063da87008e5f1ed439747a18f6e3ba237dc7b70df51e7e3db87aa8f231edc3c8477b8ef61eca3ccc77b0f511e0e3bd87a28eff1dec3c147658f421ec23afc7a10f4d1d563d7879e8ea31ebc3cc474f8f5e1d3a37fc7b90dfd1c263dc877e802b1c2400a47058e0a0052380c70100291bfe37f80148df71bec00a407381d201840394747867606c414c83748e8301840d380eb007205fc039473f80ca3efa396c10900c63c3a320c1a70c811c8602a8f928e3f06fc7a846d98d7e1b62273c09309cd1c660498ec48e1f015c75d470781263afa321c0fb1d1d11ee04a847a814f023c05345db80da3a0a23ec09508f9120604a8480848301b4120427b812609ea139c09304e509d6049827484ef024c13b453d81263a2213cc09304f110e6037843882ab01ac0aa408380d2020a052c08f014902a604780a882ef02440bb4175812205d219cc6bd0da908b60368e78840701240eec19b2069057e15a8f5a80ef190c03b8e011c76387c8038e3b02be36d46c181a71c3e405c61680c119ea0434028806500d6055406381cb1cc63b840be80ed1f2a1c3c3da874d0b1e0762060c0ed034e07fc044829100ca041c0bf80391e7e1c2c3db86fb0e7e1d4400a80c10c81057e70f8e3b200e159467a8d83202e30b471d80eb037a387c0ff8089052201940358155005a006c08c8117206a05f42ad81dd017a06cc73185210d563cfc38587b702be257c13e85a7044e377a0eec03901d6041c0ff80890522019479f870b0f6e1bec39f8751002a0584060c1631e563b942cf84ef067a01ee35c869c80ef190c03581dd00f601dc6be8c211be2384c64b80890362018414e833b03fe038c135875f0eca1ee43d087210e961d1c060901b205e36ac0c0816502aa072c3838e4280ef01dc80181b1202201941018c191922368c0758037074e0604039cf7700e5080e0328089052601ac19d81ff0e8240a413587610f6a1c3c10080eb040608b4800800300e508b6075817d00ca01cc01a8136840709fc62c420184fe2f6a03bc0771aee32446f68c190aca339411682010406060c6f68c1901d601940d880890072041c1498f3f0e161c3438787110f6e1ee43da87af0e3e1cfc3a887190e5a1dac3cc80c102c2058c04f813109d60ce416183650d3a08bc2ed8e2c8673121424d868301fe1384271843b0b1a097481081e90a7a1a7435988da845b060c07580650362022401c810705263cfc38587b70df61cfc3a8801502c2058c2778339045901de8068565037a01ac80781550526) (ReplayFast.packedGroup 6 0x337c08380391e721c2c03c902b19d2380415381bf0f5238142238e0aa05707f41268dc89e7335cc0838ded1fd63ce4808c33b03620582807c17d1bf2380e03b8d731bda03047018f399cc63802701cc0d1ed2372401d80f305320cec79c87611e8a01e46fc80f30782382c2268e030e4207b2060c0c11bf1400e15381cd1fa53fc60e687409f3319fc33e85ad0c653dc62788ed89d470f1c2104e338cb6037a060c25300ef01dc0608e329d07016c208415f839201ac0af4e3f85f61cfa709c1d9013e3cf43a540c180ee030470c4df1806e060403946178976185a6eac2fb045d325e19083190d55248e14885d90d0a193a3a0c2b51d450bfe2d3863284031cbc38d40c184fe01dc6bf8077193608043a0807705fe309c7f880c119d9185e377903085ff03bc7cc807785fe01dc30b8df08fcb3fac0b146179c26325c30b8c21006e038c0ff82971e861c2c3ae826b05023d3a30bce13192e09441408dd480ef0bfc03b87410c2e400c4918e3f192200dc0c081a701da0d8c0398f430e163fac3f28ce51efa34c408487a31cf6058271fc27f018231647be80ed2021248e4918c912056306271ecca70bba32ba491c27f1ee22f6a30bc2ff20060bfc03b82011922368c8158c19006e0edc0738f430e261d7c71e8d31062a40bc016801b0232045c14183351b9e1b3c35f82271c5a1aac2dc85c70b4e388c491844d0d06185a71ec0371e8635f63858d459e2e3ea23a0cd731d0637b217fc0771c7e0bfc6f88d7d1c2630847318dab01d2069c14b81ff06c635147a1870b1e161d7439f8f1b04d60b7c35c830902121d026a2c0f5006a00f46a28e3c9faf051c7e7ceb10e093916195807899b312ac26f42ff9c7e01dc17f8ded1aee306466c8ce51efa34c40d781091c5a3df469880eb201d38ee1958f8e99b335dc1b18e631b4640f43858feb0fcb1904399c2d9067d0bfe07a903503fe0a3c71f807706c638ec076873317e2391466080511efa342c3d182ff014e125c6c2803d1e861c2c3ae834104d51cce07a8e3b206a01dc7e78ff119b2014c07a81ff051e023c05180a7092e3f5c1af835d0e1616d4785822b05f60e6c147870b01da019404581a70f42126c3f289230d22199c06f87330182072465a504185be0d0281fd0130e1540ee1e78410a07300c4209501f889e3e427d6c1090f4d39160ff828f207a09f47d64e3b80ee080471d8d5e9c7f407c6f88e13052e012407780831d26094421d84551c7a39146ea8e3f0b7a011c2ee83c71e361d4c0538709090a0fba80fc04901de407c6f6829101063a4c128843b08aa388c7168dcf1c4e07ec2ee83c71fb640de3ad878f084940d67418d72a0671e84780501fa03e01c47e75031856a19fa816c02d044d40a628381309f333e64024808304ae029c26585b51247248c15e8982a04b0e8c1ad83a09f9f01dc74182011f9e068403b8e8304023cec7e750218ac2406e0a38f8102c53f3e07a8fcea0330bec18a8f7717cd3f067e083989f9f07fc1478fcf04d609f419e82f28b6b18cc2d385b5044d3f3e07681a703fe0194147808b0ec21d8c79b8f491e261d3c7bc822b1e360bec7e78be102fe041c32081d902c6075c19b8561074a0e6c61d86ef187e176461e4fcf851e1d847a48f1b0092020c128845504fa379c2ee8de29f57066c0f642019f9e3eac07f8200a02f3d0c01b8c9aa02707fc785875d201b08ac13582fb066e0e62100cfcf040201dc806827f01d6326c7be901198ca06bc0848caf201f113c7fa500d9f9e0804741827f18b2403417d873f1dda1c4c81e500d80ee09fc7e78c9b201306fc1db81ed06ba0e6c19a90078d761b52800c1a11fff01440514fcf9fe23f3a7fac32b1f213fc60d08f3a9ed705847b5826a9f9f3fc4100827d1d0607fc1478fcf19953fc610080771cc601c412e4fe99d5a089a7eec4b91fb30f3c21c4fd781d640f47a1803d19ed33660ff828f04fa33647e7d03d1f5b1c2c3ae8f4f04d508067d6902504013f0e377839e9f5b3eb45fd8daf04a209f46cb4fad80ee3eb47ca4e3b837e0edc71d4fc1856a1bc272bce570bba393a7dfc651187d3eb603b8e791f593ece36286f09f5b095c0cf871e9f5709fc63d4fa9835e04240a34fa3856a3e8625c80de9f3b06847aa4f9986be3d527cace63184d3e4e75881469f1b06bc0a34f878dde0ad41d04f778e7e1ce43964f0f9e2e1cb2741ce831b3a01dc80c8c0d201e3c3c6fc4f739e8a3d0a7a8c1a702fe00e40394f0f9e1e337c7be8d2500a203b43998f43007a380c79fc0f51a893cee0288f2b81ea028a794c1091e863c7e3858f170f4d3c3e03080ed034e0a3c045817f020e00e47a1870b0e1a1c447f587a11dde1d3c0b1813103b213ac77cc5610a893ba679081469d073a0c8074ee587aa0f4c3554ebb9e863bd43964e839bf201dc731c3b701e206fc71dc19f03d91dce36285770de11d067a1832b8e16053678b814680ef01dc3b9814d1afa384c71d81ff05320cec101c2fb1d0507760c18ec4829b01dc3b982031aee0774648814d1c3e40b460c803701ce0cac77687131cc50cae0d8829105f608ac00781fb1b9e0cac3a04e6380ea113c7164741806e039c7a1870b1fd63d3c0b0432b82fa060c1958ce4829b387c1918d3105f6039c14881b10212053477b8c188c971d5c7588144829b0a440a6432b821a))) (q (q (ReplayFast.packedGroup 6 0xdcc494859f8d8a15dc37a41598216030403b815901e603f42cf8ca30502377c1268e488e3f01d437dcf75013d167e702829703fe0cec20e826a89db31fc0c08d9687c7383464d415d837a05720eecc6503ba32d21e6c1cb02a905761e081ec82b3042c060829703fe022c03280770e3e050c65281b11c0a329c65180371e861c2c3868f0b0eba3cf4777873f1e3609ac17d815902ba159404f86fb19ea167c09884ed07c60f342ee8e64994f06c4702829703fe3c6467a80391e723d0a652c0770182042c38f829703fe022c0328e0b083a09ac19d8ca3006e3d0c385870d0e223c2c3d08f3d1dde1d3c39f8f1b09360bec20f8cf50aca36d40c0809f03b212142c684e30d1e399c2ec8e64883f3fac20f441d852e022c03287611e6e3d147a48f791e863e4478d849b007a00dc21d841d0ba632947ec8ca69c1701dc060810b0e3e382c7248e0b0286403414b81ff1f1e3ce63858f0b0eba1cfc78d826b0d720cf418444ef852e07fc0458065020e00e40bf8f430e161c447f586fb0e9e058c0ec84ef1e71382e14b81ff0116019419d8e0b04d605f43b08f371ed23d147a48f791f1e3d0c7c88f1b093600f421d841d0ba637847ec8de2883f041c0c186fb02c6027c098859f083e13bc1f183cc9f2f07fc7cb82fb19361594706c1dd19d91c7e14b81ff1c1a350419d8e0b04d605f43b08f451f1e3d0c68e80370e3d383614b8e0d1dee0c0472481091c7640361268dde8e3f3da4632410b818201dc085871f02c93fde33786f09b1f129c3478d8e8e3f040438f4e75876a0e6238fc29703fe1c7c73a8fed97ce309c7ccc1c9076a3df477f8be1066e09ac3b18f130c822fec1ae81ec9ceb309c73a8bdb050209346034f7f876a06fc780cfc51d4939d61da8109035e0a9c14b81ff01163c047b5833705a640641cc81cd187639d4253868f187d3c061da8cad035e0a9c0df8ea502fa3be40df808f054e126c06f801701451c7e7f6871e9aa73c5c7804d4f8b4e172238fc71f1aa6353a77fc1c9054e0ed418a83989aa71c7c6a990349cab19643184d5380d2023c6a981a70366400c6e04d5380d20724153808f01be126c1d88ef89a9f40d40478f8300d20a9c14b81ff011601946568e551a263bfc6a78f350e4e1c947a48f7f0eca1d3c39f826b03ae0bec19b83a507360b4c36f86830d1e19446a94d4f839a353c06d82a7094e3e646a94e5584a6023c7c18069054e0a5c0458daf1dfe036c0e68e551cea129c72c8f998d1e0b4c1c48f989dff0a5c045806501be126c77c83a51dfd3e0e0d381af1a251c7e38f8f8320693ebe1ae839e9f070ee40cf8ea69df30a5c0ff808b00ca3cd43938f491efe403238fc71f02fa410c752c1bf07720a9c14b81ff035e04247b5833707320bec7bb471f8e3e2fc67aa8c9a821701dc0808077021605960b28bf08ac301943d5873b1dda1cfa0b2c2531afd042e060829703fe022c03280770ac23a947028f831fda30b45fd833b19d23ebc135810b03b21d8c79b8f131ef23be40b24fed8502093c1298dd89f0706045fd824f0502365a752c29703fe30347528c2d067607747c1826b17c22f9c3b0900f0ac93a961409015052e07fc19d8ce904d6040c3b08f490f6238fc8174c0d812e0a5c0ff817d030630d46168769067609ac3b087631e421ddc3a28c0d1d4a2f9a61ad02b052e07fc19d826b0ec21d8c7a487770f623a9c1e08c0d19d91ec61298fed0e7d1586060829703fe022c03280770f623fdc7029047185a2f6c5fd833b1f06023c7d7826b17ce07643b18f3700d63c4c7bc81650936158461d81cb0a3e037c61a82a9094a30fa823c077206a030403b902b00920a5c0ff833b04d61d847a48253208b020c78d84551cad410e1298d3c9fef1ec4060829703fe01dc7fb8c2d17b60cec6748f8304d6041c5f3876317c206f43bb819b181a07b27fbc7b101820a5c0ff8ff719460cec6748f8304d6040c6328761205e403e7a48e3e9fef1ec4060807704a6403c0cd8fad9c9207fc674810719d91ec603b87b11f5a3fdc81ac253193540ae1298e488f631ec40be80c1052e07fc0458065201e30b45ed833b0362023c13587611e6e3c847bc874509362f9c7f1c06b1fc5403e060829703fe01dc7aa8ca3067609ac3b08f210e8a31941df8ea69c1b06c40d78d408f6305f406080770f6238347d6ccad17b5383670282a9052e07fc04580651fee328c65890270676012c1358f371ef212946538455010538160d881a71b6932b60be8f5501462fec028817f17c11ec603b82a901b20a5c0ff808b00ca38140f985930f6230b461f8c3b067606c42538f4c8f6301dc15480d903e6164c7538f55194632c46568c65094e1ec2702c3c119363d546134dc9890a027a060c0771bda03046e48c869c0716642e14dc9850237241268df89c030a6c79a4d9d81ba137a692c53f02cd337e2c981f2981b0e941e0874705f615947f640c180ee03cc04780c1181a35cc6f68e031b3a03a47028e0b1c020a9c692803b0072372466f81a11ed1349607481a700c202247a1870b1e8a3c5c7068fad1a493ffe0e683989c1b01ac0e480df09363cd414d815f1c193ce60308ef90f41382e705870b1e86000c0028ce89c170cec14c8feb0eba4044007826a9c0b03cc0be817f1ffe337a701cdf9201e023c0608c0d1bda35cc03b8e030336) (ReplayFast.packedGroup 6 0xcec083803904d61d847a28f490e020f1403c8f1b0876106c2e982031b79042e0398165015602bc0608077021633b408380391c9207fc032833b04d61d847a28f490e0201e478d83c50876106c2e982031c9d042e070810b083b067c0ae410b815e02ac0858107007210746a080ad1cca107c02a8e5d089a391220fc19f01c2028a20ec1ff00ca0cec13587611e8a3c847a4870100f21d1478d83c50876106c2e98d47040712ac21c410b99ea042c65a416580ee059403980e1018201dc101841d083e15845ed80e517f6309c7be8f7f17cd1586129856101c20ee40df819d03d913be278850c883f10747ce8c2701c20ed47be8be709de042415383b503fe02b405780e1203232b47b58337083d13be0df8faa883b07fc05780e1083a13bc3b48bdb01ca2fec7528fec89df094c2778561993603946d744ef84a60a9c05880af01c20ee40df84ef1d4e093c7d786df06ba3a841cc868305f61cfc3ad877b0ca2158465882811bd1158632c86650fce3812277c1bf077203847e28ea51a79107620e8be11f2a13bc61380e1015e02b47ca8bfb020e07fc7b58337054e0ed47cc8be70ac20bec20fc39b0dbe3ba405880af01c21eb416986830d1e3efa20ec0e10e06094c04782a7083a381402482a7014e13041d882d2883b02ac05880ad015e03841278dd9204634f415381ff02123ddc7b58ced05f60cdc021841d0f5a0ec41cd82d30dbe1a0c34786511cb110760ff80651e921c0478d83c50ba63a5472b420380e6030403b841d0406107c606876317b603945fd47638096094c3d8441f840610740608073016202b4057807717e22fec0ff8c2d067609ac3b187550ec23d2420f810d0e7e3c6c17d815501b2036c0e58c3b187a174c2ec8c3f0d1e19fc36f858f0ad92fc602882531c921ec60ff80af067609ac3b08f49015e03848224203883a01dc0608073015e03845f88203184e02bc12787b119460a046ef47b183fe0cec13587611e921ec461ac73f05f61592101c1ff015e094c616841f0676080c2b24bf18242066c61a8bf1184d303665180e51b691076060807700e6038420e8fad018207fc03b807301c210741298c2d1d8a2f825f8c15d04a6107e0ff8c2d17ce0cec3a28f6704d5107620f9023083e309c0be8c0d083a3a9c1d28f551f2e328a20ecbf10839107e20f825309df2f840bf8bfa883f05f40ae8253083b30b45f3810b86023dda039c07702161074039841f1c3113b633286f0883f35dc20f8ce51efa34c408481af049a38ec6e7441f9aee00e47a1870b1fd613b4648818309de107c69844ef820e0ed415381c9062a3bfc1d083370c8205846d181b301fa38ac2bb81f489db00e47a1870b1fd635dc20f8d311cc63bfc6d183370c81107e01c8f430e163c5c0838f8c80e7042c70c810b0182107403b8d771c3e01cc64880371e861c443a7870d1dde3cf40d8806501120a7438587a11e163ed4698824d1b9e07ec2768fdb05f6107c672810d0aca05546d181cb030207642c78e2a80e7387c0398d7689db07ec7c78ef3045501ce079808f053a06c47da8d3100d60224032824d1b9e38b40fd803b1f1e1c2c78587a11fb6126c2ec8e2f0552037c0de8da30d1e0b4c1d280731ea205f47708ce4883b042c03b8c1902b3094c70c410b818201dc0858159083a329420e8d7f01e60a9c14b83b5049a35b47c784ed0e16069480944ed854e0a5c04580651f1e1c2c16987a12026363c0e68d8a883b10740d981a7034a0a9c14b81ff18fe13b47c18c7b1b8200dc7a1870b1e161d7439f8f1b04d60bec19b83a30dde37142ef851f1b7913b663f84ef083a06941538297077213b263fc4ef083a31fc6c2808f0366069c7c18dc100d6400a63fc1a7034a0a9c14b8f8f0e16404c1dc8dae89df10740d282a7052e0ed4809870b1f1e378c7c8441d89de31fc20e8363056e326c6d783a91be131fe277841d054e0a5c1dc81bf09db404c3859016883b07fc14b841d04d60cdc15383b51dfe329c126829719ee022c0328c7f0e161c443d090130e9e07346cb84ed1a3a34046f24cf780760a046328f2918f531fe7c78f43006e31fa653ceff076a0a9c14b81bf20260e64126870b05f63e3c7bb8d1c89df329c14b8cf70e1607fc3ae826b066e1c443a78f0b0e7e0bec67f8daf1bce13bc6764de7854e03cc02880a302fa075c1d28de70731381603581c901bd33fe67b870b1e161cfc17d82971e3607fc3ae826b066e3c5c07982a7076a3bfc16983991bce33fc08384ef028e344a6f3c1a11dc134060ec8109204133fe67f85d90d1e340267bcf8f1e863e4401a803d0072378c0798dd91ed2029c0d0849719ed378e126844f1bcd329e1538297077206fc81f8f8f194e361673c8dd8994f3e3c0df83b901e6023c1538ef91f22126c06f806f049a378c2238de687e7164c0fa41598216056403b80c107e6329663982811ada09346bf43f39b060fcc0d58d5f194a1c2c7c78f431ada00e47b4819b1981329614b81ff1e161d7439f837104d50fce6c18ca51abe35fc14b81ff07e6329c38587111e161d743a7873f1f3e09aa653cf8f049a35b21f9c0f302fa3da46b68f8f0e1a02a40518709090a014402a8cc11b0a363401d85bd089a04b41f94ca59afe0f040798d83052e07fc7da8d0b037a05740fa819b198200e47a1870b1e161d7439f826b06ca)) (q (ReplayFast.packedGroup 6 0xdbc04c81811dfa127c2c84d6982fa023c0488f9d10fa358427888ad1db235a463650218cae1a4265eccc7197a060462850198932132420a501785ae0bd2633cc670f893f7e3648fde98cf0d7c63350158942194c6e8c7650e4d319e1de8c669ad3027444747d18f9e35843e84c6798ce1f0265dc2ff100632de1108f4e98cf009c00c8137012a023c0498029012231d41348d69196e32ec3f382ff044e1f741108c669ad33e7c681c15b0fa132ee13f8281030a35641268d54996f023c0488c4504fe0a0465d824d196d31be63782811a0635a2637cc6118d20c046374c95850209f464a4c7d98fa09fc6e84cc58b36170265cc095012215cc2ac4c75812632e463a81810306331263accb9011e024c626817f18e922b645688049c3f118c30e4d61812a02446b047cf8f8204b43e74ded84d2118c6f68e1e9b9f09a42318dce9bdb34c41808dec9c4709a42318e22a01f0d7c4044d65811e024c0488c671ac609fc6b24d6189e6156a681cd610602340a806c0cd004e05526bcc2690689355e134815b1af132e60478093012231ac6ab81851971401645983731045303624e8c0ca00316943554fed85be3e0a456c15b11593f1604a809109f216042ae4fbf812a024c72a4fbb89d6151a7d7c5330ff63eb60ad83409f5710241134f9f812a02447fd48a7912e14cc4534f9d913a14cc45c4f998abe0dcc76a4f978aee16527cac5430b2e1a727c6c055014d3b7e3228ede9f0709a419f4f7f842608543554f7d893a0f2c2148fbb08d93dde08084e29eeb12841e585df08513dae2ef84269ed333942414f67811a127c3d04f63853a06e479a4f5d838a0d540ba4f5181fa3d360df80de9e7303f40e080de9e530a8c383404d809a020a78cc60d0c122ca2782c6030c0e17fc5904f01885600ca77dc06b1df53bfe2cd85c28ed31da42104efb80de14b2779c4b90de1348e6a58d4d0bb2348a186c769084d0c16182869706193b862f682409d8b06bc08481609b93038c01b8c270b26137c0be8dc89d4f01148144ea581260ab406f4ea18c5e3ae2733c0eb1e8539962258e638a0e14e272cc44b0a0e396403a4e5d820a04246224e599eba04c272bc0631df5393e08281831c9b06bc774874302c1392602d80329c7f16bc36586aa9c7712942eb8422883312c420c4e2f838a0d5415683989c570d5438c4e2781e6029a710c2690c7638822b3c5670c8e1b8a706c5990b81382e19986dc82831b0436b413b8282006c09d4de98c761b926f3c4010b913796279850c88330f5c21c440f881e007c20c4de381ea029a6efc3d10821376616b82f29b8b13cc2874dc389e6144a1a1c36706850a1e043808b050d370620485129b7b1b342974daf8d9a0c9a6c7c2cd0d21363627885109b17100c28a4d8585ae0da41844d838d4a172c2e4805b07a610426bfc4f10a1d35b620485ce9a83169c3164d3d8112022c6534d1d88ea1552689c5a90b91340620185c899ff16ac01945498ac6152267bc6930b7d33d62d585a9006533b6279855499d305bc672c4f90aad337e046808b0c41332e33380de83cf079c0f180de850f0af41434cb5856a19ea658c12d031532b62d385ca994f0b641a24ca5840e09d2651c1d50311326e25684db01bd31fe2cd862298f713ac2a54c73855a0d547b14c658d8a1be261fc0650f1a3cc47768f3500163f6a61dc08d09421e8261ac055014930b619d837a984f03fc66f4c0d8796111c3d84bfb838203fc7e847af80c61ebc759814486eb0a4c1d3837497e300f4075844d00e92f9e2d6862c97c30a4c1d387270ef20dd25edc03d08821ec621187699f8e01d23b1c04901491d86154868f095e19ea2bfc57f0e4313e42aa4703838604540ba47018d8a1bca2f4c6ab1d5a00cc2d482268ac306d41808144883f13e42b88554883b043c0dd818f02e90f8e1ae80a2877338fc0aa41658bc617a4355415985521a3c169410b8d8e1bc2060c08b05323c1203bc08b05320cec7a6407380ee030403980e1015e042c0ac8c1901d2038c6d18c911e3235dc0b28dcf049a38620b2cce50072023c0fd8165054e06fc3d48e271c5a0c8622385dd00f207767798fda82cb07ec70f815d1a62107470c415d86021d1439c822a82b301dc0ac810b80e602b405780e1018201dc0b280e901c6042c6af8c73200a023c01c815d054e0ee40df87a9202636243858079088e36320aecd83029a342c20e8d7e829b0c04082864b0e7d042e039816501c603a405780e1018201dc0858c7b029a05746518c9b037e0ee47be8f0118c905760ff833b04d61d847908f490e8a30d4632414d98b2041c0a68ca3037e0ee4153803920261c2c03c844f195d05360ff833b19d209ac0be87611e421d140ee815d07c5042e085807301c24002085c07302ca030403b810b01d202b40578321199636bc01c810703fe370c20f817d1ed60cdc77f8d13029a1c2c3958079026210ec22684470a0636e46de8055092e40ea20fc2a7076a370c20f80791c8a1c2c68981c92025107e047844d088e36e46de87210f510c867318ced054e06fc04787a9015e0ee4809870b007201e421d81070e5607fc056856102fa3a947b581311a7a0cdc7278503073211041908319083e39322b0c1bf077203840f6441f80aa125c20dcee50821042e039816501d203040ff80ab015e01940858db51996) (q (ReplayFast.packedGroup 6 0x192e32582309bbf034c0628dd183ea0d7c0f74d7b86d23b3a6bcc2b704b135d60d18d6f86ba3b726b4c06f00da197c2fc4d6788c6122a6b2c06f00da16942fb4d298c5218ac2f8437583560dd2683cef50295341614887588dfb1bf47ed4d03878e10f42104cbb83f6327e14f8fda991b0124077808298f73abc21c4c6f897210e2630c5ad0c692efe1e8847a9727041c0c1816297231b1c37945518aa23b7254cc54102cd23660dc82a11f4d235627d83dd0d55233e00e8136919b154c74f48cb852e08c2464c1b50289213e6e8864e906b103402b85ce86831acc356859f0ee615dc15a83410ffe20d44278a1715320e5c4638535151d20d635686b30b3e1dcc2bb87ff071e293c15a88350726231c29a8a34918f3bec74043418b3e1dcc15a85770d62232c46688c9118e2efc337834111aa27fa1a0c59f0d6223341a08b9106c61a5c7d648cd8b3e1dcc465834106c61a5c3348b93119a3eb450248cd8b3e1dcc15a86730cd22334467857711ab079c2ca48cb8b3e0d8c45ec6971f0522e607f85948683167c1b185770d2e33940ab8340916712d431283dd08f91ffe2bb87730b3e35fc7cb87ff0aca0c6427885250a1a3a6c2f186aa915f2394456c12d129d22ae47d85ff11f1229e32f88a58d861bc2450c4f1113b1b3435548978b3616fa447c6c7070a1bd2446c4f90aaa106429748898c1217062e088378d261b4a414c1bf1d49208e2d285c89033172c2e4805b1bbd123e04e848e90171b3429248058ac615123fec6390fa3167430e47bd87ee101c019454786d20eaa22fcc091bea11046fb43459bd637e430d8dfe83bb10cc2fb409b83ba01d2039c0730f89026670d8c9d04fe38d2039cc670dba02641af809b00e6319c06880cf019a024c4048345099e235422f88b11ac232e42a183a311b219f43fe88d088bf0d7c40482df02b6117c6bc88d088bf025400c80930052024417f88c10c6613242d688831196180411382211add0d1604a808f0126024444a809d068a09a446882ff08be151c458445f9182225406780cd011e00ac00c8d611972228420b83a311b20fac1b98c9e868b023c0498c8c813301cc04c8c6701360b7c22f83451ac222c48078895011e024404e854782b631b21a2cd61116203440618095011e00640498029068a234417f8631118212641ff84e506be1a3c404822702b608846b2434584d23584458834502b6403a22fc0730132026c16f88a108be151c3de87d111a209a42328f8311b20d8c3fa88cb0d861bcc31b861f0b2e166c46080d10186379c27247f58d72167434e47d1812a024c31985970b5a1a7435c88ca8f7b01cc04c845f117a22842658531110518f63618eda8a8f025404884e909d6156c458446585be0dcc7c1445f80e6026404d80d10186138c23288d1112a117c1348289013a403a232c8951142033c0668095011e00ac00c809305fe3efc46084170746236431883eb06e61a3c70e8c9f04fe38e222fc073112a228404d80cf019a0254047802b0032024c22f88d105fe3efc46084170746236431883eb06e61a3c64a8e1c88bf319c1348d8f011e024c347845f0506323222fc0931c1d0dc62cc869c86df1a94297412b812a02442ac4125834e37c204dc073106e026663386dc80e7319c806809506de0d7c03987f510520dc404c841f1045026640f87bd011e0214049809102b613ac63d85470132206404e845f18d631840c5818904ca04ac0928fcf0f55026624f815b0f7a023c04280930122133c41a8543106209a42328c6b1a0a0d1404c809b036e1a6417182e10c3e1bfc31e8f7886e33584411815b012a023c00c8093012235d46368269050220c42da8d6680e74034633835f00e60dc440287d11ec9201604780930122056c16f8d7518da341c13f82811af6359c1a08301048635c23ffc4f10aee1fee36285288ff31824369437185be3d3c17a8cb704320484401850f0d4a172a039c36f18ce0d7c1b8807304d20b7c04780270032024c1a28c8d030604e4671407386de0254049807311720bfc65b88b680e71f9c1b78c6706be0dc42a182df0d6602540478093012218c431986370d4a165c2ad888900e60274636865902b6401437288b28a87025404982ff011e00ac00c901886e30254047802b0032024c3ff87fb06e21fe42a1880505fe40623fec3731c41150e16f8f8306c60dcc2cf880a86e30b7c1b8880504d23e0c1b18373101632e43fe84eb1d1a3a1c2af86370ded0dc604a8093197501ce16f808f012201cc44788ad06e101ce35980cf012a023c049802901220bfc31985970b5a09040398889013a1a746368543112e22bc455860911170fac2df488991121a74275888a86df0dbc1af87c086df1f0c299817d0b1a319c80682df06de22346378d03114e056c7d78f5f06c622744524d03812a02447e284f9114a3e642ae4c6f85be35846378d03068131be6b08d03201a319c299888d06de0dcc1b187f3113b0b7c1a285b9201a033c04780190052024436286f30cd209041138c6e911b0dbc16f86b3111a35843f382df04d2166c7c183450c3e0d8c0ad86370e024012446c09501222274134859b068a1a740ad84e90ab6225a1b7c58d012a023c0428093012214dc1b78d6905fe226c43b8d6109e222ac76c815b111a0dc604e8c6c86df0b7c1348f831aea34a46468e1906e2) (ReplayFast.packedGroup 6 0x2f662278ca8918b06dc7b347bf80de01ac2278d4a8bf3028c03785f88f570af41d643e38b263bea1e0c06f024210ec0128017078217e420884130a1e1a9412685ca87830f0406a80c505a6133c6ef43e1892e17e2011c0a3077601bc0118dad0f5636a41f0806f018a005c05387bf1b7d0f86037806b1a2204140368d9b007210ec02f8025002e31e404380e3118a0f8c38d809f090a09346ca8f8f03f61c3437f8eef07c204c46db850308210f8e0378c7901c60f8a462c06f18f2038c0358d1100da366c0be8c71118a36cc0da8cfc918b00840378f5d1b420a041268d948f570eec037806b00463444082806d1b36028c010903d0e163c5c2b08db30f5605f44628c7918e23d7413f8da0918b0eec05180231ce61eaa3dfc44d092e36da3d5c06f00d63444082806d1b3640f43868eef1e7a03ac01c843b0262140c3d58db7089a36fa3d5c06f004a005c2088485092e027c63c43af8a0604c20a6c1a30f7d008e21d80d701aa034c062806f00da01ac011814d0352069c0d581ad1a76342469f8d4917d60ebc1a58553073e351c37785731a9a139413986311a5e186c6b48d2311890f8e01c8f72829b0f8c21d80d7018a053426f848501460eec074803900de01ac7a1870b0e1a3c5c79e837b17b2318a1f1c0d7018a10ec0a684df01460eec074803900de035403580170046125c2498f430e161c3478b83e304e61eac6a18bd9820a1e9a3d5c03900de01b4035805f089a381c6a58e6f1c5204143d5414d81460eec0748039029a3dcc3a6414d8b1a028c1dd80e901a601bc036806b004207640be81851ce632146388c6302ea0d2c1a88ca1029a323a051c06900de0eec0518c248f570f243d5437b830a0dea3d5c08b03fe1bfa1bdc0e5013d028e7d385310f56028c034806f00d6034c0108fab0fa62fbc296857102ed028e034806f00d62f94082806d1816035c06a80d300420ef477c81470e6a1cec79b87791dda028c5f781751d8a0cdc1a88c2b182e0a74180837b03fe09ac11886df0c8a18642e986811871028e034806f00d62f9400b80c517f2028c5ec4bf99c9e0cdc1b047ab88763e9c2818025002e01bc0348507185e1044242853100d62f9408280d5004605f47d68bd9007e1eac0c98bef035e0d740a382730e6a305c79e809f01ce30123d5c06900de2f645fc80e50f553eb621d8025002e125c2084fab80d201bc5fc817f0f7d3e9e0908d7f0f993c6e01f818302613bf639787429d8b034c0108ec49df301a4037806b17ca034c01081b5035e30ac5f78ec583260d2c0ba47ab80d201bc0358be5035204140368c0b01aa034c02f8ec503b21d343a58f211e121eac2b082fb18560ebc1cc8337069619045f74ec580de01a40c28bd91ce7031400b8ebe9cd3121c04f4201807e03941004c1f8d4a144a602c281183e09346024e3980de01b436485f69be30c043d147838e521e0c2b44c4183f608aa61ec2691cf530de037806b0d4a1a7c2974c0f86ba05da1ddc3bb0abe3bea5fec0eb05222fce3d08e570e16000c7a14be9877a16522fcc44b089e39a21ddc5f9088a0eea5eec1ff0eb12f4611082f88e8b0a5c78d43bb8bf201bc72885f9089e112c5ef87450b2601bc0358dbf1a9639a407481a907762fa47308bd117ba15cc7488e6e97d301ac0378d4b035203a40368cfd1c0d2f76036806f1c0e035406983af07323e1c1a48e731c52128430d8ef8877701ac0378d4b035203a40368e0701aa031417d87a31c822f741dd82d297bb01bc0358d4b00da381c3478e73053e3bda3a2c06f089e39c22fccbdf0bf23bec71c843b01ae0314037806d00d230f42708bdd0886302c6f88bd90e8a1a3c2fa8c390bb21f7a3a2c06900de164c5fc8021002e1a447d3874517de065c09b474581ca01a4037806b17ca06a40368c0b01aa034c0c081d90e9a1d2c7908f090e8a3b1461583371f852f765f480691be22f725f4c06d00d2303c0378069186e10ec06280d709c2021c2c9806b00d2017c5f48bfd035203945f9868f18820a7c25285df1df92fce034859317fa03943488c2317e609fc60d4bf381aa008c139827506a218a45f94efd9cae3eb400884289be3005c6f14c3d987a01bc0348c33185e112461b4c3380d210f42218c32987b17e461e801700463eac6f84c3d8bf22f7c7d384cf01aa031461e82d300de01a47d74c3d80da01a46bc4bf380da01ac034844317d2303c5fe8c3d17e60a440d4808d093a3bf27d7cc230886307a45dc27f05062ffa44cce391d5222ec29a889897c71a5c17a4bdf9c721f4a2fccbe300d201bc2fc8bde97c711145f14f1f9e3e3e3a5f1c06908862f8a7d6c78b1e623ac479a8009028d3e9e010801706be04da7cec5a50b953e66352869f0a551c5e044871699fb0a747da45f9889e33f22fac5f90d3e17d27bcc0d3018a07d2728c44f088a39426aec00d085108060c2820098e331c46ae818318f131c60c2817f18e137062788dc09db71abc3714ed988ea18b271ccea90a6e1fb271ac1fb1a0935a63618d689adf0d9c76a44678796119a5f5c0d3004235bc0bb4bd181aa034c1d783a0979f2f3c5e8818317d52f3e0c2817f179d388611085c48403027c10081308f63004c00287b087df0fbc384870c9c3b16642df4e198e161e1421043318d820cc436b4bdb878e2f6a707c363065937c601080170279))))) (q (q (q (ReplayFast.packedGroup 6 0x2b727e6c4cf025a3b4c7018ba49ec33b4c5da4b438a66133c4b44adf825a2d0c5e88adf025a116c80b8a6b14da42bc19c8a6495bf04b45e88f6106b63b4c56f4f6185ca116c658c12d05f20bd434c862304c20a0413e8cb10752055c1b183589c07424c0c34b45899e2d125a1c12d1686352e17c82f50d361a5c28485bd0da52d0e24684cf16852d160968533202e29625a1c53312c92cfe354835893b30b3c7e649d18d9210cc29246b98d723d824d8c2211c05123624690871a9512361ae848d13a227744d890b113a926c622d89d9215e275c8438eeb0c6e17d41148d8f047626c45a1899693a312344e88b3f013a116c24549d1a162123422d908713a242bc2e28b3b167a088477582f30c6e0b5c2fa823b14752d0e16b8ec293a32d0c2e2c09d091512361ae9087168a12344e885c5216227d22e2c22107d6171450389fd8b86166419c89fc8b8b17142ff906113f912368588b45210e116c1ae848c96a308846ec448d96a212344fd90af20c227ca5a8c9cf04422f442838efe891b0fac63f848d0502351a5a2d0b1168a04b485a8b4b97a22d2a5a2d0b116892d3e10c8f9c968b2d140968b4f013a32c40ab855707b6423a5a7c45b16a242bc5e88b4f06722d225a2cb45216b02748498cb0968b04b45a282f90a6a088426a8aeca16714cc5cf4b5197a22d425a2c12d0a660be41108b44a1632f2484750af8b3a191430e50ad8c6e363a855c3eb214d36fe3658dbe9ee73dcc13a50a9813a0a22853c09d0919429602980a4a1470b5c84a50a18c6e0adc348509f847617da84ec2190ba1426e0968f52a1331b2c297831d0be9425e1ee85b6a12b08641794ccd979211f2661ccc3199a060462f509382ae3392848c50102e6155a847c4a908f9418627c9060a11b0e3c845c6c70de93d4e7a98508a1130b9471f508787ae12c423e49af936a0fa44d74b61948a0da45b050858d8a1aaa841cf6505ea0b5c509508183aa259283fc15b138141f604a8e7f0a1a143c1e88133006541ee25484829cc3025401981371cc141e64b290778a6e24ca7f2c0950a1a143c1e88fe4a0eb18243058b30a0e70cbc191441d883a1652440c023110121560118854a0e3133406f5065804a4192837c6c920db14943528bf8a0d71adc1b486e4a0d31acc3695067847617d2832c0d70905418e1ee8482a0c31b24292505f8d9217ea82ec6bf0a49416e36185fa97930f745e44f7385463dca82cc5330a6a2c5a82bc5330a6a2c6282ac6a50d3e1492829c3630dc941462008822a09f0f7c2e4504d838604540bb504b8432173a5e4c3d10b912e565e4903d17292f8e5f186d2a09316642fe85bea08f40f4586504583aa164235ec6bd0be1410e31d8645165140fe09688eca07b13ac402503580660bb4815c4fd0d5540a627e81511b79408e2198d4a9a47348c597501981aa00ca679c4010b9d33be096901699d733ac67986e119dd403e34c82f4a00b06ec06f4faf84320be27d6c607172d3eae09682f89f4f14c42998b229f0f14c42998b309f0310cc2fa4871804621c20c3c1d5030d3dce15786909ed70834155827a9ec71aec37a4f5d821e04fa0f9c1bb03e53d4e34d82f4818306c40604077836201da619c4b5186532562ff8bde98fb325463e4f5180ca3d8a78dc0e903b11ebe0db87ae985b0a64616415d853a05723a0c08f0e813c660838f1a953306cc54c4efb894a3daa77cc5ff1e313b861538f509c9b042472647b981da1ee23dbc4a10f6d1ed624e87b48f6706e43d94c2b838e30aa1f1c1c707c50dee01f837a8fff1b143ff4ec58bfa3832739c2b31dc139c60e68f86984f07046134551838e154229ec2ab0a7939be043808b0511399e23f847d09e639861e885129ca334f44234e418bbe1bf2714c4bb055e037a703c59d0c45377e11082889b9305bc63c4dbf85ca0c926dbc6bd1d9536ce1bf86f29b5b0e145c847238e46000400687689b531a9c2fb4da181d61bf26cdc3c70849365607a80a88f6312d415786290cf51bf63d886fc9a9b12ec0e686ef0b15232e0ff88ca9a971b1427c85810a4935262c08ce4954318243018aa09a8f0fac77f4d4387d6123a69fc8df11ba14d44754d3b8c1618143078bae9a5f348c59686391665348e31f863b164d34462d285f09a1317f43058609165532865918f051639154608e85508e8301a40778740993f1ce40a5476381de1d8a63cc4f30aad318e3558ee5187316c40194c338c523da2617c57503cd139e10684e682170e7c0858398985712cc2a9858a984b04547a94c178b6611cc3164c0b8072399a602c10d062205525fcc6c90be119e610282408cef19dc06e867897d73e040b34bdf8d621b4a5ecc2d70d3923162ef8c9e9133064405247bf824236322b0c1211afd0f8e2a98176877706a43df414d85f638ba011c023088a0eec0118121029a0f8c6bf8898829b01bc035852d17be15c4619856117d604840348bcf02991efe0768e568bf335fc2084561802e3cfa1f0c1a9078304140a340a3836e051a02fc35b02e9008e051806f1ca2008c05183bb00de0f0402f844f1c81017e2fc80230776028c02f806f002e0f846f1405f8f7e041407581210876035c06980c500de01b402f8bd917f2113c7038e6f052240f4385870d1e2e3cf42b08e61076e37244628e7097f3009400b8bef89223a445f2cdc50821) (ReplayFast.packedGroup 6 0x1c92855c4b308f9427e2af8edaa133169483d4235846a17da844c207196141ee2198bf8a0df1b2c0ee50658b4a0772830c01d0062104282ec04f04b1411e2318488a07b08942e84ce98b0233a2807c5330a6a24c2800c53716c93f3635986b114952db65b6853716093ebe76d856312953d8e5308531146d3d8616b86b3060d3bc62b28e9c95872b0c29b8aaa9cc3291c29a8a2e9c7f25b449d853112ad380e06180d109c91f2601187c89b931abc35986b114e536fe2ce86390c3d33fe278908499af0bac176803299ab41ec24c4cb1854609d22e6c2250b99328e0988ef103b1318e09082f4986f0f4423e4bd18c763b6a5dbc2eb0b561aaa5cac6cb047616942f94b8388c642ba5bfc1211f5d280615e8a0096d716942e64a0183aa0eb2360c6c10c12183c58f46c1976618345974347868e1b045004b5f8442158417c4ad78812172255cc6c918c528262d585c8940341941ae84a9090600c4017801f07b639824fac6cb0b621aaa4f1c08304bd2786017801f026d275604e8ca2900f16ac11185ca900b102428647d18d921aaa3afc2350b62085a360c3472122372435ec4f30a1a371402c81368c3b0f7c09085128a931b2c63144818242143a1a5c4f300b6015c289434786961f44240834706962dc435e82210952120c1ed83dd0a92187235ec481068e2dc45c08ab90d7a2e0c453908d0ebd1af635786d30c1a132c57f461d9bb229321a7c36907510d1e1a587d106b62ae41a7835d09020d2c75c845b0952120c1ee83470d7a18dc775880713a90d1e254848307b60f742a4845b0c3a18dc36086bb068e3d8a360ceeb16ee2b145b78a4906d23b7a30ec4a91402132c22d89f516ee2dfc58282210c0233122a4c2e50d821aaa1a7c35b06961f442a484810696229c4f1861d0c6e0d3a30ec4a9140115261a587d106962b5c240834b08b627842cd8549159e42bc563861d0c6e0d2c75c906e8a93166c75c845b14122d7c5c48b6b0ac642bc3118eeb16fa098431b8549100a35ec0ab84e914a242645c7c2e506b1282675c845b14123bac5abc63720dd282664a895093c312044a74347868e1aaa240c34b09023ae44f0848307b61b142924a01a0ca025437b83910726134c06f49e388fe278636284ec90031d943c6448186962b5c1a588010902116c4f0835d13d640f44f149e186ba2822400c48106961f4456b845b14020d7440089e713f640f44f04b4b80b610525a2c6450d6a1b8a5a1c23b1b7d2b7e34b82f289030d2c3e8848095af12a4267847e890305f456b845b069604b45a184810d9e12a4241847f006200bc00f83d1044e04fc26784cb15be088466a83e9208e2c5a56fcf6120c1120622d8481176a42ac5ca8b57099e2e92240c12d0902133c5e88ade890304b422d84811696405c8558a6705ca1b3446a4b4397a22eda56fc53317312b5e1a587d115ae2ae41a58adf099e04b45e88eb908b62d0c254848307ba42bc5a28637201e18725a2c4cb0d7a2e5c2988b1c96872e7481e8b8e95bf2b5c55c834b15be04b40be8eb908b63bac2608483006200bc00f83db027e089c5a184cb04423bfc17b8cd707d20b5416b85d7147238fc5964b438442331256fceb9177a12a424183db20b92b5e1a5812d1572352c3e8845b0952133c5a2848321660f6c85790890a662e5a55cc34b140312a423f47d1979241ea3afcb7116f2293435c8b808c931d7c3c6434f88b60d3a246c1710726155c35086f4869f3bac3e88b6e86970d3c3628d4906961bd21a7c649069e02542469091099621c4238888d0922172435286a70d3e08942f4488d8ba2172c2058cfe8c9312342678648900f22b480b8ed3149119261a7848d08b619244038339111a27d68578b6f0442331477f84cb08922bf2446cb71044237647698a4c900f12341a7864912a6201c5ba8221198a3bfc22484cb1605201e35786d30996201c29b892c900f2d8c3068af88c932e0c5bb8221198a3bfc265844916090d3e24684cf0c920d3c2469091099622321a7c48d0c920d74265834f1572201c29a89a38a6626fa403d09108e2025422d8a07100e42bc50085a51f3a172410c840b1bb200cc4d182eb13e92ae64f8853113950d3e24684cf069d2abe365832893f3165c10c85ca869f1234265835b08b627e45578ab9069e2b5c56c90af06722b521a7c48d0c920d6c26589f9155e2b7c096909108e2025427c86bf19ca0d3c35585ab186e00cc2058faf0ba12b7e2988ab695732b6c2988ab8955f04b424689f90c92132c22d8adf155e405c672834f19623b4c52e4aafa02e2abc5304adf825a380a557c2e513e9223676984f90d7e33940b88155111a0d3c80049f9891a132c1ad89f913fb14cc29a8aae93f31234265845b20b232c41a78ce493eb13e440586cd200210624e2c5a5136b1b2c84f49af8d9a4002471c0d903d919264718adf091a19244da89af06ba27124d7c35d136a08841ad84cb135e3bfa4dac35d136919264718adf091a19244fa8ce9138b281c11089fd07d2132c4e249f586ba27d2324c8e315be1234324835d1003088477f83e909962372324cce913f227ec4008ed313360b5c35b83690a8e41ac18482f5075219243238105077526d61ad89b491c72b7c24684cf06ba14cc4714adf891a2b7c5a18fcd025a4184849c2211f55418680b8a669f9b04b47e68bd106b6)) (q (ReplayFast.packedGroup 6 0x455c167801709be10341fe82c7059a034406b80db1e7e0e7c40a80d707fa10340688f3f1d5e1b340a88daf04920cb242ac6a70d3e0c9a40ac5ab044608cc10b480f802e203c409c5c90d4a1432407d14522ba089400b835d0486088c10c82cd2076455c15b83fd0b8e45c4099850b033a065c75782ef0b2a3334355855f0ab614841cd880f122e45244c3480f901e00cc42a80231af62052407c8131af63d3c407481390b2218c409885b1bda20f28b8cd7f002d45768a28223044a0b3c00b915d0b921a942d4851302663abc26f515da28a08648b78223044a0b3c00b83fd16da034426f5145858e0b3c16680170ba2172c20685ab048244fe19a808304b540ee00b835d0b4e17242e583fd081a0864111913f0bd220fe0118f4f107d17a66b08b6c802f0d746c19145002e40f441185d10b921a9c34f903b22ba45c434884c70d0244ec06780d5046e0cb40a885e8a2e30d748a28017104640ec892515d86be08648b88691224e131c34082b322370cd45e0503b802e172434f86a70ba20d7416682c70486093488d80170b9216a4411903d207604f40868c2ea077005c2e48d83207a208c2e882190b5245c416780a70d3e40ec10185930a4940ee0d19147185f080c7cc4ab99e121c3200bcec122d6457455c903b1d36360c00b85931015005e00b915d06ba451455c84c70d2240ec340805501b23b0461781a2a2bb2ae400b84c70d220d748a28ec11b063a4c1af833504ba097c10282b30b8e0bbc340910f8bd61aaa617cedd0ae2456a00bc01715723b041ae82cf22ea3e348b58c2e802f005c0128410985f0b1c166910f03c60e7c61785cb0d4e1a7c20d801922b930be1128243049a104401583cf185e3d8a8bac2cf1f1a0b1c55c8ec122ee0894208802b004a45ac887915d898e079a887c5951fce068a55cc35d228a2ae481d910f2249448e11b8680a21f2ae41ae82cf1f1a443a81dcf9d0b4a08ec8b982252075443e1678d83221e089488f9122a21f0b3c1668ec11b06172c353869f0836016426f9175221d2ae67608d8306ba45ec8be8219044a088c8b7841105de00ac55c917b06ba45f42e3881922ba44928becf9d0b96169c892517ba2ee08648b851798aaa156c2bf81c701bd45de16682c71f3a172c353869f0b56106c120804f066a096a8bad11f0aaa12a426f51738d9617da8b8cdd914a145be0118dd91029398607d825c94a33984528516d8d4e1a7c88d511183763b72887c0db2222443a8b5c059027945a61748edca2cf031406b84dea1831b34860516584d2329a0c9c57122c6064c2ca51638ae233928b0c27d0751457e1fe84f50a25450632b862ea27f44d489f913d040e4502815c6c92055457689a8caca25b0254896515b9b0642c42aa51599e7e2272884c16d2211455e1518276913b13e444e515585460aa43175145a28a32b28a9c2a304e5432606390c8a24b44948938690a2a3449c892514f99320a0c6eb514d80b617228a5c20704f145261348284a28f070c08a8154a28b169c40c9134a287071476e512d87a200ca54ad12d150e14d454a512d8a6644b28a0c0dd04e544fe2d3862f0c66196c89ecbc908f544c61ed847a9cc3398429b91309ef70a6419d8f7aa2770ad43405139896e10e26c2c6b71b0944de1b383aaa26b169c6a08633040e4482797c0d901ba10e479751338a0205b489990ab0ab544ce2aa855708fa05b4757416982d2155a898ca2b145e14cc51b5125a24a1a4288bc6cb1e7e1aaa513d117144d44be16c8f82a25b14dc541512b8652046435551298d9a40aa890c6330cba09ca79fc2e72241015602a8f3ea24f03240658680a24b12bc26f51238d9a10441e78524a2430ba4019511f895a137a88ec92d17fb14cc4984a7f80ca2ff2513ca7f06e6289a88dc325065207241cf4b898d9a13f417486aa96db39fc01981330a1d2c6e5c48b1b16d91cde6a6858b03961cda88ccf4f15353d8e4058ad98d9a1aa41924a519ec62942561c533141d27f64fe8ab7159a14c456c49fd93fa2b0a5c4cb39171214c45d44b1b8a6a14cc58d472380ce1c8a53cca7906e6287a88bc36906ce286288ac1531b79444e08881130d55444606580db03e9443e76e81a2a21b07d40d1510b822e14aa03bc1ff00ed442628085568a5f15e40a9852e9113088444451078d9217ca882c52b079a1492881c6af0d6629da880c0c9018e0e825e0c25d009a095a300c601178143fe2198458a1fb0e3c31e50fb8c6e1dca87cc577114d43de1bf859ea1e70fac87950f58722199c37950f387d22ba2878c4d1097e037a877c4f118c70b5c63150ed8242405a7bdc1071ef5318e631850ea1d710d42f850e98d921aac61cc5af187108d62d88234a1cf0fe428950e58442438e17c82f302421a648698512a1c30d8c1d5442d8d9608ec2d7842d0bed437e5a88a76a1bb10dc2fd4d79860e0ea41148d78a1b71acc3fc46898c121a2286cc65f114e400c3484689998a1a2413e90cea1af157c37350d58866419a869c3df0b8543461b48a66a19f166c30f442f8b0e10bc2965071897a41c27d0c06f1f41351e1108d46a19b14a429584b70b15432e028813ca193036c26f50c7855e1c02862c6c30de5430e259847ea18313ec35550bf9dde1e1a85ec2bd0d1542ee3de85c8a17318ec83550b7857a1a2285ac21907be1742859c2bb0572) (q (ReplayFast.packedGroup 6 0x7721cfc7d30fae332c4b58931073e183c19c896c873f0e7c3e987d719961a344b5439f92820e7c3e987d7199625ac15e891d0d863b2c4b6860f1262413c811895a873f1f4c3eb8ccb12d60af448e86c323d624c4765896d23d21b0c197838504760e7c19251ed8b4a1f5c3e985c91f3a278c20383f7043214043558cd71e9e242a827c5a5209e122422d846312d219a46a051eb8fa61f5c665843b09b947a683488f69ffb3ff40194881897622028f3c6c50b121bd28f2c6c30cd217ca8f1c4f92261478630489f2a3bf158c76d4ca3820a06a465140ef809203ba8eec0531bc52d662788d7f0a1a01645ac51db8b36222a8eacd7f00b214328a0c63b0c3d356e2d6914098db47546ad8c6c8227043c0898556a3b3195c5f351d781260abc41851d5830a31b2634c18502fe31a28e9c29d045d3cb67968d9a9d1f177414e8e8ea3a318a413a4e41894a39021f7c03d0792121c1f791cf81c601d28e6c6770cf612ec37a51cb855e09ea8e4c32f238f08ec12b51c58bf61bd2664c609112d32fe19783c298ef315c6648181197d31b663b817f18d9356e0c18d5a91830884460489b8442226a8e1d113026d47060848162a37f3dfc13951bd89662efa8ddc3d5082534ce7bf87189a3f34e4699827d1a3d46e606380db09c130de2548c36a36f016c01983fd232946d6784874aa367171c8ca51b1989e46be62491ad84fa31328d5c031005e0bbc7724f6d83523db40a251a9851e0b0a74bc1cb1d2d469e0258b58a34b012c09e51a381ee07d25d7cb9716de14cc5d751a18bb232ec3ad87990c25467e61f8423125300343acc0130eb123b6494896f03aa23b2400c8010c9d4636031806506153f3e185918d00c63f3a8cec4750ab5466e2b98556a3330acc33c4fe180b63f84113519789e2100c286519580b6089a8c9c23901bd46462af8554a31f16bc21a85f687bb1a942ab855b07ba42aa8c6c307061606d40a35189896611ea6edc6a90d4614a23cec56902c63c243ce4db78b5a17ca4f7ce7f0a1927b6254865b0c5926ce1c183c2866726cc8c7918913da0ccc4f7839d231a18244f48f9d13cd0cce6db83330dae27a434f85cb13ce08842fe8ddaa3131b7c8c7912713ce08848c45127859a3e7434885cb0ba212bc2d38681224e0acc12c804f08ae020a8c7c21923114636301839ca31713f4295518986b63d3c4d4518780b644b28c2c5810e4136861488da09e4706ec04880ff1e45460e1e480470e093e960308fa4957300e4083817f01d2058c55c8074a30306dc1e0517f8946340a8bec0fb00d207347e8517b81260aac06f5177893a0f2c2105175820e069c0b1471f8896121c38f421584ee09cc10a862c9e37163c0d68f1aa2e304541f1516f8926365272cc0391cb145b60db8144a2cf03d42548493014a007c23d515d8b4e18ba8abc6590d21451632c862ea27f03ac03a511b8e2201d2870c62908f941f609682f49c733e6471c505985be0d94183503b8806208a616c1b118591d060e68740a02b023480a4be183562f82809c29720253a262ef8e8911893ce63ab87111e8600147ed4f2f899e195c23e482f905e3e5a6b2c6c30cea1bca665d0d90c79278e2e488070f7920c607f8f5a905f20bc4f1899e905f1b142bb86f50de20ad4418882f095e079a4f1c6c50aee1bd40df89e302fa03fc0f649e38d8a15dc4f186f498f719946654b67a1c2167a4f1c6c5105e20c40f585fb0af612bc378488185523ce22fdc389070e037a2e6c57101a90e7e17482e70d9635942d2842d0f7a173479f40d5a0b22bfc29b8b6681a718bc29e85fa8143005c26780170fe6201c1ae835f014210242f485d10b92086435286a70d3e144c0998871006601ac06980d5073e0c9c8b74871811e025424c40a1814221c480788808143005c1af87f3100e278c41185c90b52080c63d80a09d5f024404a855a98f71a7c3528f9f0a4a3e64019855f02a240ea050c01713c6208c2e485a90b4e0d7c3f98cd50142201c2e485a90b4e3354047803304061a7c35285d11e5e41548928f990cf2446c0a78fd293c7005c1af87f3100e0fec63d8eaf0b4a171c4f1907d221244e4892c1511f3141f634f86a5224a31ea4f1c33520fa032416389e2a24b3cbc83e910d82a214ac89c8528a0fb0cd4120913f059e095a81dc9fd163635ec52850198d9608ec194c15106513abe2e5821906ba3aba193c327048a0cb27fecf3f22513abe71f8ded9e9e2a5263dc03322d6024404780c3019a44324c3c091012a03347fe812a922f1aa46d7483f85661a4240ac6a10d46047a3f9c40b207903be07780a68bd316a41fe85c881af17442e585a90821005e00b87f3002e203c06b8807102a1a4426385e90b921a942d485a70a261a0409980cf203117a640a80d7098e1a4400b880f100e0ff42f48681019e03545b645e9802e0ff4407881501ae131c348835d100e169c89085cb227a17a410c883e902b005c40780d706ba201c89286910b4e44848b3907c901f103481e40d7802e035c3f9c5a509e21b246bf86ab02420b5417a47e38fae14dc3e540d786ba40ec8ab880f01ae085e2d5822304660b9c10b40d786ba0b34163880f102a005c06b840d07fa40ec8b881330a1631ec0ce85950abe1f8c019806b0d9a14aa3f1c7f30fce2d143f148158ba21724121824d22d9035e407835d2076) (ReplayFast.packedGroup 6 0x17b444d84191176160c5e9c4cb1d3d22ee44d84b90bda0acc8f386810c321064754843b018e1a0c34784cb08aa3a6c74f91e302d22fd47398679003a00b40fc813f014a22ec0e185569177097c5fa8169034a0cd41d28c03115e2f4c6038c0b11762f52605c0eb18161c2c3898f170ede0f0416182931a552f4e5e98c7d00720a6403c870b0eba3c5c13583c11a3e30441b98c1391562402608d03f12b1301e6e58e150b7a3842601cc0319c231341418cce980733448d84c018a461aaa5ffc15317ef3cfc6d74bf582a62fb63668528920b0cec135489b834a17b415984b90d06479c340861905fe18cc35286a70d3e0f641088439048210ec75482fb02a636bc1938249065e092c74d85290abe07040e38359120a2fb444d8d97180e00f45fb489b808e226c60c827d1841226e5fa8da3113636d46af8d511b552fd607480750e163c5c7c28d3704fa34c25f6cde118622ffc6dc4905920a2fb45fa8bff1b3e09f46d34bff807603a403a870b1e2e3e1469a827d1a592fd66e98dcd1bba346c6a88d6a97db00f45f68bf517ee364c6aa889b01d63aea5fbc0e900ea1c2c3898f170ede3e1468b87b91a312fd66e58d911a2a358c0768eba97db00f45f68bf501d201d438587131e2e1dbc7c28d270f7234aa5facc131b492fb60fe8bed1136304413e8d5897db03a413e8f9117fe1c2c2de8f17029634e2482cbf7120a2fb4609827d18452fb613e8c1c920b30045fa8bed18060e9c19d8904982716f45ff4c11811a018c084872d1d62460a5ffc977121a247c6b7897897ef306c5ff8c1517ee304c60885bd074e247a63ac3c71c75319e02d841696cf016409f4789853e1e2254dc493210d284632b8db693f3088452c49c586ce0da4508489b9a1e09f468648638a0e10f449648618b7a2bea42dca5315360d945674859a2aa212e32e8690908703e40278082907b2064207481f844632b23fbc4f10fa11fae7ce824104b11f9e1ef8d8c8fbb08ec12e47c5813a04b40c647c1a43a1a9475745098fee218c42d8859107a09a404a808f0126024404e8c9118d6118c0ad884a802f142400b808f01221f040d1812106ba3d943e247c1804e006491545098032009c09e8509002e023c04881a30f9e489c3ee8d4b11360be2284c0170032009c09e9215011e02440d187cf0fce1f043f58c75242a0344067808f0122186c66182f50d360b6416b82f904323e742e8868107be1424421921f103d1fae04a808f0122409c66047c7881221c200bc017039e21843f587ab0f8d218643081e9138a27e400c8027026e005c91387cf1b161fac30787ca93f30064013886103d204dc63383bf011e31440498ce304fe339a4e2c0170fd6489c30487dc90f71abc3724861819a030c6e8485f8866271200bc0cd018637447cf81cf244e03340618093099e005c4fc81ed10f60adc5b3835d075a217c42c85ff10c2356c04a8093075a216c42f883d10c608846e74b67803200a4113487b802e00640148227019a030c4fc81ed033a033406189f903da005c8d184d504be489c367833504b208ec43d87dc93f30d6c03982cd0032005c014822701861354041832f04bd005e0138019002e07a409b835b00e627e41669215099e0344067802b0032135434886810bf2208a4fcc593111d005e26780cd018607b400b835d242a3e7c0e7923116ce216c41e886308c609a47a789f90c4548c65b38858802f033406181ed099e489c36784d5002d21ee913860d0bfe21ea917c26910a148b61ef84ee930f03444c34cd1850209fc668522b826e35fa897c3850b3d380e89788d098ef09a47034c61812a024c6304c719c0610044384bd798e231da5e9d22b17a609f45eb522b84fe0a046005229a146172a913cea90fe1489606780cd00e60e626d4c6a31b51468e00c80c3010603340478091034613548d1522384fa313a910cc490b7a315290fc09301220e3c5c7521d812a024c31941818302076290dc35b00e5486611d85f70d4e0c92633c35b18cd168636185ad0b41485e018802f05dd307e2048c1f1ad94856049809505fd484e2c08fb285bb0b7409182f491b723d409688daa42317fc4be520f820a05223cbc7850f2d483640084269f8f01e47e39176a417124c07a84a909c148260f48594a40f167c3b98f97070e0e24418520584520962901c33313e126fe57c812d137d48067e38078986b125c61a51ff836a0f028fec12d13912e7663d877289db161c2764b7596ea3e9c5ce51f98a6a47e28fdcb131f4e2bea8fcc53716c547de29a860d129d47d62ba88c6a3e725c48f8c60312e947be1108976a3db14cc4b351eb8a6625aa5becb75170a17f45be4d7985ae1adc1b48dd9043235e28f4c6670d21413e3018609175d40e6301860916dd3f3e5b985ff16f53b2e163823704b9332e331883097f3198c348495b8d960cb2498c5ad0c5d24762d686690c5d049e803812712d90f6e1b283a883bb0f6c2a78482824f049c4b281dd111225aa3ebc2210b811f562d685a3886619a45fc45a18cd217c21cfc01d207107763e987d71995049e09385a50b9210244a68f9d04324144807896d1da604be6ec88f6824f07742d28ea912da0e7c36188f71a02253409389690cd217c45f391ed1d3d049e16b86b30faa0bd40978505024e1a7421985a10b4617dc1148fce83bb16941cf86c30476)))) (q (q (ReplayFast.packedGroup 6 0x36c06380b11b96317c6e78c5b0946127c62b8c5907ae1e2421d844d0832315424890c91e5e13823c4cdcb18be02c46e78c5b0946315c48287889b9f357c62581a5039607346218cfd18a5372e05880bf1abe312c0d284a718b6072c0e68db5982a314a692c0bf1abe312c2ee84a3045e316c0e581cd18860c046294c3384f6120c19b8d24920b3c5c3ae80b11abe312c0d28c3318a6241462d81cb19fa310a619c1bf039207146238c431cba1e9a482c0b1017e357c62581a501b6157c24f8c5907ae30540e18c451ed230cc30c8c4d03fe24126afcda51abe369e07680eb188e03dc5e64d5f9b4e069406c8c51049609145e68c5d189201846e58db50e26316c3b78dcf18a60a4c7b38c591abe310c0de8c47074e09f46108c4d18be08348e84d5f98a2092c6e78c5d1b6a316c6d38f171abe311c0dd8e5d0145373e6d38f171b9b06940e481c5188639740a34da78e16372c6d34c21852a30826e5cc5d1b4a03ac80f4db980f211342238c551d36315a6cbc1bd0376365c6214db79986314a6dac1cb039a07046218d5f188d36ae3aa878a9b4f31045e64da59b3e313a6afcd9f1abd365e3968c449abf369462f8bcd01d2314c0d280db01b2313c14983a7181a0bec6cb8f270dbe1de43b7837505860cdc341853d0cfe31342f6833b18ae46c46228d5f038e316a606cbcd01d2301c624803b04fa313410685db045a09d462b85d30c52303462c4da5979a03a46298d9f189e1a143dc876b180e3d146d1cf8f1891367e1248c509b2f03a41d38fef06f1357e07481a5088e128c39182930486313a610c6850585248e037801701be3a9414682b1054e31346258c4f03fe357c7ed875b0ef6248c30d8c2118b1364e2eb84472402109a6c8c101189d1da622380bf015e0a341e58d910ba619e4624803b0ed136460578c0d007632ea6b5c2930542313c62f8101095e3eda324cc55078e192207bc0f71883092c62840f79ad6312c62e801701ee01a47498c55089212bc6208c57078e36446268829055e314c5fd8fe318b6310c25183011d1d36466258c5d1882315c2ee8e9318aa11247968744988311546204d8b983a24c2620cc4b1ad6310462680f7009a31246288253244535ae7498c5d1896317c62a8d8b089230746b54d8b98ba1a146734d6b989248848d04d638876113421c83cf18a9310625c80f700d2024c41482af18a6037c7f1829d0376310c62283010e5a1cec7768c411a61357e00b85dd0bb2315c7d18c5e9a0b0cec0b34231836a018c180864b1e6a3c747a4800f0461192e004800b0c9524c613e8c488c8f022c0ff8d0486730ce456145cd98be129425384a118ae316c62c893108663ae46bf85710b020ce458d86470b9a2cc45d285311701356608092229aab0ed47384d51889e03ac3c44d4b8876038407d8d399f222f3269bce7518a132ee6288245189117e630c827a84a303ec2fc8c570956094465d8d358bb23172128c0690eae3ac40a58147060239746288c53012209440e28ea51892037c62682a7244532ee65d8d31983a3122693c0110026051c39c8fda8bf3349c14f85df094a34b47ba8ae10852316462a83c50922013c2fc4d2d8f161e347588eed028e34ae0078fda9a4f10ec22a845718ae31541e384a515c23a243c5800f1f25347e19b817d02e9346e04582991e6934661488297189e3ef46264d179dca392268ac5dd18b9343e00d8eb49a1b0a4c6294ce7989e338e1298c5099c30abc25a862908fa00c413a4cd1862e3142324c5d718aa488421f8e3b0c92184a667c5d70c363df20eec4b303b9330e1898c5097bb022c5ee4cc1989a38bc6224cbd8bbe12947988f490846004c4624c9198aa30de2488c3698fb01a407d8c6d9fe230c600b8c5c8c2b154c75c43a186c61a142ec80170522248c32684a70dbe316c0e68615000a07fc62682ad22fa2f346118075045e1c4c17d876f1e960e8230ac6850bb20a447ed875b0f323b5430a4c239e161e263858f908137176404d8788984312c403786850bb20a447528c4d0e8a1d6c785827d0ef61c2c624864f0c32421c2488c5517e22f3460ec25118a1306e6218c198a3e316a04dc0010016026a60acfb51885302e1cc8c50980f09146284c03888631725ffc6ef20490e660d28bff188e40bc08a8c45036606c462d8c53076e40240649101073215dc1ae81f097ff069c8a38c4497a7231462b4ae5802e1a1462782a70f512b862ef83c7094a10a256dc4ed01bd2b4e16780fb04bd2b0e71f83d9a23a403c0b4c537129903360b48ea9019905a60b485ed056612e420c843900620f641208633072e1a02066c1690bda0acc25c80cd072e1a0456186a509f22f4c3194ac382d207345fa80cc954b13c4294442b95a614cc56240cd885617b474a806d018e03340b484b9154a17ec19a85ed05661a3c44d4aa5897217b41598e73042205a40e281cd0d0218cc2658a7d99ca3a7a53dcc6d197929e65368ae106ca2a9245dc8bb14460dcc53e48bb86d20d9c509451d8a2e147476b489b8cf2097a0b4c89b02d20acc2f6889b07ae106425c91e70d0218945ff88ba944f289c4e2ca7906ce27141b48ac294f329e42998a2106e629ea567cacf15b614cc5724bff819a01b42e585c9080e19e41228bfe82d317b420c8f7109e23a7c6f28dc50b0610140898169026d2f5607481d69177) (ReplayFast.packedGroup 6 0x126c081802d097212ec25a8c5718b631642a08a99079617e203bc2971896019408a8c45011202ec081802d036234946ac82c31e2601dc24d84b9097612d43948c5718b631643ca854115320f2c19d8d6b08d901de1618f131a4a356408a8c45052e312c08c8117005a01dc2e9816518ae0c0c17e8c4c860706c405d8103005e07fc19d8bdd0e8a059c24e87530a7e316479b84830c3209aa17ec2750c4e1f4203bc0270042001406f82c31e2634946ac8115188a06c414b8c4b0232045c081802f005a352c291807718b2365c13a8eab189a14fc6824077805e34942918d59022a31140d882971896045c08c80270042001406f8d4b05861ddc7898103005a01dc13a8681189a1b7c374833b185a1aac0b3830305fa3e5203bc0650c321484355862700ed148e6928d59022a311404480bb03620a5c6258065005e045c08c80270042001406f8d4b0e521e541618f13020600b462d8dab18b2150454c833b189a09d431386190d5611b41e5852318ad36ae6228d971b47155c2414d9780ca1864314807780ee31326a5cd4b18b6128c24f8c5718b231f663e8c009a97147c62b8d4b093a31626a5cda309a622cc29086aa8edb147c62b42c3805e045c08c8d250e22045462281b1011202ec14b8c4b00ca356439280270042001424d80df1b2e316c3b68757005a03fc7e98c47189e0e9c16186831a96315c24e8c591b46174c3a291d11899368e33d867f0c4a1ba43554d978946315c6a5c1651a9631ba6acc021004e00140708f5a9a4b0454622829718960084013800518be349407080df095612b42548c5718b631642a08d589ad7186413a8c4c9ab33dd46d587b29a4b317c08a8c4503620a5c6258065011202ec6928d0d0e4a3cd43aa8f311ab2315c2ef87598eb210a26acc115188a00bc0108027000a147c62d87b30a7e150462c820320e23a7a692c6c90ba6317c08a8c4503620a5c6258119022e02ec01686ab0b5a09d46268bdd1a1b045c08a84a7094a316c75e8c56852f334414b4ccf8bae317214bc119022e00b4120829718ae302e2f385ef0d550a5e08c8117005a09041a48c5f0ba60454622829718822f342528103005a12a42568c5918b631741e58541088e108c6678787189a3c243c98a990bf311b419b85f8852f0084013800501be0a5c07d8bcc852f009c010800501be038408c8117005a090408a8c4501760d2462f84a50ba6022462e844718163cca05dc02d051a0a5c6928c5f1ad6090405d8c43022e04641a440bb8176040c0a38027051a00840028d0d1a4a317c01682971ad6090433580df18ba356462b80af1d621c4407d8bcd088e3e426b5c2971b3e313c1498db69ab3343414b8d5918b235ac6928c5e9ad700b473986251711349669282969ab30a5c6ac8db705d23434150829918be313431391289abf008401380fb1fa9356622d8d0d052e0a3401682411ce62f9a686c2971a1a317c692c2951b4934362578297051a0084013802d000a037c686827b189a356465d4d0d804e0a34010800501be0a5c017801b005a335c27e8349048219ec34082cf071e343462743498bca443a14bcc4b053a0a5c6298c4d0692312c14e8c53052e313401687189a330a7c62f8005095e3462671c6eb0c4e1aaa64fc6f10d3e18b263ec4b50c4a3da23bac1b907320c5462943798dbe311c0d482fb01c2030c627800518a20c4c6298d6b074e0de43ba8f45048a368a3c4c2a91eb5110e0748074829703ec256814b18ae03dc6238069000a317400b844301be338c62780ed0f1231f415982af18a6312c62681ab074e17743a287571e921d3c3b581df2352163434184e48f13313c03480fb000a1e248bd8247848e46ba3c4cc5d18ae317c2eb85f51269052e0a5801f0c2303ec041414b896e01a400291390296312c62e801701f6464a128c301193e474a0a5c0f7188e12dc28f8c43035244e42e98069000a03ec1288c5f18fa317462980170602037c0a582af0e763134226ceed1195094607b8c47188606a41284005889a313c0028ce31799113662e8005179a03dc6238d5f1896069414880ed089a10ec22a845718ae31542ee83c7233e40dc692444d818e11348dc8d5f189631740028bcd01b23a4c041804d2442174400e801f1892184413e8c4d04ea1264314862b18be441c3428bac8c23174c2ee8610889b00145e68c5d183a113474992210ba224ca308ce9518ad11363418005179a3a4c62e92211abe312c62481fb056e095c0028bcd01ee311c076829118ba031c62a8931087e313462b8083003a007c74a85d31fb61d6c7a487990ed618443dc82c30d9e314c1d28719071a0cd20aeceb10f4d001662e8d5f189611340748c47037a06ec0df8c43188a314c1808d9702ba1cec75880051dda1c446dc85d323a51d8634784e4889b1e246af8c4b034a113462b85dd088e467c14e8c531b9a3bd47c8444d889a316404687891abe312c6e78c5b089e3e443858f451e2e3d446e68c52889b357c6258789034a113421d845118aa00f44828c5f1b6a0a5c1488c4d189e18a421987609b6b357c6258065034a3c540448c45038607146da4905853e026a226c3d71abe312c6e780db01b2106475b85d3120a315401e844d00ea1c2c7858745189a372c75c8f6909f205c46e9cf7f04f5372e2d686290be5241620c8491210e35fc2d6883c8f13)) (q (ReplayFast.packedGroup 6 0x310c031832b048e0b0c62584b9188a06bc05d808918ba17b462f82390bde179c2e9811905f600bc00d8021004e00b40028ae5206a12da291c2470586312c11c8021004e00140708fd4896f0e8c36f86f10ca612dc3bd80df01c21ca225cc11b023a302a161c4b9179a091c2e9811905f6019462183010a46314c62880ad035206bc6238c45076e38bc62687451e161c2c1614523804e019462181190602314c05d82470ba60cac29180050aba1ea4627455d80ca310c25c8bcd048e174c05d81031b4e3e4c79c4523854e0ab46278c4d1b4e2f7225cc11900ca310c2918005048e0cac0328c4301ee311c0d48d5f0ba60a9c11c82ad189e312c6268da70c8d0cae1958bcd0232019462184b90a47314c18085219882312a25cc32b179a126c1238021004e001407d80df1d4a0ad42e6432b865602c4161432b817a0194621810306550a5e0328c430042009c00284b8848f01946218103005e12ac21c8455179a0a5c05e80b1028e3bd41234297805e12ac21c8455179a114462a803d00ca10ec6218103052e316c0db8e44852f12ac08c8065188600840138005052e313c25cd0030202314c7db830118950a5e01784ab087211545e68c5d00ca310c0108027000a369c14b81a9036a311c62980ff1fe2248c62f4297805e12ac21c843b00ca310c05d8103028e395c75880012235052605d822d189a022c7d2411980360a5c08c86111799046608c8c4f1b4e052475887110587407c62e429788760524758871108aa2f3408c8c4f1b4e3e42123c45118ba3e2462a414980ca310c081814882330194621810302320aa415282a70546317c6258c53189a31742ec88c904571ce44654119804e00143d440c19b3e312a03bc3010455019605d8103005e045408b8119188a022403b82970182317c15482b5055e0acc6278c53189a312c6d3833b00ca091c62b851f18b631f462c8a99093e3c1a123c0770182317c1598c4b055e31340ff80bb048e34547ed424780ee030462f82b31896019408a8c45056a314c1578c4d067607fc1548c4f1b4e0a5c06e80890176040c01787531e923cdc7848f3504d6059c24e8619048d030603b80c1189e0a8c1528c4d18960b0c3a984b90ba61d1225cc2c30ea601dc0608c4f054a312c1518c4d03fe2f4c03b80c1189e0a946258115188a0a9c62982a3189a0cec08b83590c6e3af46328c5b18ba1b842ec8aa88587045462280770182313c1538c530546313419d82a5189607fc14b80dd0176040c0178f371e1209ac0b386190c36091e29f848318b103060608c570586312c1238bcd00c2045462280771b4e0a5c06e8089017600bc11c8d0d08723cd421d846b9e8a3e42060c2c31896091c5e68061022a311403b82b118a60aac6268da7052e032404480bb02060014252872701821dbc0be846b074a0e9c0f68c4688d7369c6108c5c848f01dc1618c4b0556091a161cda7052e045462280890586316c253846b179a34d46d38e351a6111ae14b82fd0607113c62e42fd920a3172161cd0d00ca369c14b8077022a311404480bb0e4e1dbc77682c318a60bf45e680f7188e1ee43428c5c85fb0a5c0328115188a022405d8f350a3e315c2228cbc85870ab462681ff118a1db214bc0770192045462280bb0042009c05681b3034e06c462d8c4718a63fc407b82b118be2f34625851f18ae11147204077804e008400282c301be11b417e8c5f1a1a045462281a708d60c0c62c82fd18be009c01080050586037c07082971896019404480bb020600bc01687250e4e3c4c3b2807717ba19546268619186511ae17e8c5f052e34d46254077822a31140d3829718960bf462f86df1a6a0a5c6258065022a311404480bb004e008400282c301be03843928f1308d6315c1818c5900ee314c08c8117020600bc7218bdd05f631341d1833702ce14fc241862b180111ae17e8c5f004e008400282c301be038414b8c4b022a311404480bb0bbe129407f8c47034e30fc3ac430385fa317c0138021000a0b0c06f80e1052e312c08a8c45017612841818c570bbe11aa181c4b90dbe0bf462f84a1004e008400282c301be038414b8c4b00ca04546228089022e02ec75e8c5b03660c0a25cc2fd18be12840138021000a0b0c06f80e100ee314c14b8c4b00ca04546228089022e02ec08184b918ae054475e83a318b60cdc0d98f07153112e617e8c5f052e312c2ef84b885fb001403b8c5305fa054481244b9804e008400282c301be038414b8c4b022a311405d849d08d711ac0d3846d81fe311a235cc03233d0bf60138021000a0b0c06f80e100ee314c14b8c4b00ca045462280890232045c05d802f0dbe1bac37786ab18b606cc17e8c59093e0c0e2a087250eaa15ba17ec6251b450b0e17e82c3189a126c065807718a60a5c6258115188a02ec01384ab02be12b462b8c5f18b6177c0d98bdc85fb0a5c08a81191ab212b4254855d188a12a462c84ad18b615042558c5f0bea312c2558c570bbe2572161c07718a60b0c628831507310b0e2548115188a022405d849b052e312c03287251e261ca43ca82c318be3cd47988103005a316417e827b066e2a6462d84b718ae177c1e58c0308450bf662c849b011202ec03287290f2a3cd47a286191a820bf42a084ad18b50bf624d802f003611b423583cb0792121462b8c55082610ec2298d388587) (q (ReplayFast.packedGroup 6 0x37c3d4907101c203fc627908700ea311c34286190e161c4c3cf876f07421ee4629405d87ae01bc68c8c5d002e114462a8bcd09560034002802300ba313c5f8870b0eba3c2c08c80df20e2136423d9087116618643148c4d03fe1d1439f826b0ba60bec19b867f09f21b148428ead05dd04665e68c5d08a23154002801700de008c6278bf10e163c2c7a28da7056a0abc6298c4d01161cfc1808c430a3e316c7a88bcd0162114462a803d087601d43858f0b017a02fc62e8017001a0014253849f18be316402e8c07189602ec15a82af18a631341dc8c148177001462e801700de129c62f8023189e127c62c80b108a2315401e843b00ea1c443a7870b017a20c48388c47210e163c30c862903be31341d283a72026314a02ec3d700de008c22884ab04b2017415985ed0066037c8388211041e13648f190850cfd008e08087888043311c5e680b1017a02fc011806d0042312c6278c510176314c6aa82fb1ded02ee05880bd00da019667e8c4a804730c4002811905523f4a010c021016202f4006800500da01bc6258c570f4637c424e802305f6314c62c8f911ce21bbc38883a500ca0e8c3a78e5d188a0cdc0ef858d017504666238bcd189e008405880bd0936001406f81191896052462983a704560bec1bc814b0b1a326c7b681df0cfe000c3a685ed1e8a315c222844282970bec62383a7179a008405e849b000a162c0a586cd0a7e13e472e8c451f0a3b5c39a873b1e121de40b38747066e313413d8627113a0c3c628422b979a00846068c5c8297126c002858b1856316424e8c570bda1474120822b0cfd05266238bcd0232312c24d80050042037c37781491a9a052c6158c59093a315c2f6851d048240c4115cdc509b205ae7698ac28297001437780211cba311405d833719860e8a0a4c143093600148788c9b0c2e17b42f58c57093a31648f1852a8233008400287a31be20bec5ff8c52817702f46a6853f17d61e9a032c35f07c5008615982b5189637c4629400d800a009c010802f00ca310c08c8c570586311408d811d001a126c25284a3093a317c62d8c590aa6120c23d86250d561ba474c8c2b188e43c426482b305520ad46258c4f18a6052c6f88bcc801b0b0c6228065188602ec0818021004e00140068c5b0456052462f84b70976037c07f8fe7188e0eec62741498232315c0b58c4b0bbe003462d822b0292019462180bb0042009c19581a917f6311a115c16b1896046462b8065188602ec1158249048e317c2ef823118a60ab462687450eb61e3c7ba8ae118b23a4462a424981ba05ac625800d18b6046462b80651886040c0568da7189e0a5c15482a3028a317c626873b0bbe1132123c16b1896019462180bb02060ad41578c53189a06d41808fc8845705ac625800d18b60b0c6228065188602ec081855318b20234115824718be0ad462981b51f61091e11582c3188a003462d855318b214fc0b58c4b0232315c0328c430176177c1188f7d18a6186c1568c4c845703740068c5b00ca310c08180ad1b4e313c14b82a90546051462f8c4d0e6a1e4c1618c450232315c29f85530f6a31620b5c16b054a313c6d3806518860ac462981b50556313404585e682d7003462d814900ca310c0108027000a2fec2568c4701be06a407d8bcd001a316c1618c450232315c0328c430176040c72b8723011a110462c8c550aa63a420a4c021004e00140708fd0801b05ac625800d1b4e3692006c2c3188a157c0a4800d05f600b40b58c4b0562090408e811b069208ac626808b0bdd08ae4528c72801b05ac62581490562019462181b70232315c1618c45023a046c05d8103005a45b439e878f04563c74045808d001a313462c842906aa174c7b582410c560c7c355422b8232315c6ac8246829305ac625811918ae00840138005029208ac0708da7189e1e24152824798be333c123422b98a608ac08c8c5702060194621814922da1cf43c78f2102d6312c0db82c3188a046c03180bb005a3c7468d800d189a10a415585d31b5e0902115c1490232315c0818065188645b439e878f02d6312c0db80bb049208ac62784211b4e003478e414982d6312c0328c43036e046462b80bb05f6367c6278c511b4e092c122822b179a312401d80750e2a05247d2878f0ba63572115c24b18ba111c5e6416b82d6311c2ae8c4f0232315c2fc8c5f0bbe019462180bb18a208ac0748252845706dc195416b8aba313c08c8c570bf2317c2ef822b00ca310c002816b0a46091c17d83011a6e314a115c0651886040c15182a7189a314c180822b22d905ae2fc8c5f0aba313c1618c4500ca310c081833702d6191c1538c5306022364805916c8c8f157462780fd0232315c2fc8c5f0bbe019462180050a46091c1808c5318a20ed40f645f98aba313c15485f9096f0b0c622802f005a022c0468c4d096e31622fcc55d189e0aa46ac85ef80ca310c0db85e78176040c72b425384a62f322b7c5df065515766d3852380ca310c0db811918ae02ec25ccd15065512de25a862904f605cc241432b987e24a421442c380ca055c40a81192315091e08c8c5700ca310c0818021004e001407080df095a12a462d87af18b104660328c4300c602ec08c82470ba60cac1618c4b0bda317c62e84b9188a02240d785230e4e1dbc3b284b718a6367c627868518420da432944b780ca) (ReplayFast.packedGroup 6 0x1c07080c501860034366806d18b61464222824700ea312401e81fb1d5a345c62a406d8522001c251806d035a11b2036c00701c212e2012c00d000a33440aa4007804a001c62b806f018201b4625829101ee2f346d38061000a12ac04d8c5d002e037c1578c4d011607d479a8bdd1e8a174c5f88e9b18a907d604d800718ae01bc255800518ba005c06f82b503e9026e62e809b18b2023462f800718ae12ac01280c100da312c14880f7179a369c03080050d0a17644918c5303ea405461d8e4306d21d9c61041f598a606d40dc8c1a8137317c012800718ae03040368c4b052203dc5e68da703ea314c0ff841908763174115809b0a3e06e462d41ff8ba601b40038c570182317c0fa8c53004a312c14880f7179a369c1188c430a3e316c0dc8c5d089e026a0fdc00d000a05541888c5083eb001c62b84ab004a00144918c5c804b001c62b806f018201b4625829101ee2f346d38005093600941158c531d4a31340fa81fb18be3a6c62a803d1e861c2c62e8f0b0bb21d120fdc005000e315c03781f5093603040368c4b0522369c07b8bcd004a08ac6298ea50b9907d60fa8c5b018201b462582911b4e03dc5e680250456314c0038c5700de31b20fac0c100da312c1488da701ee2f34012822b18a6001c62b806f000a129c24f8c5f18b20ad47924025800e315c03780f7179a03040368c4b001a00140aa82fb0a36147c62d84a7093e317c62c8c5d18620f5c792844f055e313439f8f0b0e1644fc5f8803518aa3cfc2a48e9a800f009405e8006804b03dc5e680c11b4e01b462582911a2a094462e4007804a01ac0fa849d000e31620fac0c100da312c1488da70971001e07b8bcd000a3c9422280c100da312c14880f7179a369c7208c5f18ba0abc2ee8c4d0e8a1d6c785878f0e161094003913e804b03040368c4b052203dc5e68da71886314401285d303ea317c62e8017088e09442518c5b0042164c0fd8c531fe20edc7bc41fb8602474c3ab8f0b1d621c2c4648003227d07d6060806d18960a446d381f4804b03040368c4b0522369c0128c5f03eb12942b74025988603040368c4b052203dc5e68da7000a31742ee84470fc236847048cfb18b2316c0108025189a308c3a24025a3ae1ec4314802510f2132c855406d80da0aac62680c1180e24c2036c06d000a3c9462c81fb03ea315a0fdc06d000a12ac0fd41f580da00140fa8c5b095a07ee61880de83eb01b462e80c101ee2f34002801701be12bc62f85d7052a38246288775036e310a060c0c1189d052e24884e081833174060814b002e00142ec85dd18be315c1548fa0829703dc5e6814b00d601b403781ff1896315c2238c51049a31240fd803b00ea1c2c3c28f0b1fb602fc213414b8496317c00b80f7179a00141298c4b03ea3ee406f8c4d02961d14785870b1f2203dc2278bcc84a7094c00b80f7179a00340028fb7086e315c11d8243189209ac0aa81fe84a7094c060426b81ee2f34223803b09360c32129c24b18be005c07b8bcd000a0a7c0fa8fb901be31340a587451e161c2c1298c57094a0942129c0f7179a358c07b8d3883eb0a7c00b80f7179a001406e849b03ea09443d48c5684a3111c37e41f581ee2f34006800503fe07d43c68eed1baa0552125c017000a008a07bcce7183a31741288c5f002e01a407d8005049612ac06f8c490a423174342828d01ee311c2ec81fb1fb63d2413e876b189a1ee41568c5284a3317400b806901f600141284249849205d2125c0fb18ba005c03480050496317c128c4af01be0abc6c58c4c8497315c62e8685183a3a4c3244249866e0dd2123c03b01c201d2107c20f06360902117cda708d508ae62181b5182908462d385ce83ff310c00b8da7189e0014038814b0f52315c22380b1015a02bc0ff8c5b1fa601b462585dd1a4e34b421141ff9886005c6d38c4f000a01c40a587a918ae111c05881ff03ea109c03685dd189507fe223878b0f1e3ac438a80a3000601e20a5cbcd1b4e313c15482a50546317c6258c4d0bb21d143ad878f0296315c2238efa8297369c62782a518960aa462f85d9054631343a287570eaa1ddc1538c5303fe003400281550a3e0bec62d86e111b21ecc4af83370a7e052a0ffcc431b4e313c1528c4b054e314c1548c5f0bb202b412841f5800a038400b8da7189e1e2462f87a901be315c2548119079631620a5cedd188904662238e3a80bb317400b845118aa2f34030806f001a00146258d1900ba316408c8c5f0046313c5f8870b1e16052c62981f5188e475c626873f05f60c048178c4283eb369c03081ab0292306460a414b800a317400b806f0046313c6d384ab056a20c406f8c4709b2052462d84330c2d05260d68f668233017462c806f189634645e6845118aa317400b843b09560014250811901be1ea407080ff04ba0bf462381ab0352069c6298c43184a311208ccc5d189617642508bcd007a0014064892318a6046462682a3189e09746d38bf105fa1c2c0da8f0b188608bc17d839882331d14785870b00f101766258bcd08a2315401e8c5d0876001402e8c5f0bb204640648149189e0a8c15382c5189a314c3a287571e161d54385844300ea311c05680b107e607d462d858d0dc215b20a4cc5d189617645e682b717e2096438582191e161d14144411988a2315401e8c5d002e10ec255806f000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38636480e082b304040ac46018b5a4792105c20b236500de01b91ce8bf31b248c745ef82fe45d2276c6c509d917ae27891d482f7070c0bd45e781ea30d22edc1051dd1173627c91788b6f0ba489545af89761cda2bdc01b226515be6b490d88adb0e1c863452f8d9a14ba246c58509190b9e17389f48ad7226c12e455d88a233622a4cb931dfa3c62078c0f11131148e02b8ed0830303940c04521826e04ec02c8de4829712a40a5451d838a3a92273c5531d5512e61578629194910fe21f8c74896f04d40998c3889430f3c788424b914e092c31e449b8da61a4c34b85bf0c3a0bd223fc5ff164d11b631b8b9488d7197c6d6444d846e08ec33d4441897619f2212c43320d9108e11d907287c710cc36484f10a490f566f28c3719d9001e2578006861f0c3c28643b98812208a1dbc8b909c10ed61108e0c874f12bc3b043a18d9214aa1ccc09d05150de63348be686eb045c17743498c6618b4157867e863f30dc20f430f9de21652186c52b021a441217bc2d905ed0c0e6f5833b1be50c062788d7f0a1a0164209802f07aa0f3c292852b0396055460288a085fb160427c8d1c85873b54155c58f0755004e00986a523390a96305860916710a7e0d481d8852f1a9c17482e721750a464f085b71d8e233a144c5fb23ce31ea135c6c30af619cc378425388021742128cbed10160544780424b85623ffa124c0c911c5091e473812d12a1090632c8dac8463128c2c784210f2e14e2117c6c30de908b67e086f4845712a423d420588963c6c7a3844283ff041c72c41fb8b92353c2d48cd483eb19643804005800a34ec0fa860d0c0e2eb20facd3b177216e469d860083bf00c41398279055e305a0dac6090739062e1aa855082bb1964379414da3b2356c74f8d28828b0b1c8f440fd93c6201c67a87bd207903de32e8e3281c316bc87540c59c96386c19d8d80818318dc34340bf8b3e0e5c2bb88c68177162488a409b8952124c23f4077a3da2542036c2e522d1019649f89410a66252202fc35f00bd01766a091bb0c5900ee2788804806b0ffc28a402585ae425465640218212406a009c4750c65003e7958498801b1a9c34f8324800f0ad47a6400599423be46848b34800719dc33f84b50c6500060028c4b1b3e003417d8005189603dc5e68001017e001c0708c4f052a0a3c0018c5f189a315c62e822d0ed2174c2f58c5917b634a4648400d800a312c0098c4301ee2f34000800701c20084627828f0526000c6268c5318ae317410684471f2238ac3858f0f188900160008007018a3462001c0010526314c1478c4d052a317c1488c4b1986176a000c00701fe000407b800518b2311c0068c570026310c5e6800f1896000c3858f171e16017420c85d31a561e9a002c013188603dc250849f0009000e623800f1896004c62180f7179a001c000800d18ae03847a1806d0006315474d85d302ba3ce2007ccbb01ee2f340108c4f000e03847c791ad0e261dbc385879f0042313c0078001001a315c00380e1045a176c2e98c5f18ba1a1461087b9074a314c88084e70dbe186432640218202001a007c00105f6003c62580bd0026310c00380e101ee3bdc5e6400f85f602f40098c43000e038407b8bcd180e31246838f8e801b004c621800701ee129425180ff000b317c0108c5a8003026c0028001189600940078c4f0026310c00380e101ee2f340308f15006a000c01e803b1e3a315462482fb001900960458089189a31141068e2a800300140098c43000e038407b8bcd00c201941d280010e161c4403b874f188e06a45ea87a10112062a000c00701c203dc5e68f43013600040124077876e3142032c0050026310c003806500ee009204dc0070026310c03bc1a908d900960128c4f0026310c07b8a7f179901960098c43000e038407b8bcd011602240598c4d188a053477b4025800a004c621800701c203dc5e680fd188e06a477b8c5105f60ed4007808b01123302007c0131886001c07e8c470352038407b8bcd00c22fca002c0131886001c07080f7179a314c0da80651b4a001c07080f7179a01840098c4318a606d40128f351e923c840028c4b060201dc00788c8800b00140098c4318a606d407b8bcd00c2001c07080250f421c2c0368c55013600d401d8c49001b081400380c9018a030c07b8bcd001a09042e98033225a0f3c62c8c571c12317204dc0131886314c0da80f7179a018400380e1004a3c52036c0f7179a00f4036402598a6004c621800100160094624806d0e163c2c03b8c07189501b600380e101ee3d0c5e64025800e11b407b8bcd0012004c621800701c23c7a002cc53000e36440128089188a002417d8013188606d400380f7179a003400280ff188e0e9c0a28f6f0e7605f43bc8248804b0bec0098c43036a001c07080f7179a01843d08f350e923c840098c43036a001c07080f7179a0184006800501fe04046238c4f0e5a0e9c5f08c451a3e2f52009c007020203dc5e68c4f0026354462e401381ee2f3418180f7179a313c117874d03ee004c62b851f18b6313c0128c4b052203dc5e6800701c2032403080ff188e06b42c7814903be316462883a5074e314c18a91010dbe15b42b584a7017614fc62f84190cd23ae2009cc4f004a312c148806d0e161e147858c031a2a3f6c009842480db0034002815501ee2f3462780251896) (ReplayFast.packedGroup 6 0x2cc234dc3eb0c7a0e1c1c488a70f92005c13b8e2300d21a6a3e4c0690c7a0e1c1c488a723b621f434dc53319362c5a19ec92f0fda1f2419e8aff0d3636b451582df0e020d8c7c1469b95fe18dc34d47ed96121f2458f87ed163a197c31e8dad06c628c416f88e28fdb118c63b43db8b5a476474f85f0867f084c19f8b0915ee2c4487987ed161a225c2ff8b0b21f20f6a3f6c65908ff1dcc1edc533160d0cfe26e821307b60cfc23f85d590e62c0c64a856f15f911fe19e847f106e220c2b7447f966214cc87c8b16867b13ac3f6847f16622cac2cd84630c463bac742833d0baa1a7223fc83708fd1fb61f591db1c3a2c9a34dc4631dd50cfe1ed84dd04261fb45818c9515fa229c8ec863d1ab6157c22d836304c2151434d833e8fdb0f6c1f582130d76116c24446bb80d219648ab8fbf193e18b4801869f02b90f6e26e821315f62c8c55884eb07b62c7c2318e851d1a157c4538b1d0d6216747cd8e068aa33e9c2a843db8cb221dc8ab82b70d760f6c51846bb80d21b1c5c890030de11a2629985518ee62c4a26ec21315122a4454284dd0d762a3226ec6591349084e803821309ba2bd45798af115ce2bb434486370fd1153e2cd87e90d3a18dc19e90ce89bb084c2a78af715fe2bec2318eeb0c6e1dcc26e454f8426153c3f687fb0aa22c3c5978b35106f166c23184eb07d6225c7428c7f0da23e6a2a8c2130a9e1fb43fd83eb0aa22c446648b0c8aa3084c2a787ed0ff60fac2a890470d8115461f588970aa22cc23fdcb1f161213ac746855f04d207823f6ca8d15122a1454886bb88c63bac31ac6371349153e499854f161e2cbc59a84631dd643ec82b454f87d641245938cc91655084e803894104250e8e2af83f88427084c0bd815707462ba457a8ae715da2bbc43686b91f7628a42af8bec874700143f68213000a1aec1d1854e8aa320dc445454f87d625421d1c17b07d6055c1d186a10aa204748a186f4874741245858fbb0abe1fea109d007042618d433483790d4a1a848988e9f0a9e037406d905b0df208ec1d149a58ee62a524a0c5a11d3e0de231ac0050c6a2502436c06910da1a8429987e915d620d62bb87268e5b1a84898854f1fed084e803821308b61cb45748af515ce13ac29985450fd22bac2af866f076d1fa6299877315d51cb61098e9f0b42084c00287ed08b61cb41f584888c6b00143f68005134a1cb2109d007042618d400289410c6a103c3f488348c6b16b433486348fd3001439687ed07d638943f48d87134e0cec72f86ef0c6a165c2df49a7952214cc2bb8a868e5b01a443b8afb164614cc3968b1292832bd45ef8aee8d7700145918bdf1639084e10989410d763b247bf867104e52506109894115ea2b9c299859f15d525061098379000a25043f689a587d638824a8ce1d1651250657d8b230a66167c589483596122bdc5878b0b21e641223f6cb0317be2bf23f4ce6d1cd615046c34213855a09cc10a821319c5140603485a708ea18cc13887e90a02102c6a747e988ea169c319835123391f7e20688350a251f4e362857380d215cc65c87270fa51f668fe8b028fa715cc37847cd8b6646223e4c6591b1d0fe633488a483c31b0c11786f106c618dc19f86990c3d076e1fc850c80df078405681da80d714fc0b1406980d201bc0358e390fbd01a675487ed0d6201a43f486030da501a664a806f00d21f2422c87d30fb2100c3e6493186ca458473d4929815a01d2491cd7d006d1f4e29984d50fa524162018d4e91c73e0c58f42af8c5a18cc15791be91b32edc81a48cfa226142c29148cb8d8a185c29548c98cce1c02463c39723cd231636290f50e021a4437883931fa50a2614485fb0e0122ee6dd8d8702fe33e2360c6c1176a41d45e348b38122401244dc4b123c50e8e37883a28a9f153c2599130913343047fe48798a0e08c2418c507008a0fc240ac6ab0a03140427f80328fa3169c3aa83488f73303c1ac44b5896a43823cdc79b220d1cee0498e288cab1cec32a89ac8f6b0d1c67647b3825a23a23d8cbc5179617f45de476b80ea1dac38547af807203a47a147a78116021c64747a399da11f44f08e668f2b12d45df478d900a1a946b6478984323d3a3bdc1c702f11de65ac85288c2f1b141e7861708711dde2008d4e8eeb14cc484476f880208423b6c5631da91dae78b83e08ed312d423d4767824235fc389476582b63d7a116c6c50aee1bd47cb81bf04591d862bc8bf48ebb35fc3adc1211ec91d66017801f027d1d5e7ce85a507fa444c29147558cda2f9a3a9ce9f226214aa39fc0cf1e7e1cfa3a3c98f025a283a3a2c9a5025a294a39dc9a70cab195439d89ba8e7f1b347868bf68e770dcc4c84739825a252a39bc8b903da1652396c6c50aee1bc4393c6f5000e3e5a389c957025a23aa20ec41d1afd1bf64f8853313b91bae27c85288dd31a9c883465586ce0d944d2452789f2149a329cac70c8a2b22326cba3174a2d145d44649825a2422293c5270aa9191e27c85811a921b14381852885330a7414c8dea8a4f13e467287030a4d18ae74d8f988a4322ec53c41138226148220ed1630ae21072313c6592425189635186a91ba51876820833f1f521ce43a246178b0e3bca0c0c1a70301001e07f80068c17069c55c4205807a08121f9c1c107e515ee016857a8adf15bc31e4467893a119a1d3c101074d)) (q (ReplayFast.packedGroup 6 0x14cc2ea894f135a12dc6bf48ad915a25921bec37d065e2d0a456c97511ca22b41ad8a01123d22b6472890d1eca04846bf88ac8ce710c43399066935b08ec83749a78a662dca1d1c6010a7a24721b8c4fb11190a96152835b0cd90a961d182a520d200144d3879b06e1269e558879b86d20b5c3cd49518b5a1fda3b6c35d0cdb0dcc51b8b511645187632b8d8e86e727744f1861d0cda25445a8837316261db44d38b0892a32d44544466d93ba278c30e866d16be2a22336c3730d66435c187c4f1061e35fa30ec9e313ba26b469f89ef0c3a47ec16f83730d6625441848307192a3b3c3728143045219b457e495185be0dcc359853306120c1c64a8ecf0dca050c1148b150cdb157c336461d9a7e27bc4a882df06e61acc1848307192a18724a8c9511ebd27be6778a8293c727740238b51164927765188cb7141926fe1d581cf137d268e4d189bc92a3055c8b18950935b0d7c4d649d99ade163c89b49ad920e23c45a889ac937f435c2ca49ad956224c47a749a786e63b3c2af904102ae31e21d1c047147228c41d1839c854b0a9483449a5873a2a4a4a8d07f16111e6e35b86e70abe0c1c18486e50452050c336c6370f350a960238b25054a2cda335c66b0cda037a109c65904260572023cea9008d0cfe27990e4808f0cfc0238b5f0ba92506362865903ea455c170c5e10de1084e1708212925f0f7c3df492ba39a1bca24dc4f109351c9e39386f091c7161c06f48cf870a48942fd46f78afa19ec37b4843a286479c76e45d5964641dc589454f9d163b9c37c40f984b603e412b439184b6210c12b40f981f2020a19fc7ff008d0bde09688dc808f011c1ad82f6851313b414442f7a00e0bdc57d85d5072103ce07980a885ef401c2a78391008e0bdc19f835d21262722034c069119d1cee034873a916701a4459481580d22052462c06911891c9e0348726913301a444c48d980d22362291c0690a451d5e03487568e7f01a439f44b780d212da003c069000d1476034851c917b01a44ec429780d20a5a452c0691871223603490e884a301a412840f780d203da144c0690511222e0348f24910701a468b488180d2461a011c069004521fe0348ada90fb01a488b487780d233d243ac069206921ce03491c490db01a48db486b80d227ba434c0691995215e0348b9c8bf701a42fd484180d23c8a41bc06918f520d6034888081fb01a407e45cd80d21732414c06922b11fee0348b6c8ff301a487847ed80d23cfa3f4c06920e11f660348cd68f9b01a444647c980d23f923dec0690f791cce03488288e5b01a47dc46c180d23a9235cc0691dc1079e03481e68d3701a464d468980d22fea31ac0691fe11786034900281bf01a406f459980d23a02019c069006515460348e7e867f0bdc023853306ba26fc43a833f17c617fc2a8433f8d720cfa2a8ca2f21fa2c522a7d007072224cc49d90f9192a24d22a5ced311e10e4675483908a8b0fac4954391958601a436285770ee60e4442b8726872301a41db80470b3e0e4c1c885770ee61b142a2888321e1151603486370a8a152c43f87268a97182485b454580d221dc39343b78ee615dc25783b689bb19647fc86f10d421a7c36385571c5e451223fc47f22c9011e803804688ff055c6a4404795861f4c023426b80d21b0c13591c487cb16044474047a00e011a1daca9515210cfe2b78b14808f011c56142f79f4e2c4a171c517237d0ab613d91cb01a70ab4379407b8b5a034a023c047099e401c03d8b0115f62224581407b80f60b8c19f8a9105ee2c8a1bcc6c3070a223c19783b4867f0cfc1bc83db8c1224e21dad2190a3e108a1bcc2d920fa0d7c4e0433f9512182454742f784420d7c3ec82f685c701ec171833f0442388428382f6867f2a4403488410a66481c54342e396462c8434386370d1101ee03d8b0115562bec1718b0280f701ec5848b0f16222ab4171c6091cf901ee171807b12660cfc360837106f22cd415e822122910de62cd860909d60b64299869d06822c6219fc07b05c624cc19f8b31112e0b6428382f4867f246419f86d30682415a19fc33f0ee62b0a19ec2df06ca1acc82c861d06110b8e5448a8f1522182431a868680f70b8c03d8b0f16220cf4585866908fd0cf635887f880f70b8c19e807b000a168430085ad06f219a4750823b04c20dc473d83a3946a182451b4371956a182455b407b89d60b8c19e807b0d8e0ed41b88b2b0b5a0de4334862f08b609842a2855f0df20d8c399437197c61b4c2838cf6867f18dc85b407b89d601ec19f8371156619a43b989fc86e339ec1309069123a2caa19fca3306f219a422d85450abe229203dc4eb0b320cfc16f807a867f28dc299822d145d0cf6548833d151619a44d2433d80d2210435c8a0d0d8e2a5441a89a485c72c241718b1d06f2116c27583a30a890b8e5908b231e0a03042a842e1855a08543968d32808f401c02342139caa1f348a2404784260cf45738ae909d62bb454080470c7a0d8c4a08af10b3622f416c869c808f2bd42758aed10d621a457785990bfe1ac419f8af1198a225c1b887e90a9e011c1f282e305c218dc00a854b0bc21e3c8bb433f95ea19643f4433d8426103c26e833f0fda0cf4361865f114e18f46d6836307b6430c34d8b0d1fda28b234dc63d06c6197c6d6869b15fe3fb4515469b914e157c275869b1d1a) (ReplayFast.packedGroup 6 0x13da066c0cd00fa005c2a8919709de143620683fd0a1a1d8640387fa8a1b13c442b922a89ef14342e884f509ee13021e9c55100f9033603e80cd0aa20f4c40786030ec219dc4c0897b0c761abc372836317a2157c452920910f9229631d813b048e33ac197887da17a2482407c80f043203344aa8fab1e9e23a41ae8912901f1d8403e83d3019a15444be86071316260c49c90af04a6116c4a3841f170625823b0c07d0aa21d8430180768ec30334315d1eb12a90f4e36680170b4e32b46a788ad100e1304440888307a60b9415745f38be6180c30787cc8be717cc58c8533160117ce3038537174115462d2823b0bf22e2400b852f9f3a13064038225006510c60a88dae885b032406e84e284a31694206842c819b033426a825087f7006c206843107f5094603e82510bd21b3c0508017100e203c2a884c1002e169443e44318bd2005c2e486a50d3e10c2260c5e909e235fc2f5843790ae04da20dc4f10ec1094603e80cd04a2133c2608225098e136c00b86cd086e14bc0a8808301be21dc76585c90622106a297c153086d130603e80cd04a2133c2e88cad01ae013c260869104b2131c89144c180fa0b1c16785d1019a09442678d83002e131c74d852f01bd10de36684cf02c909462d285f30d9a10dc00b84cf09b6360c26080df086a14ba08fc1330a250336066807d232e047c03e80cd114a005c07e802f0036201c26582970d9a054427e88ad0af6094486681cd064e2e2431585d0915b169c5c4411f8d9e033403e801701fa054427e86cd0a5614a42af86d1023e0a5c4568363064e11442e848ad8dce2b3c47683aa823f005c07e8297065e0b3426c851707860d7c09d81ef037a06ec48b811e914b033442f807c913b005c3de88770b91196e32d8bbe8be71b2c331823f0be50336066807d100e1b3c00b8ac30bd2203c2a88857006505966c181650a5617241e784c090af1b3488647cd962a14cc57e46bd8a6a400234dc3cf0b9113062e48e830b95104e855834687f7005c2e885cb081a21da1cfc03310ee0c8e1fd85c88603005c2e883fb0f9905962d48c2e81f3134c26080de819b01f44118f9d00b6169400b80cd10463e7402d801707f61fb402d85a5002e088c44c40cd819a17a4278887c819b1b2c2088d830bf2038421a81650a4901fe46384db10ad01f603e80cd00fe135426784f10ec213bc2f586cd0602104c1e78525099e0e7c8ca80f9046e0c8a03ec07f019a135434d807d0c0e24ca03ec07d0d362c7429a8b6e8d37183403e85ff126917b63068fac819b01fc066807d0d361af45cb86070bd921fe31b8b908d7b033429b86bc8f932e2c5d54779828a005c3aec8c709da1ba626980de8d7b011c2ea807e8d3701fc066860d0bdb011c2eac6c7118e005c0a284d910fd03362ea89650baa25e434d835d019a17b42ea88e503aa1b342c884f10abe1de234dc0cd0baa276448640cd8baa033448f45ed8baa178e4b28533129d175603e85ff130217fc03e89670bc617fc03e85d500ee01f42f6835d11cd19861fa87fa8bdb13c40be81d50b22157c2b18bed12ba054435e45e38bfe01f42f18a9d0eba01da2f1c5ff00fa26042ff807d0baa276448745d58bfe033403e8920819b0d6c03f80cd0baa0e041c180171b1e12bc18d45d5819a01fc00b832f059a1a441e184af01fe13540f280df05662f02066c07f019a178c367832f059a0e0c1c085ed09e21b3400b84af01be03ec569825d0baa0c746a68aa48bdb005c28b8ac2819b178c03f832f059a0f0c1af80ff03de07040de9073122e14f406691148bcb181c5d842918522470a2f1cd8f00fd085610a8630886f198421b85f08b5f0884457451787060e041c6442d8aa221f21c6c4c508590e2e1c5838d01bd0f6e8ea87c88647005c34d431b89b6037a165c6a50a2e17c20b2c5ed0bca0e840a9831b113a3d5a03ec07f064608ec03e85f5086e005c88386a50ec2223203ec07f064643e41ed86370596427c03f83db064643e416586370da2414c11d86cb00fa256c2d781650a4901f611d85f9002e1fb403e8dda86470f6c03f823b0d96005c1ec84f10bc6441c37485f5064610dc28f832d039a22f4286820b0ce5178e1ed807f07b218dc32f82cb213e13c411d85f90d96005c29485250bc6059443e8c9700f9223645e869080fb0c4403e45238bd6104c2774323847617d421b91070d4a17e436580170a522fd40a888bd114a0c8c6c681350a46469c12c46739d2609622d7c6a50a3645ca218c5230a250c8e02d905c80fb198c330823b002e0c8c0a980df117a01f43ee43db80fe08ec00b843321aa0f6c6d4865f0cc610c421685790b0616ba218d0d50cc626b4352823b07b610cc00b9115085b136406f43db8cc210c42fa42cb92f2183449e423589e6175203fc42d00fe182490840bb8a662e8203fc42d0c1a0f6c4d686a5047610cc6d490d5002e08d489286730cea02ec44680df00fe116408082ca8e4f223c25d8dac817f167c1ca80be885b10b44ba44b782a2383a220c5770e4d10b6216860312e110b63078933096e08d4219859f0aee4154296831d22e508d621986cd002e08ec21689ad21aa08d42d6912520aa00cc220807f05521164165c05b04b107ae0f5832f05960f0a25bc4b712c908f611e9172896f12dc4ba45d586963fa225bc60312e2183c45686cf002e))) (q (q (ReplayFast.packedGroup 6 0x19142ec83ad060e0b7c48843ad863e267c7668a5c86db220c5cc813315b90cf63678dc9144e1b941b683d31d9a296c19e8a9c86db2b54299865284bf0384034807d002e0e9426580770bfe178c8938d8f01fa086431b84af09fa333412f86fd1f56446212fcedb0abe155412592031f5637642f9424b8a663eba0b3c2cd04be097441f867881c301a4070807d0771038607084d500d103860b3806900fa0d742a8824b00d201f40b3835d0aa2131426c8301002e0eb41b68239076a3d8411486c9086603842fb866320aa3e640e580de8473298c2998a5281c310cc364801701c210942f885f508fa3e6411c85cd1d2d0db6368835d00d201f43678a2706da3b522a8c35f02cd092e32f824b1f010f4e32a83ab0dce163c4cc89eb08ca26a21dcc6c909e210cc1868d7e876b0d9442d8533153d0eb6367831f0d662b3c5138ecf06db1b94219855f16ad0c7e5108533143d0c6633185f4857714cc51e416780d2059c00b80fd1f3a086441183f7080e01f415d8dd90b4a3d3c4c786c909fa236215dc06902ce3e7410c882307be414481d8dd9043201f47d5848f1475059e18c90ef02ce0c6403e899b063e267a0b3c16721de0c62155c2d70d66062617985bb05561a720b3c0170ade0ed418085d30d0601a421d807d0772184c5368a3f14ce20b44158a230f4a1e6435782dd013a3c241e983ad226e0eac0c482b905760db40b385670e510f4e0ea84d514b10ee65af8318876b0c6403e88f900fa088418f8f4f06b6285218fc2211dfe0f7c3df82f886330c6403e88f5062b0b5c18a8dd886330c7c180807d076a376403e8301063e0c641dac9951336351c4cf431f99de01a47d5807d0a6613544fc431985ae0c562d782f48603132c034415b8d92419206ac571061d01a603480d502b6318c352922882b701f40ad88f080d301a42ff815b01aa01f458f8a3105e30b5c3fa82ab89d2318a034c15b00d224d20adc6070c1e01a44be80d502b61b3c15582f10ffe0282178c6070c1a01a44b842ab81aa056c00b85d50bd20fec3b0415b80d2056c26786070892239c247894482b7056c30380690556112429b89e9091e2d1a155c03b01a9056e303860d00d227cc29b85ed0892133c2478b4881ab03541ae815b00d20aac1da831f19de0ee2155c3d902b61b4406a806900fa133c1558afd137a28ac57f8ae70ef217fc10c8afb0ba2172c1ad83df0d3e035c55590a7009e35e42318b050ae62bda155c2f1062a0c6467789c082b70354034860f0c0e14d4224853716f62d94267835d167a123c4eb40d581aa0aac034815b076a0c0416b831f20fa0ee41af83d30c062cbc61e8ab487a72c9c61e8ab28773270c30189c682b71b4403e86cf06e6133c0ad80a106be08b20adcd8305e22a0c4de8a2b15fe4594232815a85e3203c10c85d10b960f7c2cb8f530a0a0bc434e43018602180c54543b580fa28cc3018a3482b7055c0ad8b0523362bda155c0d500d201f430786070a6a112454b8a4b16f62de42678b3d091e275c61e835f158d0356034807d0d9e0aac52883b501aa0ee461e835f13f90ee613486cf00fa294416b89a30f9a3e0c83e86030b3a0d94580861f215a27f218fcafd0c062c02155c0690c0e1af205dc0bb16f501a603483d300fa13c463188f0826735ec1b482aa80d301a4307860d07a6005c099895b12e904ce4a388a500d2183c30683d300fa1b3c00b8975063e244c492898311fe09a436487ff09e235fc2f584ef06ca0cd41cd813307fa385c7bf8032863f01a41e9860d0c1e22944ba83b9089201f44b585510ffe0c7c4c5896112261d94474494786be01a430784490c1a0f4c4a383b912e9251e4a3848f11d125ae521848f1341256e2d286c909e217ac27783fd11b123b61a09102914b01a4307853712d5148e2bc830e8637005c18d40698a460f4c41185e90b4a3e7400b86c909e201a4287452387a6175403e84cf086b1b242788d7f0a4610d418648839446266c7668a5890af266c2478a3e8bab14dc306896487a70f4c2ea807d10ae28aa2eac3d30baa183c03e8a4f10af428c44143d387a614d403e885711e1220e7ce83d290fb04ec00044d18b3e13442fd479b93421e6c5214857a1463e72407cfab1bb2264a3cdc09d025a00022eac3d31f3a1754411805b002e15bc03e880f0d9e29444fe879b1635203e26784111d82360c41183cf0d9244123bccdd9145517561ad83d31f3a086403e85d51bd917ce5228a0f132e29340ad91648bab1b247ce882300b6133c8d584108a330da44df43d380fa47dc478839196a224ca18ccb5106290c5e29a894e862b264c518909314550c065538607151d01b6036832c82cb1a241e140cda2ba0bfc337847a817f1464196407d80fa05948cb8165019a005c1e98301017e0c4e03b86030c550c4612f831304b10c060b285d5019905960b284f100fa203c206801707fa1fb4450887707a6215a0b2c07d07a603343638017101e05942cf85770c2e40a418082230982220c27d83191b790c0681483010622360c6de4311862a0c741c8416587a605942f9420f89fa215a0b2c80f07a60334363807d002e231c27686670ef2201c45e80df1d8203ec0b283171106083c188825c862f2b4c18b8258901f01f42e485d1002e16a426083d30d4a215a333c3950cce2e42128c3fd04a11fee2018551802e) (ReplayFast.packedGroup 6 0x38413c835f11da23fc4928519131508761dc8246828748444ba4129a2161aaa091c1230c06478205dc37f045d010e47b853311e900561cd801500d20eb4201827d017500561d68015055602ea00ac0e112e9000602180010ffe0052091c9ff0bfe27da021c123002a01a403e81290c06050c201803b1bca09f44ce8a4114de010c52a41438c061824070806900fa1b3c53289f307a6405c5aa81210b8a37143e44129802a0384034807d0252100c6f2803b04fa26845218a750086295a094c0e10da2048c00a800100d2091c7b886c509e20b5c21682f5024224ac6c6836308a20c240a1852a824700540348f7101c201f403480150da2048c304903b02520b5c80b81211bb2086427883e3086636341d084ad08ae050c7bb9205061504a642b83df08660c0422c412381c20054034807d2076048c4d08b5113ed048e07080bb0da210b400a8069202e37640908dc502520b5c6ca801709e20f8c2198d8d07421a241ef8457028641341fd830b06122f3c5eb821d053a0c8205dc0e100fa23fa00ac069002a132403e86cf01760eb43018609175e094c10c82be817701a426684c9097a000400b90510d8602ec43985fb0b1235943f4401580020384034801704f20052021c09d1acd00561788001062a237c03e80690c0623d416b86d10c1210ec80b8dd90086048c10c918d06da1f845bc8b3d04361714247846100290db67ce860900d22cec5b890230b8a118c5ae431585e2180c000806900fa14cc18a8999139a27ac4f482d720460bd44ef8507208d0c56299812d202e23da178c00101c201a400b83ad04f3130c1b6836e802b00543bf83f0848f01f453485ff14e1000603482471ee20004034824704a6086407084c920a201f413c8603057f376419e42798432376413c42b1a32e01a2123c0690002465c123427d85ae427417942478562180c070800100d20afc13e8247202d09f603480e100020afc17882b10c0601f44ce8a6f04fa29ca15fd09902b6095e159825684fb1abc2c6807d0c762f446f4868b19be06e4149827d103628ec15f809d09161174231878284fb3eac83e869904fa4502178c0e1085a095c1588603000201a484c8076856301a403e80e10c560ac42c6910308760b5c80b8dd9231a0bc44ed89d3140a141c244845b08c6107c4f242f199de0b7444f8b410a72086c247809d0ea2460c24542b19b2a293c4d08a4314ea1e6c04e87590916423c231841f14ad09e652f8533149d000603480011ee2000413c860900fa13c42778c6307be215a000c27900d20004264839a800309e43048d950c0601a403e831510ae29b45248a3f14ce266c53283df17a20274096843321fe157c178800084f309e415883b484f303841da807d220609e480b81210fce2d441fdcb4d091e27da13cca691342290c53a8a7704420274854848b0c36118c3718a570abe09e21dac0e100d20ed426483ac876b0fec16b8dd904420ed21fdc07d14d201f412f89a11a86290a1e9d0ed00690ed65b9907d13ed09ae26184d70bf609ac2be8d650b310eb6070862a85633dc403440bb81760ac41cdc6090bc50dbe2cf8cb50ee502ee07086cf01750db626b84330b3e15dc3b9815f0a590cce52c853314910ac607086d100d20ac4199901705ae37642dd869d09d214144e88acb13b62da42af9044866701f412f853314bd02ee82780bb0bfe0ac2180c0810c86115c2718d8d095a0bc68d3852c8563269c5cd429185ae285a13ccced09521e8a12fc07d149e18245244257895e19f2125c4030ba1053e2c48fb2825f1acc3588a64823f05c42ad40e1825e13b403484d901c201a4097814f023e01f436780170d8a13c4144821f23aa092c19a8fe9058e0ac412b40e1829e04bc034801701c2340426c84c5028a1a94125c21f0d8a097a070c14f025e0384125425f81be38142c4852884971b142788d7f23aa0a420a7c06909b20ccc034801701fa04bc262814509fa1b1406f8589029e14a211cc36f0b91087e8f388370e0104be03484d500d2087c12f811f025e0d7403e86cf002e0c0426c80fd0036029c11c8dd90432449c1cd8335159e0ed48a783a8823f005c680840307f61a9408f8876825f01a426a830104be087c1ae807d01c2372403486cf002e01dc26c80fd100e006c017857b04f2029c097839b066a27143728c991c2e176413f82811be638c41218dd6825f363c89386370432092c097425f8666038412f8b5105e225c2199c06909aa0cca1b5c4eb1d190cce070831f80ee17fc2f1421f80d2135410f42bb80fa29b42ff8a72843f01a410f87fb01c2097c10f82bb0bfe0bc617889728577097c155897084bf01f4455421f80fa087c37e823919de256210fc06901c20eb4180836d00ee097c00b80fd005e01f4209821f063e13f415d8abb0ca62b245c18edb23222b0215dc53305750c7e1b4906b058717647b042bb99de0cca10fc103063e087c5238a4d14760b0c5a28b830abe42445b0421f8a660aec4138a5d133220945a290af1f563b7c10f821b0f8a06e424f846106d6074c781436d875a01f407080770bfe0db45a283d3084b279c5b18cef14b10f4e299858f1492151c562436d86da434456e43ad86b6097a19eca5b05bf14cc525425f80fa1b3c12f82df0dfa08e456783b51d9a2e9c61e8a9e85bf1b3c12f807d01c2372451386e5067a)) (q (ReplayFast.packedGroup 6 0x1f4000807f054a187449a431f864201fc18f8501073618aa18fc32100fe14040008d8f0cae0c7a13ec27d0a890c86190912f0f3a0c8403f873f80fa19b218ac4ef062a17ac6bf83f5026e009c086873f0b311e76190876180fa1f5a336c39d12f1179603e839c87130b348e44321864201fc1c485e51afe1d8409082f5202e0b64123835b154117962f2807f115e199680b88f88bcb0c841c4860907d2405c47f438980fe0e243b0857380fe1f5c4578be28a030e746088be2886b1ffc6e4438988c21ffc23085e5064201fc367813b0d8a43dc1c484af1fe615cc0bc866d081e0c5c69f827d11750e262cf90f7070e0e24039859886430c8400084c71b1e197400b84db01be079421a86350b2910d61668001098e363c32e801709b6037c0f283c30af22fa2190c3211b1e197c26a807f086a0e74280432188c21794332859f09b60c822f2c77308c10c36367830d0c1a1792280c07f027630444bc822119b513d690a8500841f00bc10741db89ea076a3abc7571045189e06e87d08227044c6e242c98d76455c16482d111160e247fc858506b6189a33dc68717590f4e04e82611bbd0b9e33490c484a314cc5bb424ba42e235206bcd6109e63794173825080ff3e7403bc0d7049601fc03b43b78cce231c06f40d7876e13bc1db807f01ae1a721dbc07f07b1035e3f1850c80ff19ec65683d309aa19ec3ff867b076e1a7433d807f0032035a33dc7590cf512f690a82110b4e103425e465b8b4e18cc32d915c8e731ce447040778eb201da036c17b00d91e6e29b896e898b10341fe84c4886f35fc2f584f113c210da25ec3fd09791e6632c915c8e8b0e743a28be2891f0f7c247478389fa1b1488590848ef31b2443a47658a6625ba10ec21d12791d861dc84348eb332b40004755a2ba350413980dd177d1ca643b881480ef2f7c03b43978d8e03641cb892a8e3f197c83d47018cd2457237ec96308c6252237bc6710cde037a029c0531c4d0ab67bf82ac8ca70e1c6b244818ca61b4a209c41309011bd66a7800081b7036406d83890ded15b62b687068de3132411546e789f242122e7c40b0b9d11ce2398988846708cc11b857e8c9718cc31686710e0d0fc627e83f08c4f1aec32586270d3e45120e2c62f0c6216cc23d417982f207140e386f486cb24541b289008d7b3cec66a469d995a0382345c6cb0476284233ec0f70c5d105601588710996105233dcbdf073a260233cd0690da61a4c3588fcd0b7e0fac520465594d2180c53246538d621acc19e401595420052313d15722a600c411542138cb21b1431382128c971964109c2130de1053e07086591f7e13b40a788bd22ad190e31590db008518fe33487728c77428437245fd8cae17f20c3cae3140e061c5d2461396622bd42318b10845f08bc36945fd8b5a41ea2fdc4191fba18b22f9cd7f081d17162e288ea8b5f10642d780310be515164968545126517de36e8ac289ff16b43aa87070c6511ce4bf863f131905be0b784ff08f2156a199d0690665077e2d981df08e517ce2d9858685a70aa416945f1a3f647e45ba430d965a2ce42ff830c8bdb0da44fe45d59f9e2e12117c22f0f6117362fe89888b8b25b40ea89268b5f10e4637841901ba08522c4d07912ed161e890862c845f08bc3018609176115fe139800288e711cc319447788ee15fa2bed0871ab610622bdc1091fe9159e2d68371a0560dc40194551883231bc6a044f78a320f0a274c4f709d1148e29185d90bba394a291cdf70bae37fa001c0030c5d0a066e38c83050237aa28cc0c901b207ba27bcd2f20862cda275c2a90cf513a66918b3289af100c27b44c590ee12f63f688a08903307c204915f19aa11f60298f2a88cb33dc36944619b921b4a22ec2190b811106278848117c510b6000839c883705bc1ee44138812370a070c41301c223f2209c00101c2104c02187c3073a0c8c481441381c2000420986d3073a1ac448188fb0ffe049c478840300d1104e070800111f21b4c35886af11f6240c3ff812711e201a41ef889687f70e7452943f38b4a1fda1f8cec721090fa63d9895487a70c8c068836e876b162447143ad808e2c121b9c8e52102247a178c0e305e10a9636782a485971b24165436d8d9e0dca191c6c508810c861bf88ce856302d415843158836148a189c0ff07e50c360238b24861716a4191430989ea439a180c4a51b250bc6020871e857f06cc3ce42b18166192a155c08d23050a7648d8535123109f61f483e7127d09e6364843309e2441210ec53512b1056e8348a58824f14dc09340e1800241a2034c4330d9213c41868d8c80cb1c042c385fa802b2a9c2ff8aa280030874301800100fa23ec0328069002a03840ad406580fa000402182b1002b087403e80010c1223e2000d0ef00ca00540008065043a18240708069002e0d7c13c8973123e42e44bc406580ca01a481d829c80cb01a413e829d00020d7482886cf213218dc15580651212254c232826912b23a1c811894a855714cc4b4890b024e11944b7429d80d21fec070831304fb0384034827d02b7005c0ad427d80d2000410e860301c2005c13c898106be24841a7868520d5095e1ae817a845f2eec2ff8bc2843b08bc070806900fa095c10e90ef045d095e03487fb045f0384117862a82b7056c84c827904ad05b60b69162845f01f400b80690002) (q (ReplayFast.packedGroup 6 0x11747ce439f900e1fcc1cf4489900e32b445691351102353a22ec225047617e43f6901909810f9e366835b224e363c257845d179213ec2d4830b055e0f9a22ec2250d9a13043f688ad02a244ec19344418d8e05743cc838f0e31059633382cd070a0594447440b83be00cc260840b042110de11d85a50d9616dc8b991c70d36130221ac2e5080b17242e5805b11310cf6830857e8653187426a835b0b5e0b3419e81eb07860c8411b85931ec50ba617483288613278418443e7859a45446c742158cfe085423d80310b6615fa190c0df01ee12a410a4135864204d42028512877719ac86e4315862a35fc2f583bb026d0c561af8315086d0eee174810d04762aba1cdc057044d0db6335862e867b07944d943218cc221aa16ec2dd0996056c2dc87d70c1a0d741b642dd85ba13242dc82a50c1a1f5a16ec5b90fae1834152860905b90c1e3b2895885bb3dc431542b986be056a12fc7751215075664485df1951056e5a887d702b618244d086090b72091c110825e82b71f5c30681330b72056c0e9c4cb008d056e070813302b6195c26785fd03a6038409985ad1db21f5c30682b916a228e44c98a2d145e07542b1859085732d4450e415b8266132c0ad87d683a71f5c30681330b720ae40e9835b1ee20db20e9c7d70c1218ac0e986cf16a2294215cc35b02661f5c30685b909920db20e9c4cb026506268348a52826716e409981890c1217fc30681d30523428c06a41d3867a290a099c13303a6035410c85c10c120a446ec825f13410a4610c80e11bb20bcc16a85fd0d9e254452841d381aa086416e85c08267035410c81330b82183464a829104320ae42e083a503a60c1a15cc5c10c12325415c429181c2035414880d5043213546ec8a328267062409980d5073618342ff82190776097c10c8dd9064228721ddcdd914490e6e09981890bfe182406a821907360ae412fc0011f560bcc6ec82d512a2097a1cdc0010c3a0b763678dd918250ae66ec8a708523408432b85ad0486441a13cd02d026d084e16c8290826704cc0c480170c1217fc10989bb137215bc4db42138002035410c821305923d3c1ad89aa8427280c30e8a0a8313117406a4133885a0e7430480d5043232546ec8991133a18744d040d580fe062406a89cf042601f40998be28427035403f8189139e28fc80b8133824204b46bf8b3a8247116c130863281ab0e6c06a8001088103561cd8279031201fc06a812300fa0e744bc88e512ca0754766836303ea0b72091c279031201fc09982b902461b7c0c4807f03aa22dc52c906904262e6c307860307ce0a9215cc2b9002e084c16ec7ab12e90ae61d587ab06c607d48348a688247062403f899b20d201fc0c48803042627dc091860f0b5a19a483d89c0826704cc4bc809d057207542b0818c85730b7445a8a590a8e0d3c6c28d7b20d60ae41dd413393ce266c09989fa84271964462821281ab0e6c6bf812101aa0c3e03e8be2822715c408940d59afe04840c4807f17c603546bf812109e2318c17a848f05aa254206ac5eb09de1ffc03f80d5061e157c8de91d909aa1b44186805d0c6e1b8a1f3cb9f0faa2e5a1e9c12f0da50e6e0c4807f115e15cc15dc07d0cc909e6034807f0312247a0e8c07d093506263b0806901c2186403f86cf0576062413c86090bfe18345a98abd1486274c4498891054a16b40e885a316b509e60c4906911e506260c482bb07362d44304807f0c1a0a94123827901c10e6e83482bb00fe11941f382a5073a03844818c950faa23ea15dc2bb0fae18342ff8b51067b038452085fd14510aee5a881890fae03842ff860d057617f42ff8b5f06790c8607085fd14490aee4c98a3307a6356a0c4c2bb06420e6c3048a4313a633bc5a088ed03110c86190839b00fe01a45af830683a70be417981210d32434c28a41d18a8e0da41d481d103a621ec76a8295094e213a183c60911da038421a848904be2e1c16b82e70c020d8c114830689131224677863f14ed122631f8a0a886b182421a8acb04be276c44f834f1af6361483582dd0a8e0a541ddc4a7077510d61f58f53213614144d08bd90b7637621cdc46507be13bc19080e10da61acc31f8744864301fc36783210c12091c09188ed19de17540c4c2d703110c8633c84350da50aee3eb82bb0c1a13545a88a288577038415d8d5b23b24084130845b056e12242de8284857713540adc60d0bfe2d4451941278a6e056a034c07f064201a41cd812700fe0aec190839b0d9e178c1dc858887370c8403f82bb00d20e6c03e832f070a36b431b91e70a8a2f7c33d4545859a0f0c5698dd0873701fc03482bb025e0e6c8f986d2873704bc16486d2863f02742318cae85930b2400042bb80d20c8403f831f0576049e1c2832f0476003409389ad008d0aee03f832100d20c7c15d8127008e1f5c000860904f309e4315431f80d201fc3eb80010c120b245a8824685770b3432f869080d30e6c190807f05760c7c2a28068891f01f432a406980fa1b3c2c491f31286239424780688a8b0e6c03e800100fe1b3c18f861d09e2318c609439b80fe19b415dc7d7000218241cd807d00fe0aec30e90de85772d4415d439b8fae17fc306839b000201f418f854504f313c47ef8279022e25422a2c5ff0c1201f42a28b5114e1151636883211b1e18dc371855f0226259c8ef895c8737) (ReplayFast.packedGroup 6 0x27c38d8f21077502c61f4843b07fe05f402b84850096124c641813d1bea010403c8c0908aa37dc02e84231a4202c40728d031b321e2c0c78eb1069101e601b80e30df5015e1ff8057033a366202bc13d1bea01741f4804b07fe12a402b80791bee0f1c0338c831bfa0104043817d087611642118d210352478c296852b0d8a30ac6b881091f5239347eb87350e7a3c243c791c11c7614fc1328dff218618a46f54079990605f421d84551d3e302429f8037040a1c2c6fd8feb119a35c40d391c10589015e0d083fe80a3043408783f4809704f46fa83e9087601746fc804b021a108c6048dfd00f204e40288057032a320a03cc13d1bea01740258423181200f46fc83e9087605f403c8c83006e038c24386fa80f3012c086805d2195012e6fc813d1bea0fa421d8dfd00f201440258057190630240cacdc70b7a0fba03ccd211bf204f46fa83e9087601e422a8df722ee1e1c3c58f3d1d623ea46b8819b02fa063c0ca8d99190601040728e6883370fa421d84551bee45dc3c58eb11f5235c402e8f5c80f334846fc813d1bea0fa421d805d181200f40cd80790e163c5c7d48f5d1ae101e603c8c08833704f46fa803d07d210ec0be82f11906066c0ca8d991ae235f4221413d87d210ec02e805908ae11446048df7027a34841f38df9064a45dc641878b0bce3ac40ca834887cf30246fb83e702020f442548417029a138a09ec05d00b2043409e44378f0a3c5c2108011028d108e08691a487ff017409d43f5869234821f4c05d0bed0f9e24b849119060ca61948df88787040404143bb9f520ec60cb8d7087070e0c8f88976870717fc2e641dba2ee37da02ec4ef03b60404285855d00ba10ec22b83f51bfa0e0c7488c370952138c07b83b118f2070c74e43b1834a30240da8d710382072c6cc8d2101d215ea07bc6830c32005c6fb810101be03dc1468dff0a461294906438380ba115c60481db020215746fb80591bf20ca46f18c8286631e5c29d405d83b604042ae8059219211cc26f888b095e01746fe86dd0bea148c000897e83b7076c1988df7095613bc1ff80590a16102475b8fe91d26096a198c4ef092e12446418df91d260cc21a4cfa91ae10cc66048329888a0c961e5849d1c3200da190c6b904b90c5600b8dfc85ef30242298082858b147c69042bf830a354c1f042af981237dc14bc4471bf90a0e2278dfc84c70a0c13f8dc7097237aa080c1011cc109561aa8dea8477408c561423385ee24b2115cf53216a3eaa10dcf5307ce3eaa10ac5cb0b2e1412108c32f0a2e133c14b41eb8092378c2648610836b154c8c44175893e0234072872503ae086c13190b3050904de0458e008007485424483310b4e4854001835b0d9a22b409b84c109f60abc90a80fd0662000c09b8bc9098104de25e8ac28197150415f40c58e2617946084003818a0ec409b80c507020e14197835b06be0c540f580cb0b4e122421b800306921c1c10840cb826e1b3406283830702032c06f81750b5a08ec1dd4175865e03141c28381070604dc1af831503d6032c06f86dd027605d48fa82c482eb06d438940cb83d60cbc1af8137018a0e0c1c0838506b6032c36686dd0ff2166407d817501aa095411d83e882eb1c1c0ba85b523c63fa20bac01b003e05d48b18215045613fa0f5c13706b603141c1838109b60c82062c1eb065e1b3409b80c5046607941929073122e14ac11b84b101bd0c96197835f06b61c0c8b1823303ca04dc062912f03d60efc445823715b23a6440583d70de22f02162c00519e108ce19781370652031489781eb07860b141198153111508ce197835b20e621542118232826f00a419792150032089c01386dd06be0c543e781370a86334c06a88c0818b1b341ad80c50d521a9c15740c5865e0d7c18a813b0652107c366835b074a36bc192817b02a614f417f823704761b742cc800519e20314324845c8a8f08642a2cadf0da5145e197816487b71b4c1ce86b116590dd63ec8358829b42c46a78cad00b60f442548bbf0b4e02544148095095242c46a78bbf07a20f6c0a68d4f195a016c2d383750fb208221bac223102908261048374829b42c46a783db029a12a43758bbe89bb3ca434843db87b642c46a78cad029a088c22886a109522efc4408557022a14b21edd0b1195a088c85885a71a9e12a45df883d09e605341ed8c78841b1aac756811b110105362548d4f177e169c0a6883d1b8a2dfc656414d829a169c04a8859071905362548d4f0b062efa09ac5b90d9e126c00b800100fa18346ad86c91422083409a82dd029904d63b684f302690e4e10c807d0b8109ce1ae81f5840e09cc794884b22950716103822682bb19647df86bb22ae040425481c503ea451434f82e102b907d6396858509b9071635d84a922ae040432c822b038a00c4151872d04e60e4c0fa440d85fe189c38343fd89e20ff420688d8894709a448a4473819236721f4c00507d211cc72d43e9895e19fa03bc25300ed01a62658068836b22bc60881b507d1117617d8e4b1c3633c47bd8d80886337dc2518dfa881748bc468433d856a1a42174c6cd05d108462d3833d04210d261ad912f0b4e22b425f840b0692124450443e787be0864108429788ba0f9c14b80fd0a2e10c2282c2d904d23e0c30f836310fd12266a78cad115a0fdc2604435900e169c21a848888bb))))) (q (q (q (ReplayFast.packedGroup 6 0x70404a859318561bdc0328312809f0f5c071802119ba060c0ff819d031e37d200dc02119ba040402783d7017a37d428384551d2a017c08c8d21003635c40588f1880373ae42d680950376210400d836d04de444200dc3d709623adc20c8095005a006c08e811b0a52159c30a40bd804204e2027cdf7017a008466e81010106013c6fa8d8d10c502f66fb802119ba10ec09c8df51bfa141c05e8d21029637ec8bf87870f163bbc3a88f190a7635c403e914682970c4c36e851512ae01f400082b91a9e253a05ecdf7078e008466e8067039e00fc0438101020a052c6fd81c10326340c6cd80bd0a463f5c39d82db1bd607f417941938a0e1e2c3a885910a71052e8c08eb322fd04660108cdd02021064041804d0a36013c6e38b6b0a2237d42838221129d03de22d81610042337401f810101ca06b40c2858f1c26076424281390e9a37d4798917f1bee115407b405f8042337408080f7092237d428383d709623adc20c81190dd633940a584e5022a070c0c9805f0e6d058660480e300e1052e0108d7f099e0ce208cc53f0042337428f85531a4235c40d7854881ef0f5c2588eb70832421c74f84e109be226c2d6857d22c615c435583570326149a03cc0791b32124c0cf8d9480f30f5c25880e901ca302464184551d2a2a6c9058eb7142101c66fc855f004233746048039020212a4038807909be138c21d80750e161e1478b879f2302348408c8c370aba37dc2188dfd01ee109c0d281c90a461c8c6f9862905310466254810109c6008466e8df50a0e45fc6fb90871d3e371408c8d990b1e253208cc6190d0602540808fe3051a19746ff84a70ca21b841908df280f312a40108cdd0072040424284930922320c6fa844b00ea01e4385817d030a060c3b88f171b3235c48c088b303e6348414683a5077e0ecc3818def1be60cdc13181b906ee1b846ff40718042337460480710992124428a8df50896141c49640718b1a008466e8c0900723d0c38587111e2e07dc3a891811a4201c47328df480e3163460480211d2230dc6e2807109aa20f42d3840e80e33a4429f855f012a008466e80390202052c6fe84511bee10c418085691bfe06e40af8df280230044037ce931811004600b802119ba00fc080807101c601e401b84850e161c3438887851fd63bbc3a78f591bde00446b88f190a06082c7f0806f095e008c34782d31eee06941d281e503ae3662037c02119ba041c08081b51e52422415183370c5a222c0d28160802337bc02d802119ba06c40378dff036a12846fb8119078a00441d78c66836b37fc2e3915d186e37e40da8df7220e3a6a0dac3cb023101be08084af0d1e0aa41698f7711660e942c6806f1b3106c610c8261050906861e88be51d3d067604a802119ba00fc01b8079090a3a7c0da853f00ba35c20cdc101092a3e320cbc7950ea906562918dfc831f063c21d83d109623adc20c80210922421c44d85ad041a3e742f9418f831e124453e418f8876040474884910aa6458c88f405d804233740c181070e163fac0b18101036606c46fd8df309661ccc35c805c82eb3484098c1a9004233740828063030a039401f808d02020f8415f87351e423ac42c68f3d1dde1d341bd8131090a121c2818df5009e115c208911f078a37ec0ba870483030f84690413f80421ebc66e410f804233740bf8107021e3a9c60481391be904f6080888b0952008466e87430c8204f46f7872d054e0c0a09ec02119ba041c0d3874302c614fc080888b027a37fc07681d91d2237d40108cdd020e0424753858f0e5637ec3c2851f1bee1294681413d85520ad46f780971be504e61e8804f08ae2fba087c02119ba04240748f1b03fe37ec6fa851f1d2237dc29f84450c1504260d3802119ba041c6908109181203a42ed81ff0e8637d40b1810d8a7e3a42084c0211a4233740838e931bea3a9c058cd450e55025e0768fca80b345fc85f8ea680af040404986351bf6008466e8007095e366428e80ed035a35c40bf854103b246d42f74051809e0f0a025c4491bf900f601e84428043025c27780571bee3a4c60484451d26302401085e71906016401b870b0e223c5c3a8804b0a06014409f404b8096163429c405780b2040417b805700b200840388e9b0d922d9c28580b1100a3fa412d40b180ae00845b3850b1d361b2402c84a1062a1d5a02bc02100ae179c6414057821a34840878d7100ae10ec22989231811015e0868d21021e35c40d78103009616340a38f211d621d3438881811b323d0402b8c08812f04ec010c0210342320a010c021076101766f5827f1bdd00860ce8d9900423024025858d03021d347a28057850600da010c02100833a4c6fa4021812e012c080802101c6039c0728c091bde36640f18f41049e130c396828080430f7c0be80211a42065c0208057181101066b8804100961634225807905e200dc2428df90e2212a43a781811b32164c2b286cd23c6458c74f852480af13bc211402180960d7c020817d00ba1e2c38e8057013e37dc24284871bf23a7c29f81971ae206bc010405d82fa012c2c68eb10e9e3ea414f8d71031e366202bc3c7087a01042c6917f084245dc6fd84a51bf2164c6ff8d99053e1d2c79e8159013e37bc242827f19c237aa025c05d07d210ec09e8df500960ffc0be8057090a124c641804100f230242118d210162) (ReplayFast.packedGroup 6 0xd46fa802119ba141c01e8515009600442c7855f039e165457c403d803637e404680351bea004424f81ad008200f4604802119ba141c1e4843b08aa08c46fb4041815e00d40208c09009e3024028cdf500423374283844b0a2a24b2027c02119ba00d46fa8045002210ec03a87110ea2163c7314041803637e401a8df5079200440108cdd008210ec22a88791bed01060278d210022157c00d802119ba01440838d7103860104390817a80a3013c69080511bde093c6e380b9015e00d46fa8011035a006c6fc802119ba04040298deb05320a6c0fe8df31bfe0aac0af83a70e9e0244047858d18d20762029c04f1a4201446f7828d006a37d4008802119ba024c0298dff054237cc0e487a91bee01640108cdd02fa06147aa8c8280a7006c6fc8011093e008466e8023074e070c2c68d7102fe032a028c10105260a3c14a8df31bd637fc049815e809f02e4146801b1bf200d46fa83c9004233740228011093e06b4046810507c23f5c39a8793009e30240988c8300a601446f74053809207e400d8df9049e371c0fe8deb1c4e09d4242861908d10146008801b1bf20a4c14782951be637ac6ff858f00ad013e7588711027d01060488101051a037c2578dff05420a6c12a8df2806b00d47498283181100d601a8d71012201040e1806f003637e4008802119ba0404030803901d201d4385878502920a3406f84ab03b501060108cdd1a420104604803901d21daa020c0351ae2006c6fc8175190606642f340358022006c6fc802119ba1504305806e8023006c6fc802119ba37ec008849d1bee00d40208c090072110c3858f170a3e0602020cdfb003637e4008849d1bee11547498df50a3e008466e8507003637e46908105191a0174641403585063024749804b1be900460088283181201040258011809e37fc0088df3035637ec00d8df9011a008466e8101006a302401c80e9088601c438882990e9e1cec02881c7190635c40bf81ff00bd00d60278dff002237cc6fd801b1bf2008466e8101006a018c0298293053237bc39d824f038e371c6b8810702fe3a4c6fe8df50b7a0f2475388310efe1cc2031cdfb00ce37dc03182c4806b37ec25d802119ba03940768c831bde1a3c6fe824f1d2607ac6e385d1191a37d47bb85bd006a141c4a74053809e37fc0088df30356006c6fc808d02021e843a480511906012475f81ab003637e404687a10e9201446418f350f0240cc04b858d1bde0e9c22b8dfd00a637d2028c1ab004233740c2809703ae37bc1d28158809f00446f981ab003637e4046802119ba0a840278df500d6320c01f80e500a201bc038c06100e101460108cdd00d6320c07280111be60a840d58dfb003637e40468051181201842228f351bee176c16240518876013c0288df480e33b8c221406b809e017e02a8df4809f00446f982a10356006c6fc808d004233741ef8507007a302402780671bee012c28a845510dd01762438200809f012c00d8df9011a00446f981ab054200f4604802119ba141c1ef804f01ca03b46418def1bfa014c3be8785087e37dc22a824f1b8e174428a886080a7006c6fc83c900423374283804510620fb42de848500a6371a027c01b1bf202340d582a1007a30241e4802119ba141c0228f350f020fb4242848701de320a01ec061089603a4771803c802337ec00d8df90042337408081cd095a1b046f580111bea011428383c9009e3024030844b01d200f4385870d1e8a1e4438483ed090e320c04786351bfe04dc3db81a7035214fc6b88d2102f604541c583cc809f008466e80111bea141c6fd801b1bf204040278dff0e8218d46418091090e08040838d70809f008466e80111bea01146fd81cd020212b43608deb039e006c6fc829b009e1784048808f1ae2068c53d8c830f76121c38b404f9bde37ac14d801b1bf2186c31b802119ba37d42838dfd08921a140278df708aa14543188afe809f10fc2eb8800802301bc141802119ba37ec0e68101095a1b0402a8c83030a0a040088dfc8037008400d8c8300be0124035804f1bea125422981a0809f01c40be806b07ae12c40278d7100ba37ec0d9802119ba041c00d8c831d4e1cac7f581630a7e124c23d40718036320c7aa805e80d7006c641805f009204040358493014901ae02e8dfb1bee008466e804f1ae2041c00d8c8302fa01640cd8df480bf01746fd801b1906116c604807101d603a46f78d99092601e40298df7088a067c0108cdd0bce03546fa8507066245fa02ec01b1906124c259802119ba013c6b881070036320c080805d1bea02a405380ef02fa007c6048ea703fe11ec39580ad0a7e1f9202ec01b0336320a027c01b1906124c6ca801b1906013c6fd849308b606446cc80ef181203a4038404f8aa606648b3401b8042337401f801b1b3203940c280f71bf612a40278d710aa63a446fa850700ba34840828ca3040216342428c2b0d8a1d4a02ec55304ae45c2027c01b1b3203dc6fd802119ba061408381a70212072c027872f1d4e043c6fa874b1d223c24035404f8e9a04f200dc0950042337400d8c0901c6013c6fb8445006e017c6b8818303fe01740868df480bf006c604804f1bee111401b87110ea21c34384870b0f0a116c0b08dfb004233742a98e911bea141c1e38d9b0a763254418404f88b6006c0b08dfb020230240278d710c2a)) (q (ReplayFast.packedGroup 6 0x3274006839d12be0ea409240078b263aa40288219003e133c26a84c721620174022804d000e0ad400b806106ba028487c805900c72f7c7a7884880b325fc468859d00b101861d9836300a239e475481cf003e005c02f80e1073a0eac284908d10cd017e00b880911a2225418f88b0809b01141d981bf0d220a9c085835d0e6d011602f801f09aa131c45c8051009a01140f283bf06b61a44030807310d2059a030c88f1d961f743404045808a13541b08ea90b3e0282022c0511172131c73c84cf1d52007c1ae824900c622cc1ac8b8f0d521c3c070850f0092011202fc4c709aa22e4754801f077a0cd4845880701423dcc1b0824911662e3a02ec3d522b501467ce85d10b961a9434f859300a1016631b81e711a2102c30f40519d361492027c0cf01a21a0200fc4cf003d01264a4809d11d5007e024801f0d1e350200fc049003e4854027916302e211dc45e404f898e44f2024c01f0b4e27b402484db227a169c90a916302e20d4433e4049a042012400f8ea90b4e18cc13785c91d260d6c025c3350ad5012690a8434803f169c2e485a70b9613542d3801f0ae2107427c8048803f07d432d401d89ba4572009ca510bda2c6a007c35d003a003c23a801309ea071400f834b00bd003e030800f003a012c00f84e708de01440318059046a134c02b80e10daa013a02bc38b171d013e237805100ae133c265855f00ba013a031c2071ee5003e0258051003a007c10c84cf00be0d6c279834b001e08d42ad83df0416055c41486bf01c235fc09081871dfe405c5354061803a012c00f83470f6a017e2658b4b08fa1262025c04b025642441cf404b803a088c7b984f9061600741128eaf0fb20e7c0b9855b06b211bc0e688bd067a1ba200ec01d09ea172c2e887f30d4a1a9c34f85ab1d5e1ca40b98c370ab50076025801d002711d43e080130c6205c432e80f8803b00740a2848d01f2014600c8d610829007600e84cf130e014416380f902e23fea028c04b06ba007426789870d22014402f80f9056609647aa86730931017e0b88b3f023d01462698635056a15640b880f8809f25fc326804f168a2c6a00ec04b012a11bc23883470aa60164028801d05d61d7c1ba8053039a223202cc347012a1a8c1ac81cd117a0164029869080a30d1c237809500a201762c180598dd222f45fc4051a12e0d1c0ee86ab05ca0bb402840578b0a0514374405183ba11c426582032209013e7c38b808097012c23a83471ee609b4049858301f1012e1a88ffa809315542e4849110310116389887c806b19a432983f90d8600d2020c76f00fd00fe3ec86e6807b03541c981328073055408b83f0806f01f436940358e020b8c03d40318d4a171c289401f8062007c113402386d21adc31d834e80430af430c80010d19006e049801711a222547e288b1243e118c2058e2c802301947d9400d807a3024028803d181237f40068d2100aa320c227802119ba04146fe8017007a302401b870b1e2e051c8ff81b71be637ec2f0825c801b00d474d84ab1bfa005c1e7802119ba00f460480390022366400d8df9011a04040de851f089e3f8c6fd86d9051a127c01f8df3037200340118def01d63e2a006cdf31bf600d475b8dff220e1be437085ad001a038459c403f806a12ac6fe8017007a00441908d98807b3a4c010851519ba37d4283803508aa0404041804d125a007c22482030db62dac4ab87d7129d00d60088d99003637e40108cdd1bee127401a803d02fa00fc7498df50a2a141c68187871bfa1b6477789571d4e01f4081902e807f37dc60482970042337401c801b1bf23f1c6fb403d806a00446cc803d0b2637ec01f801b1bf2008466e91471afe107c6b885410e7100fe0088d99007a164c0808035037a07b44478021028233746bf80c4807b00446cc8035037a04040f74035807a00d40108cdd1a42041400d8df91bee0f2c24e806700223664046804122ee011439a87931e7a119c234853f0c3201246fd85411ae2012c0be8191190600fc04f80e70dfe37bc0fc8267196237aa025c0111b3206ec21d8d0f02ed01266fb801b1bf20f2c24e8d21006a010421480450e6a1e4c234861908ce14fc79e8f090ba600f40088d9902020704025873b1bd6013c02480531be6015c6b8835b0ef5015e0088d990042337419d8e4f203a320a029c4bb0dde44ea027c0111b320704080873b1bd6008466e810502fa014c6b89011009e37cc0f48d4c80a705f40088d99004233740488191106a320c6f7803f01ce027a027c0111b320704080873b1bd6008466e81051c9a404419b8df3056a3f0a025cdf7003637e41e5849d1a4200d40208195085101260088c271b31011600d8df91bee348401a804107961274214802119ba041408080a31f5247fc6fd8d711be6024431a81948083008466e8105003637e41e5849d02021e1c3c587931d6211a490780a31f5247fc30c82fb1bf635c46f980910c6a0d140c58c7306aa1bb4156403d9a4237dc00d8df9004233746048039055e01048bb403580423374690801b1bf237dc24e8485006a37d42438c83007a302422f80451d4601063c5878f1d621c5449483c0807b008466e8105003637e424e80111b3201243b180f102fa35c40d7843d1d4e10dc3954035890a37dc0088d990202015464180351812115c2968593223d00d600d83288023) (q (ReplayFast.packedGroup 6 0x32544c080130fae04d42dc807d0c1a0ee415240998132028665b80a281331abc1ae803702b5004e3b08643014202643648099012a0ae40708a1104521b3c0098f6114a1028607085fd0133088464a85c116a20b7c05340958b721b3c04a80990fae000403e860d05ba011c0ae853301421f5405640a181321f5c000807d05ba05742dc860d008e18241dc8142812b025404cc761057102562dc80950fae325400086090c1a2e843ea8046812b1d8407082dd02b9024e1c084f681230b34047816480f70cd40f88db10b8a056c1b940638da63764057405d8c5e1da431940538e26331a022c01b0d8e13b446380630ade22f402e869122ae01ec2e485d1008a1a9c0a88053064d01ee03184ed118e22f4348863722ae201c769809100f60b9484684050b02165c2e3807f012a252203dc0630ade01ec0494095930a387c4b140938126006c031856f0122360c465409389da018c46388bd22ae02448589185014203d407f851702a213141b0916b1ae9014e02982388123018c333875c80c7018c3e3801b02d5023e00b808f01260262031c0c309da137c00dcea90102487c048836300c6132c00d85a50e3d018e90a8c7100c6380c42840918102024463880810122034406184e280c7217c03140918c7a132c00dc0811d52485490f80950036018e00b807f0432018a040c09101021742048c091010213ba048cea9043202441ae80bf0e260be205fc07d0a8902460418f4f04bd020e7a789148103032420383f7010202442d588290105024620383f70fda1b1c3de815109fa0cb429482370769020e04186c7080e0fdc3f685ab0d56020404882171ed602fc2a74083805a020c20383f70fda0204067809101c60e5c3dc40e38d8e09b449540c98106020406780910d8e03244954083880e0fdc3f684330b4a020c1b840cf89b2087a040c40707ee1fb41c780811132085c0488ee681030e541c283631d52100c20384010d8e1a9443b85a70b8e054403f85290abe16041da808106220adc1d48acd15a22b8c1b58abe81970d743899016818f031c06480c30719031665691ee817b0ae42f140b99eca028a058c4fd025102be1238609091d02b62ea903916f902a61c1897d12e218244bf405b80b63fa2053cea914c2038430686090bfe28bc52f85fd14b5029648280e081473aa404b409f881a010204bc915012e243404f87d6814313b41db409f800217fc3068609121e00842fe8912812f245404b807f043201d417988ef0d2e00da04bc07511de01f436986b1121e00ec82889090a6a0082012c00f0612104c20486bc8043008449b809f1266025c49c8cad0446009447884410061027e11080a1013e24ea050c0a10b72028a050c07d16a223c204bc0971276028449986090147011c1ce893c8143025c49d80a10432151403e8dd911e1028601089370b4e025c49d804d125a2ff404b893b0eb2025c49d87cb073a0c8c49e40978a9600961c88021004a24da010c021012e401c49e4097812e246405085b90dbe00c405190b91271028e05180a10b721b7c0188097123241ac31b86450d2224d41268f9c814702842dc86df0062008436b869f2451028649980210442027e6ec854a812f382c010c0970c3224ec000809f0a8a2f8c10c812100fe37041af892d1586008414e409f8c32011c216893c812f186449d8001012e24f4023854517c60864119809d8f1a01fa04bc61908590086010890706ba01bc46e4021800e24e41348e7b11e23b4c010893a80cf0da41a783ab0582019a048d2150911020e2d8823c80ef3e7403b407b8806143203cc2611ced01d635980339bb2086403a403191e224cc03c8ed3010600c403d83df00661024048807d073a2f8c4e5812d160902464e4909b160501ee1ae807880670d741ef803300fe088c216807f0b8e0b94443840480670b9459c89c915ea2cc4853845b0c26426c5818ced09e6157c4d78b4512fd00c649988f10b923b4c2d580330142174410c82f9024200c411940338ba21694041867709d216a434f8ed300f20b94112807b0122396c71b801704860ba40194091849a0914723801700fa00cc59c897f0d6a12dc372407b8cee13a449c8097065e01ec04840979cb60d6c03e8091857a2ada041c079115a48542d382e5218213042e540799da601e449d407b80fa0f6a03cc07d134a3d3c10c8f9d07b501d63ac86d280e31e24656406f825a08aa035cf5307be412c17c406785ae41ac6bd8dd91d86129c0d68e34803b007465640358cd21b0c6d9803480cb19a45ca4061a152048c853405f84420af414582f9030a1eaa02ec4390c2e344a02cc1d51965015e1af835b0c8d014630186071271013e307860712f901366b6807e803f169c56b4007800e107c5e4801e808b17442e485a90981007e267801f211d00ae3a382f8801b1bf44c24007800e00342ca4027a29a172a006c4d5100e001c00f8ea90af215d42bb80a11ee6003434884db004e037c31a86630056083c0bb8057197e0d82015cea90aee00ac006869109b615d42bc802701be0acc5e08335224e0d6c10c8f4f1bb22862015c01f01c1009e2678ea90aee028400f800d0d220064013802b009e208c9158410801b201c00f84cf1d5215dc0508f730aea15e48618007056e0b1c45e80f30636024402f807f01c20934127824305f6386c6c08db11852) (ReplayFast.packedGroup 6 0x33a402a401d805e263402c809700a625dc3f8803f003a020437382d50d460bd409083fd1b85020620d88eb12921f4c4b683dd02ae275200ec03f005e26343e9896d00b2025c0298977074a1fc44ab80850106106c00e8531066a020449d408580b2025c17280cb120100fe017898d0fa6016404b805312ee0e942d3803f01060b9419a8ce90039020e01786e7131900fe017898d00b2025c02989770b4e1fc427987df007e457c0b789e080b301644c2802f08fe263202cc05300e225da029c33f0b72014c1ae91ef0105014e4ab909311d500be029898900b225dc017805f11d500be017806586ba025a02cc02f012e0d74029898911d60154089806f12ad01561d285c50f55014e0178097074a003c4a48053000e25b41ae88eb009217144ea818d02ae1c4c279814d0ab5014e4bb802f012e088417c835d04421c4c27990e280a347bc7a7402f86ce0b647c18985005b3d3c10c80c4803b04ec0f885c500a5002e28c8688801303240168009006e1ac43f0800b00ca002c0648009006e1ac43f085e500b201fc10c8e6e8017032400485e500fa002c3eb88c28017032400480370d621f84016863f00261f6a004c009050e00ba004c01d0192002400580951059002e0048833005a032400388270a6e14cc40b890510390026017805106d241ac02a802d0c32002c00480b7016602d432787ad1e423d247ed81470609015606486b305861b4a028c0c9005e1acc369802d074a01543f08c950c0e014404288c303a60572042c075019101b6851875880a3032402a87e1192a1acc369802d00a222fc851804080ab0324016805511ae18041148f6106c60b9a02ac0c9010a15bc5a8807511850076064802f00aa34f4429802d00da0ea41b18087109a196431e801d0fc2325442340878192015469e880d0d661b4c429802d0c060e8c3f0406d805a00bc15b9157057a213202ac0550112022c1a1802e80ab03243678096805b032400087d70192038402a802d0bca234a02cc0c920a200ec44285351145015606480e100aa1a4c01b4055811a022c3114031800e0112016c0c901c200dc35887e10062015401682e50192016400d87da80b30f641f9907880ab1b3c811823b01ae41e2016c02d00aa02240468087011631ac04d8d76805b032407086c71ed6016401680d9072a01b2016c17b1ed609ec312802d22860cb202ccf6b04ee032407080370d621f8417d80ab016e02cc05a8089011a03741ca867518ca01646b982b11a160cac28f8d8880b33ae4831905e80ab032407080010d8e0234045817b1086462c75c8e2c80630214191402f8192015402c8001005e02ec834882c805f032402c8001005e00c405382b9198a179406788d280b3029c01880c90112022c04c82b906b617941208058813301543ed402f8062015405380c9010a026415c802f1186038c2b787e081c7015406480a701320ae401788c3105a1acc01886d30592181c0e9402f814e00c402a802f0132032415c88a9073a000430e87e10c0e24cc6c784d50c6e477c45a4099813202ea067c46b01c502ee06485e500fa00c402a80a7118611ac07340998432029c06480310712038a018c0310131015601880550133029c044808b194e0d6c4264055805e029c0648d8f0176033c000807d0dea18747488e9b00aa1f848cc8098819f029c05d8d8f011a021c04580cf23ba324c25c8cae819f029c6c784af100e00bc042808d01160c2c10880e509063dcc71640bb81920234043875900fe17442488055195d00c606480a7017600dc15c87db014e032405d803705721b4c30780ed019e00cc01840cf819202ec36986030fc200042d6808501fa1b2421980b08177032435887e10d5e1acc34a802f014e02240468d3d01d2208441c880d019e02ea074cd3d01921ac43f080a706fa029c06486af0d2a00bc044808d10a6211444780cf8abe1532017c0a706b6032405380cf0572394401780cf0192029c15c80e901d61acc0768d3d109903b605380c90da6000430180350fc103ae044808b194e2032074c0c901d21abc72880c90112022c65380331019033e05380c900fa179406786d30d621f841be80e99a7a214a073c6d30d621f82071cc950fc100be064802f0bca033c053808901160d6c02ccca710a500be05380e306be00bc04680870116201c02c80e51ee6324c8b78e2c81cb032405382cd0c3a455c23040599b1e032400087590dea169c30e91990bf601543f0809908ea0162071c0c9014e0ae40178933105a1acc07180010c0e18743f0402f899600ba067c3e5014d00be05380c9005e01f42f284d501ce0394067807e81cf004c06440e5810a145c461402f814e032415c802f0fb5038e36980c8805f032404284d9000e01fc1af90a51b1e088c07e802f01c6000437a85a70c3a0d6c2ae858723320162071c08d010e022c65784b51925033e046808709b20d7c852814d195d029e06780c900fa1f5c42e80cf014e0b94064807d0d9e179436988650d620e3c3f0859f07e6006c4fe40cf902203245a8807510b9032675487ee814f02240458ca7107501663f08087011601640538c81190a33842eb8c8a80b31f8404c80870116324c6708058814f021c2ec85dd195618a43d34099811a021c71e8c86812b0d740ad403d815a1202009c013007a48b416e807d08c900f601e8099012a)))) (q (q (ReplayFast.packedGroup 6 0xbec0ad8bb100161b3c0028f710521005635986d300460d3c1b4801505f6056c4ba40158d0a21ea006c12d1321002e00d80150016007c00686c5001e0064013815b0849009e36780270a6602b2013c15b07a5002e013801500160d82013c81f0b4e1b1490a802905fe009c5e488748053169c3629215004e172443a834d1dc9007e362801f0b4a006c3348c610e02350468883d7005209c43bc8025844a0092014c3a30035007e006801f0022011a00fc7d50037003c070401586ba003400780130036005400780e105fa003c00a80e1242a169c03f864b08f213042c0910880371b3c00d80e10be21f5401486cf175e02b4301853317350056367800d0036003c0708013002a00bc1d1801f175e180c5cd402f801a003c0144015801e038490a85a7002a1b146a78cad074646ac383915d019a19bc6f38fd90162130200ac00f01c21b14338801501a6457200ac00b001e0384006801b002600a41d1812f015e00540318931085500a60098332803f1b3c299803c8037003c0a740198cb23efc01740118a6a05a2006c00f001a0d74005822c801b003c00680e10a860c8a006c0d5043202fc06a80e1064600a400c9215044d002e005800d003e004439383851b5a00c4897801b065e113456c880507b100461ad800d00e6004425f84d08023002c006835b00e600d41af80570072004425784e5080200dc03b40398016003401d84cd07b100d62698288803f002c001835b0016007c3ac800d006a169c679804d0da61acc3588fcd0a6a28ca00fc00b0446002c006801f03be485427e84c0803f00340ef800b006a169c36286ab05de08246f3855123150036005800d00fe00060008546801b015c005807f06b615b436285a70c960334001824a80170d7c007800d0016007c0638fbf0511007e006800b0faa0ae409786cf01521b4a006c001003e003415c83d2801b007c00687271b5a13ac3638385125600e41978092801b003401c800b017a01a436280448073002c26a912f003e036c005836f007210ba00fc00b00920e1400f8577086614b4806826a803f01241c282b90d86000400583331ee213c400f80d480931b0c37986370c7a0d6c02b817900023a2c1bc82b90d0e0142005c35b00960124005807309b60a22024c6cf00160ae4024800507a5012e00582b920f1002e1c2888f225e012c029800b197d014e89783a71b59012e8978dad074e0cbc047404986f20d6c15c804b0cd20004024805500a641a45094055800241a4417405384d215dc0f0405193ee2e345518d571765012e3b9804986f20ae4025837f008e0e8c024404b808e1b0c1bc82b90de619a4024c001024d0116278801e807f35fc18b403788fa07ea017c69105c21bca016c007007613b48cb802d0186137a016c02d0d8a15bc0038045028a3aa401782cf01f6012a017c4ed043e0ed406f81c9154900b64098403000e01141ad8073005a15bc144861705a203ec40387eb10da171c3c1402d870e2322012c5cf00fd003e00784f10a1e0484187400f804a01f41ce80370d62260403e8545043200941ce800f1f3a22244bc400f804a003c03e839d13150096007807d006e00941a080c10ee50096012800f0c5500961ec801b1112178a007c02d004a01f41ce800f03a20872007c025001e001c39f402d89aa003a012c00f000e01f401b869309aa1ffc02384cf062e09f42df400f804a00b4007801d0139003e016807d006e1ac41ce802f0a6e00fc0078013176100fe0098932805f004c5cf400f89e20f8c2198fdf001e054c1c680d11ac2162a016c07d073a0c1a012c0370d620114012802d129a14d4023802f00262e5a016c04500fa00dc358839d0a6614dc1d6802d005f197c31e88a708663e04165831d074100b63678013175d009602280370d5a1b3c278801f004a14dc0238f7101aa0d74287875b012d009602280370d620094009856f172d009600988b6803f3ab402d839b0a21007610c80be801f08fc18c400d865e0242004c009124e0d7c0048927001a1d9c7b2400d86b6025a004c009001e00744a4800d003e0124245401f86ba0024007801d001a261405184a301423d3c703897704323e744bf401d8012261400f8977003a0d7405182d91e9e3e0c1b3821906ca08544c6401d801200744c4801f12ee23ac0378957004a370409080b8803f00244c2859b044202841ae88eb21260be42e1892f12ad00760048985003a25dc8f782bd00be452403288ea803b00244c2800f057a007405184a31cf624048a4801f001a36fc310846d12fd007615e801d1292007c17c87ab05160614017401f8012261410c8f9d04a625fc01086390c0a42da00ec009130a003c4b184630ffa25fc5a78050801300744a4802d012e007c4c48009007e32b410c8051857a0e64017403f92fe26244bb91ef1d890026007801d003e262401f897700123a7c65682ff043201e201fc01f131200b404b805f005f0d744754009801216b42e985a1131a019c4da8900803f003c00f91d9005e25dc5a8868b120100be7488822803f25fc007801d003e25244bb91ef13620be41ef83eb024236344ab401f9292169c65685c904320f7c32d806104e623aa00ec01d0146014400e8071014500761ae801d12ae007c5af8976803b23ac00e909312ed0076096821a801f00bc4c68059012e007400789890fa6) (ReplayFast.packedGroup 4 0x6000869c803b1e2434e401580160054011800f0d3a428c5294015885a008c2d38007004e005401080770eee353c10c83df003a28ec0308f4f132e0d74507401d8046007403b40158d5e003c00a8a4e804700ac1ae800f005a002c009802f0a42008c35789bf123d008e0098022805f0d7c015402d8026178a015c013001622bc15d8500805305cc8b1401b8c1e00841ae801a803f37647a7802a802f3dc40084013801e004c4448221002e084c17940138b72003c00f84d50025005e1ae8016800b001447c40118052151c010801f01c24854008804f0bd214bc1f981111afd00a600f80e10b4e01343ac839d004214d400581888023008400f80070022007c0168007003e008429b879b11ee009e3578032803f009c00f80210c1a00a429a800b07f500a63069068804f007c010860d0935008e0058978803f008401f90ed11f1006e2d380411bce027c6a78223032d00662d382ff00ba0f446a74017801e056a002c2fb02b6001448f40158c1e1b4a002c2fb0d9e001400a800b0522005c3ff807a802f002c3038f71004100561488015000a174c359801705f6056c35986d3061a133c7b88251173d005e367822e800b005417d815b12f241a417d80e1002a001433486c3001616b448e8cff07460d4c3794005802e0bec0ad8bb11282)) (q (ReplayFast.packedGroup 3 0x1f400080428007003c01580228003008c00e800700060d7c00085a7002a236c03540018046009c000400780020e74011800b00da01f400388fe8017008c3ac821900fa00742d380010d5e005430780210eee002c00d801904c201ac1428033057a003200dc01b004600742d38025100e183c01080291139006e00580230eb2086403e801e8017008c00e85a7004a201c3078021113a001c005816d0035007621680018046007400780008057151c34e401d8046005429a80211a9e002c00380770432201c1fb92150b4e009400e87791302262c3018544803b008c005800f0d3a086400e8dd914350076011800f0039) (q (ReplayFast.packedGroup 1 0x42001c0010006003c00840038002000c009835d001e15848414007801e0004008921b09ae005c6bf85eb06be09e406a4003a32e000601180750006) (ReplayFast.packedGroup 0 0x3aa40048003000e004c000800f000900060078001014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33244 : (runProg 6 (evenMask 217) (s33244,get4 s33244 0) p33244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  intro h12 h22 h26 h28 h30 h44 h46 h54 h61 h64 h76 h84 h90 h94 h104 h107 h116
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u86 := (R u22 Z1076 22)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u108 := (R u44 Z2242 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33244 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4099,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z825 1),Z5049,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1750,Z6795,Z1750,Z1750⟩,⟨Z2669,Z7599,Z2669,Z2669⟩⟩,⟨⟨(R u84 Z186 84),Z4506,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u22 Z1082 22),Z5521,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1922,Z6959,Z1922,Z1922⟩,Z2877⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4811 u12 12) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1358,Z5669,Z1358,Z1358⟩,⟨(R u121 Z2128 121),Z7162,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3321⟩,⟨⟨Z654,(R (R Z4897 u12 12) u76 76),Z654,Z654⟩,⟨Z1584,Z5784,Z1584,Z1584⟩,⟨(R u107 Z2439 107),(R (R Z7360 u28 28) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4339,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R u22 Z882 22) 26),Z5436,(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨(R Z1787 u43 43),Z6833,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7659,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,Z4584,Z288,Z288⟩,⟨(R u7 Z1149 7),Z5572,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1993 7),Z7002,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z440,(R (R Z4833 u12 12) u76 76),Z440,Z440⟩,⟨Z1386,Z5695,Z1386,Z1386⟩,⟨(R u107 Z2234 107),(R Z7217 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3384⟩,⟨⟨(R u94 Z695 94),Z4963,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1604,Z5844,Z1604,Z1604⟩,⟨(R u57 Z2524 57),Z7427,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4376,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,Z5459,Z969,Z969⟩,⟨Z1822,(R Z6883 u116 116),Z1822,Z1822⟩,⟨Z2831,(R Z7716 u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u7 Z317 7),Z4688,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1202,Z5609,Z1202,Z1202⟩,⟨(R u104 Z2059 104),Z7062,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u121 Z3048 121)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4852 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5714,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2310,Z7259,Z2310,Z2310⟩,Z3443⟩,⟨⟨(R u71 Z740 71),Z4996,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,Z5866,Z1649,Z1649⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7476,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4452,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5492,Z1023,Z1023⟩,⟨Z1877,Z6901,Z1877,Z1877⟩,⟨Z2857,(R Z7780 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z334,(R (R Z4743 u12 12) u76 76),Z334,Z334⟩,⟨(R u57 Z1253 57),Z5642,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u104 Z2079 104),Z7107,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3231⟩,⟨⟨Z620,(R (R Z4880 u12 12) u76 76),Z620,Z620⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z5767,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨Z2403,Z7307,Z2403,Z2403⟩,Z3521⟩,⟨⟨(R Z784 u12 12),Z5030,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1713,Z6742,Z1713,Z1713⟩,⟨(R Z2634 u179 179),Z7540,(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4116,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5053,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,(R Z6808 u28 28),Z1755,Z1755⟩,⟨Z2677,Z7620,Z2677,Z2677⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4516,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150),Z5526,(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1101 22) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6969 u116 116),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z398 1),(R (R Z4816 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5681,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7181,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3327⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4901 u12 12) u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1589,Z5788,Z1589,Z1589⟩,⟨(R u107 Z2446 107),Z7377,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4344,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5443,Z917,Z917⟩,⟨(R Z1791 u43 43),(R (R Z6846 u28 28) u116 116),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2761,(R Z7671 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R Z297 u86 86),Z4627,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u71 Z1165 71),Z5580,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7020 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u26 Z457 26),(R (R Z4837 u12 12) u76 76),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1391,Z5699,Z1391,Z1391⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z7228 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3390⟩,⟨⟨(R u7 Z710 7),Z4972,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5852,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z7437,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4404,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z5467,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u44 Z1832 44),Z6887,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2840,(R Z7735 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z321 71),Z4700,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z5613,Z1217,Z1217⟩,⟨(R u104 Z2067 104),Z7075,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z4857 u12 12) u76 76),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u94 Z1475 94),Z5738,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7275,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3469⟩,⟨⟨(R u71 Z748 71),Z5000,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5871,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7495,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u22 Z1032 22),Z5496,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1894,Z6919,Z1894,Z1894⟩,⟨Z2862,(R Z7801 u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4748 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5655,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z7122,Z2083,Z2083⟩,Z3254⟩,⟨⟨Z629,(R (R Z4885 u12 12) u76 76),Z629,Z629⟩,⟨Z1560,Z5771,Z1560,Z1560⟩,⟨(R Z2423 u43 43),Z7311,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3546⟩,⟨⟨Z800,Z5037,Z800,Z800⟩,⟨Z1726,(R Z6762 u116 116),Z1726,Z1726⟩,⟨Z2656,Z7556,Z2656,Z2656⟩,(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),Z5424,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,Z6818,Z1760,Z1760⟩,⟨(R Z2688 u20 20),Z7635,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4541,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1135 7),Z5530,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1951 104),Z6976,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R Z4822 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1370,Z5685,Z1370,Z1370⟩,⟨(R (R Z2186 u108 108) u122 122),Z7195,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3355⟩,⟨⟨Z680,Z4953,Z680,Z680⟩,⟨Z1594,Z5829,Z1594,Z1594⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z7399,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4356,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5448,Z943,Z943⟩,⟨Z1797,Z6857,Z1797,Z1797⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7688 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),Z4644,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5592,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2016 71),Z7026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z4842 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1427,Z5703,Z1427,Z1427⟩,⟨(R u44 Z2253 44),Z7232,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3420⟩,⟨⟨(R u7 Z719 7),Z4981,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u94 Z1634 94),Z5856,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2548 121),(R (R Z7451 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4416,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1010 84),Z5471,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1845 104),(R Z6891 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2849,(R (R Z7752 u28 28) u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u71 Z326 71),Z4716,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,Z5630,Z1228,Z1228⟩,⟨(R u104 Z2071 104),Z7084,(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u44 Z3079 44)⟩,⟨⟨(R u107 Z535 107),(R (R Z4863 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u94 Z1481 94),Z5742,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2334,(R Z7281 u116 116),Z2334,Z2334⟩,Z3498⟩,⟨⟨Z761,Z5008,Z761,Z761⟩,⟨(R u65 Z1692 65),Z6716,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7513,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z4474,Z141,Z141⟩,⟨Z1067,Z5500,Z1067,Z1067⟩,⟨Z1902,Z6925,Z1902,Z1902⟩,⟨Z2866,(R Z7830 u116 116),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4801 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u26 Z1296 26),Z5659,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z7135 u28 28) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z641,(R (R Z4889 u12 12) u76 76),Z641,Z641⟩,⟨Z1565,Z5775,Z1565,Z1565⟩,⟨(R u107 Z2428 107),(R Z7322 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3606⟩,⟨⟨(R Z807 u76 76),Z5041,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1736,Z6773,Z1736,Z1736⟩,⟨(R Z2660 u116 116),Z7582,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4328,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z5429,Z864,Z864⟩,⟨Z1764,Z6823,Z1764,Z1764⟩,⟨Z2719,(R Z7646 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u22 Z261 22),Z4562,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u7 Z1143 7),Z5548,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z6992 u28 28),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4826 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5690,Z1379,Z1379⟩,⟨(R u107 Z2228 107),Z7206,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3373⟩,⟨⟨(R u94 Z686 94),Z4959,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨Z1600,Z5839,Z1600,Z1600⟩,⟨(R u57 Z2509 57),(R Z7413 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4367,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z950 84),Z5453,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1814,Z6868,Z1814,Z1814⟩,⟨Z2826,Z7697,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z312 7),Z4660,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u22 Z1184 22),Z5597,(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u71 Z2022 71),Z7056,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z488 u76 76),(R (R Z4846 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1459,Z5707,Z1459,Z1459⟩,⟨(R u44 (R (R Z2264 u12 12) u43 43) 44),(R Z7246 u116 116),(R u44 (R (R Z2264 u12 12) u43 43) 44),(R u44 (R (R Z2264 u12 12) u43 43) 44)⟩,Z3427⟩,⟨⟨(R u7 Z725 7),Z4988,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1640,Z5860,Z1640,Z1640⟩,⟨Z2560,Z7462,Z2560,Z2560⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4428,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5488,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6895,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2853,(R Z7758 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z330 71),Z4732,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5636,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u104 Z2075 104),Z7089,(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨Z602,(R (R Z4867 u12 12) u76 76),Z602,Z602⟩,⟨(R Z1499 u125 125),Z5750,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7296,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R Z780 u12 12),Z5017,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1701 65),Z6724,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,(R Z7525 u28 28),Z2620,Z2620⟩,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4494,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1074 u86 86),Z5511,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1914,Z6939,Z1914,Z1914⟩,Z2873⟩,⟨⟨(R u71 Z366 71),(R (R Z4807 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5665,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7150 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R Z3263 u125 125)⟩,⟨⟨Z649,(R (R Z4893 u12 12) u76 76),Z649,Z649⟩,⟨Z1578,Z5779,Z1578,Z1578⟩,⟨(R u107 Z2434 107),(R Z7341 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3611⟩,⟨⟨Z811,Z5045,Z811,Z811⟩,⟨Z1743,Z6786,Z1743,Z1743⟩,⟨(R Z2664 u116 116),(R Z7591 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z827 1),Z5050,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1752,Z6797,Z1752,Z1752⟩,⟨Z2671,Z7606,Z2671,Z2671⟩⟩,⟨⟨(R Z189 u76 76),Z4508,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u22 Z1088 22),Z5522,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z1923,(R Z6961 u28 28),Z1923,Z1923⟩,Z2878⟩,⟨⟨Z387,(R (R Z4812 u12 12) u76 76),Z387,Z387⟩,⟨Z1359,Z5670,Z1359,Z1359⟩,⟨Z2136,Z7174,Z2136,Z2136⟩,Z3322⟩,⟨⟨Z657,(R (R Z4898 u12 12) u76 76),Z657,Z657⟩,⟨Z1585,Z5785,Z1585,Z1585⟩,⟨(R u107 Z2440 107),Z7364,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4340,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),Z5437,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1788,(R Z6837 u116 116),Z1788,Z1788⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7661,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z294 u86 86),Z4587,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1158 71),Z5574,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1995 7),Z7003,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u26 Z446 26),(R (R Z4834 u12 12) u76 76),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1388,Z5696,Z1388,Z1388⟩,⟨(R u107 Z2235 107),Z7220,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3385⟩,⟨⟨(R Z700 u110 110),Z4964,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1605,Z5845,Z1605,Z1605⟩,⟨(R u57 Z2525 57),Z7428,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4384,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),Z5461,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1826 44),Z6884,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2833,Z7720,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z318 71),Z4691,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),Z5610,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u104 Z2061 104),Z7067,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u121 Z3055 121)⟩,⟨⟨Z493,(R (R Z4853 u12 12) u76 76),Z493,Z493⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5716,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2313,Z7265,Z2313,Z2313⟩,Z3445⟩,⟨⟨(R u71 Z742 71),Z4997,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1657 u128 128),Z5867,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7477 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4456,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u22 Z1024 22),Z5493,(R u22 Z1024 22),(R u22 Z1024 22)⟩,⟨Z1879,Z6910,Z1879,Z1879⟩,⟨Z2858,Z7784,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4744 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),Z5648,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u104 Z2080 104),(R Z7108 u28 28),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z621,(R (R Z4881 u12 12) u76 76),Z621,Z621⟩,⟨Z1553,Z5768,Z1553,Z1553⟩,⟨Z2404,Z7308,Z2404,Z2404⟩,Z3522⟩,⟨⟨Z788,Z5032,Z788,Z788⟩,⟨Z1717,(R Z6746 u116 116),Z1717,Z1717⟩,⟨Z2651,Z7546,Z2651,Z2651⟩,(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4120,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z5055,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z6811,Z1757,Z1757⟩,⟨Z2678,(R Z7621 u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4524,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150),Z5527,(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1102 22) u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6970,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z405 1),(R (R Z4819 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5682,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2171,Z7182,Z2171,Z2171⟩,Z3351⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4902 u12 12) u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1590,Z5823,Z1590,Z1590⟩,⟨Z2451,Z7385,Z2451,Z2451⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4345,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z5444,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u107 Z1793 107),Z6849,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2764,Z7675,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z302 7),Z4628,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z5588,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7021,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z458,(R (R Z4838 u12 12) u76 76),Z458,Z458⟩,⟨Z1392,Z5700,Z1392,Z1392⟩,⟨(R (R u107 Z2239 107) u108 108),Z7229,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3412⟩,⟨⟨(R u7 Z713 7),Z4976,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5853,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2542 121),Z7438,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4408,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1004 84),Z5468,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u44 Z1833 44),Z6888,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2842,(R (R Z7739 u28 28) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),Z4704,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z5614,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2068 104),Z7076,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4860 u12 12) u76 76),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u94 Z1476 94),Z5739,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7276 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3470⟩,⟨⟨(R u71 Z749 71),Z5001,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z5872,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7501,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4471,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,Z5497,Z1049,Z1049⟩,⟨Z1895,Z6920,Z1895,Z1895⟩,⟨Z2863,(R Z7806 u116 116),Z2863,Z2863⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4749 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5656,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z7128 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3255⟩,⟨⟨Z631,(R (R Z4886 u12 12) u76 76),Z631,Z631⟩,⟨Z1562,Z5772,Z1562,Z1562⟩,⟨(R Z2424 u43 43),Z7312,(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3547⟩,⟨⟨Z804,Z5038,Z804,Z804⟩,⟨Z1729,Z6764,Z1729,Z1729⟩,⟨Z2657,(R Z7568 u28 28),Z2657,Z2657⟩,(R (R Z4040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z5425,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z6820,Z1761,Z1761⟩,⟨(R Z2689 u20 20),Z7637,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4543,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5531,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1954 104),(R Z6980 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4823 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1372,Z5687,Z1372,Z1372⟩,⟨(R (R Z2187 u110 110) u122 122),Z7196,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3357⟩,⟨⟨(R u94 Z681 94),Z4954,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1595,Z5832,Z1595,Z1595⟩,⟨(R u104 Z2489 104),Z7400,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4359,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z945 84),Z5449,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u107 Z1799 107),(R Z6861 u116 116),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7691 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),Z4648,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),Z5593,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2018 71),(R Z7036 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z473,(R (R Z4843 u12 12) u76 76),Z473,Z473⟩,⟨(R u84 Z1438 84),Z5704,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2254 44),(R Z7236 u116 116),(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3422⟩,⟨⟨(R u7 Z720 7),Z4984,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u94 Z1635 94),Z5857,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2550 121),Z7454,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4419,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1013 84),Z5472,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1848,Z6892,Z1848,Z1848⟩,⟨Z2850,(R Z7753 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z327 71),Z4719,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u86 86),Z5632,(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨(R u104 Z2072 104),(R Z7085 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u107 Z538 107),(R (R Z4864 u12 12) u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1484,Z5744,Z1484,Z1484⟩,⟨Z2336,Z7282,Z2336,Z2336⟩,Z3500⟩,⟨⟨Z772,Z5009,Z772,Z772⟩,⟨(R u65 Z1694 65),Z6717,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z7514,Z2613,Z2613⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4476,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1070 u86 86),Z5502,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1903,Z6926,Z1903,Z1903⟩,⟨Z2868,(R Z7832 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4802 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5660,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2115 121),(R Z7136 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z644,(R (R Z4890 u12 12) u76 76),Z644,Z644⟩,⟨Z1566,Z5776,Z1566,Z1566⟩,⟨Z2430,Z7326,Z2430,Z2430⟩,Z3608⟩,⟨⟨Z808,Z5042,Z808,Z808⟩,⟨Z1738,(R Z6777 u116 116),Z1738,Z1738⟩,⟨(R Z2661 u116 116),(R Z7588 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4048 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4329,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 (R u22 Z869 22) 26),Z5430,(R u26 (R u22 Z869 22) 26),(R u26 (R u22 Z869 22) 26)⟩,⟨Z1768,(R Z6827 u116 116),Z1768,Z1768⟩,⟨Z2735,(R (R Z7650 u28 28) u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u22 Z264 22),Z4568,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u7 Z1145 7),Z5550,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,(R Z6995 u28 28),Z1977,Z1977⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z430 65),(R (R Z4828 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5692,Z1381,Z1381⟩,⟨(R u107 Z2230 107),Z7207,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3375⟩,⟨⟨Z689,Z4960,Z689,Z689⟩,⟨Z1601,Z5840,Z1601,Z1601⟩,⟨(R u57 Z2512 57),Z7416,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4371,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5454,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z6871,Z1818,Z1818⟩,⟨Z2827,Z7699,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z314 7),Z4666,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u22 Z1196 22),Z5598,(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u71 Z2023 71),Z7057,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3045 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4847 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1461,Z5711,Z1461,Z1461⟩,⟨(R u44 (R (R Z2266 u12 12) u43 43) 44),(R Z7250 u28 28),(R u44 (R (R Z2266 u12 12) u43 43) 44),(R u44 (R (R Z2266 u12 12) u43 43) 44)⟩,Z3428⟩,⟨⟨(R u71 Z733 71),Z4990,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 Z1643 94),Z5861,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2564,(R Z7466 u116 116),Z2564,Z2564⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4440,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5489,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1871,Z6898,Z1871,Z1871⟩,⟨Z2854,(R (R Z7768 u28 28) u116 116),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4736 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5637,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u104 Z2076 104),(R Z7093 u116 116),(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122)⟩,⟨⟨Z609,(R (R Z4876 u12 12) u76 76),Z609,Z609⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5751,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7297 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R Z781 u12 12),Z5018,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u65 Z1703 65),Z6725,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2622,(R (R Z7529 u28 28) u116 116),Z2622,Z2622⟩,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4496,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1075,Z5514,Z1075,Z1075⟩,⟨Z1919,Z6940,Z1919,Z1919⟩,Z2874⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4808 u12 12) u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1341,Z5666,Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7152,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3317⟩,⟨⟨Z651,(R (R Z4894 u12 12) u76 76),Z651,Z651⟩,⟨Z1579,Z5780,Z1579,Z1579⟩,⟨Z2435,(R Z7343 u28 28),Z2435,Z2435⟩,Z3613⟩,⟨⟨(R u1 Z814 1),Z5046,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,Z6787,Z1744,Z1744⟩,⟨Z2665,(R Z7594 u28 28),Z2665,Z2665⟩,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4108,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z5051,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,Z6799,Z1753,Z1753⟩,⟨Z2672,Z7612,Z2672,Z2672⟩⟩,⟨⟨Z194,Z4511,Z194,Z194⟩,⟨(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),Z5524,(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1098 22) u30 30) u54 54) u150 150)⟩,⟨Z1924,Z6964,Z1924,Z1924⟩,Z2885⟩,⟨⟨(R u1 Z389 1),(R (R Z4813 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1362 u28 28) u155 155),Z5671,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u44 Z2140 44),Z7176,(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3323⟩,⟨⟨Z663,(R (R Z4899 u12 12) u76 76),Z663,Z663⟩,⟨Z1586,Z5786,Z1586,Z1586⟩,⟨Z2443,Z7371,Z2443,Z2443⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4341,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),Z5438,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1789 u43 43),(R Z6841 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2757,(R Z7665 u116 116),Z2757,Z2757⟩⟩,⟨⟨Z295,Z4588,Z295,Z295⟩,⟨(R u71 Z1161 71),Z5576,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),Z7010,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z447,(R (R Z4835 u12 12) u76 76),Z447,Z447⟩,⟨Z1389,Z5697,Z1389,Z1389⟩,⟨(R (R u107 Z2236 107) u108 108),Z7221,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3386⟩,⟨⟨Z705,Z4965,Z705,Z705⟩,⟨Z1606,Z5848,Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z7432 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4391,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z5465,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u44 Z1827 44),Z6885,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2836,(R Z7721 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u71 Z319 71),Z4694,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),Z5611,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u104 Z2062 104),Z7070,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z514 u12 12),(R (R Z4854 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5732,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7266,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3446⟩,⟨⟨(R u71 Z745 71),Z4998,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z5868,Z1659,Z1659⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7478,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4467,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u22 Z1028 22),Z5494,(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1888,Z6911,Z1888,Z1888⟩,⟨Z2859,(R Z7785 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4745 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),Z5652,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u104 Z2081 104),Z7112,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z623,(R (R Z4883 u12 12) u76 76),Z623,Z623⟩,⟨Z1554,Z5769,Z1554,Z1554⟩,⟨Z2409,Z7309,Z2409,Z2409⟩,Z3524⟩,⟨⟨Z794,Z5033,Z794,Z794⟩,⟨Z1720,Z6757,Z1720,Z1720⟩,⟨Z2652,Z7554,Z2652,Z2652⟩,(R (R Z4034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4315,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5419,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,Z6812,Z1758,Z1758⟩,⟨Z2680,Z7622,Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4532,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1129,Z5528,Z1129,Z1129⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6972 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z415 65),(R (R Z4820 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1366 u28 28) u155 155),Z5683,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z7188,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4903 u12 12) u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1591,Z5825,Z1591,Z1591⟩,⟨Z2454,(R Z7386 u116 116),Z2454,Z2454⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4347,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5446,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,Z6850,Z1794,Z1794⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7676 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),Z4636,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5590,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7024,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3018⟩,⟨⟨(R u26 Z459 26),(R (R Z4839 u12 12) u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1393,Z5701,Z1393,Z1393⟩,⟨(R (R u107 Z2240 107) u108 108),Z7230,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3413⟩,⟨⟨(R u7 Z714 7),Z4978,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5854,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2544 121),(R Z7446 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4411,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1007 84),Z5469,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1834,Z6889,Z1834,Z1834⟩,⟨Z2847,(R Z7742 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z324 71),Z4710,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1226 84),Z5615,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2069 104),Z7081,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z519 u43 43),(R (R Z4861 u12 12) u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u94 Z1478 94),Z5740,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7277,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3471⟩,⟨⟨(R u71 Z751 71),Z5005,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1680 u161 161),Z6713,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7504,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4472,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,Z5498,Z1060,Z1060⟩,⟨Z1897,(R Z6922 u28 28),Z1897,Z1897⟩,⟨Z2864,(R Z7815 u116 116),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4750 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5657,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),(R Z7131 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3256⟩,⟨⟨Z632,(R (R Z4887 u12 12) u76 76),Z632,Z632⟩,⟨Z1563,Z5773,Z1563,Z1563⟩,⟨(R Z2426 u43 43),Z7314,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3548⟩,⟨⟨(R Z805 u76 76),Z5039,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1734,Z6765,Z1734,Z1734⟩,⟨Z2658,Z7572,Z2658,Z2658⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4322,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z5427,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z6821,Z1762,Z1762⟩,⟨(R Z2691 u20 20),(R Z7641 u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4548,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z5544,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z6983,Z1957,Z1957⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4824 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5688,Z1373,Z1373⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7203,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3359⟩,⟨⟨Z683,Z4955,Z683,Z683⟩,⟨Z1597,Z5833,Z1597,Z1597⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z7404,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3670⟩⟩,⟨⟨⟨Z35,Z4360,Z35,Z35⟩,⟨(R u84 Z947 84),Z5451,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 Z1805 107),Z6863,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2771 u125 125),(R (R Z7695 u28 28) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4651,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5595,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2019 71),Z7047,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z484,(R (R Z4844 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1443 u76 76) u90 90),Z5705,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u44 Z2256 44),Z7240,(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3424⟩,⟨⟨(R u7 Z722 7),Z4985,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,Z5858,Z1637,Z1637⟩,⟨(R u121 Z2551 121),Z7455,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4422,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5483,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1851 104),Z6893,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2851,(R Z7756 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z328 71),Z4724,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,Z5633,Z1235,Z1235⟩,⟨(R u104 Z2073 104),Z7087,(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z540 u76 76),(R (R Z4865 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1487,Z5745,Z1487,Z1487⟩,⟨(R (R Z2342 u110 110) u125 125),Z7293,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3501⟩,⟨⟨Z774,Z5015,Z774,Z774⟩,⟨(R u65 Z1695 65),Z6719,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2618,Z7516,Z2618,Z2618⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4488,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1072 u86 86),Z5503,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1905,Z6934,Z1905,Z1905⟩,⟨Z2869,Z7841,Z2869,Z2869⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4803 u12 12) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5661,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),Z7139,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z646,(R (R Z4891 u12 12) u76 76),Z646,Z646⟩,⟨Z1574,Z5777,Z1574,Z1574⟩,⟨(R u107 Z2432 107),(R Z7333 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3609⟩,⟨⟨(R Z809 u76 76),Z5043,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1740,Z6779,Z1740,Z1740⟩,⟨(R Z2662 u116 116),(R Z7589 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4331,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z873 26),Z5431,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1771,Z6831,Z1771,Z1771⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7652,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u22 Z267 22),Z4576,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1146 7),Z5567,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1990 7),(R (R Z6999 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u65 Z431 65),(R (R Z4831 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5693,Z1384,Z1384⟩,⟨(R u107 Z2232 107),Z7209,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3376⟩,⟨⟨(R u94 Z690 94),Z4961,(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1602,Z5841,Z1602,Z1602⟩,⟨(R u57 Z2518 57),Z7417,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z958,Z5457,Z958,Z958⟩,⟨(R u44 Z1820 44),(R Z6872 u116 116),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2829,Z7706,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z315 7),Z4668,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u22 Z1197 22),Z5605,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u104 Z2057 104),(R Z7058 u28 28),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u121 Z3046 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4848 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1464,Z5712,Z1464,Z1464⟩,⟨(R u44 (R (R Z2267 u12 12) u43 43) 44),(R Z7251 u28 28),(R u44 (R (R Z2267 u12 12) u43 43) 44),(R u44 (R (R Z2267 u12 12) u43 43) 44)⟩,Z3430⟩,⟨⟨(R u71 Z736 71),Z4992,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u94 Z1644 94),Z5862,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2576,Z7468,Z2576,Z2576⟩,Z3914⟩⟩,⟨⟨⟨Z87,Z4447,Z87,Z87⟩,⟨(R (R u84 Z1021 84) u116 116),Z5490,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1874,(R Z6899 u116 116),Z1874,Z1874⟩,⟨Z2855,Z7770,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4739 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5639,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u104 Z2077 104),(R Z7097 u28 28),(R u104 Z2077 104),(R u104 Z2077 104)⟩,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨Z611,(R (R Z4878 u12 12) u76 76),Z611,Z611⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5762,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2347 u125 125),Z7300,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3517⟩,⟨⟨Z782,Z5020,Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z6729 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z7531,Z2623,Z2623⟩,(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4500,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u22 Z1077 22),Z5515,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1920,Z6950,Z1920,Z1920⟩,Z2875⟩,⟨⟨(R u71 Z368 71),(R (R Z4809 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1352,Z5667,Z1352,Z1352⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7156 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3318⟩,⟨⟨Z652,(R (R Z4895 u12 12) u76 76),Z652,Z652⟩,⟨Z1580,Z5781,Z1580,Z1580⟩,⟨Z2437,Z7347,Z2437,Z2437⟩,Z3632⟩,⟨⟨(R u1 Z817 1),Z5047,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z6791 u116 116),Z1746,Z1746⟩,⟨Z2667,(R (R Z7595 u28 28) u116 116),Z2667,Z2667⟩,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4114,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z5052,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,Z6800,Z1754,Z1754⟩,⟨Z2674,(R Z7616 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4512,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),Z5525,(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150),(R (R (R (R u22 Z1100 22) u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6965,Z1931,Z1931⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨⟨(R u1 Z392 1),(R (R Z4814 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5680,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u44 Z2151 44),(R Z7178 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3326⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4900 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1588,Z5787,Z1588,Z1588⟩,⟨(R u107 Z2444 107),(R Z7375 u116 116),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4343,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z915 u86 86) u90 90),Z5441,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1790 u43 43),(R Z6842 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2758,Z7667,Z2758,Z2758⟩⟩,⟨⟨(R Z296 u86 86),Z4624,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1163 71),Z5578,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1997 7),Z7016,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u26 Z450 26),(R (R Z4836 u12 12) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1390,Z5698,Z1390,Z1390⟩,⟨(R (R u107 Z2237 107) u108 108),Z7227,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3388⟩,⟨⟨(R u7 Z707 7),Z4966,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z5849,Z1614,Z1614⟩,⟨(R u121 Z2538 121),Z7436,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4399,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),Z5466,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1828,Z6886,Z1828,Z1828⟩,⟨Z2839,(R Z7732 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z320 71),Z4698,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),Z5612,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2064 104),(R Z7072 u28 28),(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4856 u12 12) u76 76),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u94 Z1474 94),Z5733,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7272,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3447⟩,⟨⟨(R u71 Z746 71),Z4999,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5869,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z7491 u28 28),Z2596,Z2596⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4468,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u22 Z1030 22),Z5495,(R u22 Z1030 22),(R u22 Z1030 22)⟩,⟨Z1893,Z6918,Z1893,Z1893⟩,⟨Z2860,Z7786,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4746 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5653,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2082 104),(R Z7118 u28 28),(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z625,(R (R Z4884 u12 12) u76 76),Z625,Z625⟩,⟨Z1557,Z5770,Z1557,Z1557⟩,⟨Z2415,(R Z7310 u28 28),Z2415,Z2415⟩,Z3545⟩,⟨⟨Z799,Z5036,Z799,Z799⟩,⟨Z1724,Z6758,Z1724,Z1724⟩,⟨Z2655,(R Z7555 u116 116),Z2655,Z2655⟩,(R (R Z4036 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4316,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z5421,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,(R Z6816 u116 116),Z1759,Z1759⟩,⟨Z2683,(R Z7633 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4540,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1132 7),Z5529,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6975,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u104 Z2914 104)⟩,⟨⟨(R u65 Z418 65),(R (R Z4821 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1369,Z5684,Z1369,Z1369⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z7191,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3353⟩,⟨⟨Z679,Z4952,Z679,Z679⟩,⟨Z1592,Z5826,Z1592,Z1592⟩,⟨(R u44 Z2461 44),Z7387,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4354,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),Z5447,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u107 Z1796 107),Z6856,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7677,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),Z4640,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5591,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7025 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u26 Z460 26),(R (R Z4841 u12 12) u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u84 Z1425 84),Z5702,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 Z2241 107),Z7231,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3415⟩,⟨⟨(R u7 Z716 7),Z4979,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u94 Z1633 94),Z5855,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R u121 Z2547 121),(R Z7447 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4412,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z5470,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u44 Z1838 44),Z6890,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2848,(R Z7748 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),Z4712,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1227 84),Z5616,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2070 104),Z7083,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3071⟩,⟨⟨(R u107 Z532 107),(R (R Z4862 u12 12) u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u94 Z1479 94),Z5741,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2332,Z7280,Z2332,Z2332⟩,Z3472⟩,⟨⟨Z758,Z5006,Z758,Z758⟩,⟨(R u65 Z1689 65),Z6715,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7506,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4473,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,Z5499,Z1064,Z1064⟩,⟨Z1899,Z6923,Z1899,Z1899⟩,⟨Z2865,(R Z7821 u116 116),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4799 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1282 u90 90),Z5658,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2100 57),(R Z7134 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3257⟩,⟨⟨Z635,(R (R Z4888 u12 12) u76 76),Z635,Z635⟩,⟨Z1564,Z5774,Z1564,Z1564⟩,⟨(R Z2427 u43 43),(R Z7318 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3550⟩,⟨⟨(R Z806 u76 76),Z5040,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1735,Z6772,Z1735,Z1735⟩,⟨Z2659,(R Z7578 u28 28),Z2659,Z2659⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4323,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z5428,Z859,Z859⟩,⟨Z1763,Z6822,Z1763,Z1763⟩,⟨(R Z2692 u20 20),(R Z7643 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨Z247,Z4560,Z247,Z247⟩,⟨(R u7 Z1141 7),Z5546,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1963 104),Z6986,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4825 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5689,Z1375,Z1375⟩,⟨(R u107 Z2226 107),Z7204,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3372⟩,⟨⟨(R u94 Z684 94),Z4956,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1598,Z5838,Z1598,Z1598⟩,⟨Z2507,Z7405,Z2507,Z2507⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4364,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z948 84),Z5452,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u107 Z1808 107),(R Z6867 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2825,(R Z7696 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z310 7),Z4652,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1182,Z5596,Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z7054,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4845 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1447,Z5706,Z1447,Z1447⟩,⟨(R u44 Z2259 44),Z7242,(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3425⟩,⟨⟨(R u7 Z723 7),Z4986,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,Z5859,Z1638,Z1638⟩,⟨Z2556,Z7461,Z2556,Z2556⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4424,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5485,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1857 104),Z6894,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2852,(R (R Z7757 u28 28) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z329 71),Z4727,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5634,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u104 Z2074 104),Z7088,(R u104 Z2074 104),(R u104 Z2074 104)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,⟨⟨Z599,(R (R Z4866 u12 12) u76 76),Z599,Z599⟩,⟨Z1490,Z5748,Z1490,Z1490⟩,⟨(R (R Z2344 u110 110) u125 125),Z7295,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3503⟩,⟨⟨(R Z779 u12 12),Z5016,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1698 65),Z6720,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,(R Z7522 u28 28),Z2619,Z2619⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4492,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u86 86),Z5507,(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨Z1911,(R Z6936 u28 28),Z1911,Z1911⟩,Z2872⟩,⟨⟨(R u71 Z365 71),(R (R Z4806 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5664,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),Z7146,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z647,(R (R Z4892 u12 12) u76 76),Z647,Z647⟩,⟨Z1577,Z5778,Z1577,Z1577⟩,⟨(R u107 Z2433 107),Z7337,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3610⟩,⟨⟨(R Z810 u76 76),Z5044,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1741,Z6781,Z1741,Z1741⟩,⟨(R Z2663 u116 116),(R Z7590 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4332,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 (R u22 Z881 22) 26),Z5433,(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1777,Z6832,Z1777,Z1777⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7654,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z269,Z4579,Z269,Z269⟩,⟨(R u7 Z1148 7),Z5571,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1992 7),Z7001,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2955 121)⟩,⟨⟨Z436,(R (R Z4832 u12 12) u76 76),Z436,Z436⟩,⟨Z1385,Z5694,Z1385,Z1385⟩,⟨(R u107 Z2233 107),(R Z7213 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3382⟩,⟨⟨(R u94 Z692 94),Z4962,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1603,Z5842,Z1603,Z1603⟩,⟨(R u57 Z2521 57),Z7426,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4374,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5458,Z961,Z961⟩,⟨Z1821,Z6873,Z1821,Z1821⟩,⟨Z2830,Z7712,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z316 7),Z4683,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u22 Z1198 22),Z5606,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R u104 Z2058 104),Z7061,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z491 u90 90),(R (R Z4849 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5713,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2295,Z7258,Z2295,Z2295⟩,Z3441⟩,⟨⟨(R u71 Z739 71),Z4995,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u94 Z1646 94),Z5863,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7472 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4448,Z88,Z88⟩,⟨(R (R u84 Z1022 84) u116 116),Z5491,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1876,Z6900,Z1876,Z1876⟩,⟨Z2856,(R Z7774 u116 116),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4741 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5641,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u104 Z2078 104),Z7101,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3211⟩,⟨⟨Z615,(R (R Z4879 u12 12) u76 76),Z615,Z615⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5766,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨Z2401,Z7301,Z2401,Z2401⟩,Z3519⟩,⟨⟨(R Z783 u12 12),Z5029,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,Z6741,Z1712,Z1712⟩,⟨Z2632,Z7533,Z2632,Z2632⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4504,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1079 22),Z5519,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z1921,Z6953,Z1921,Z1921⟩,Z2876⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4810 u12 12) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1355,Z5668,Z1355,Z1355⟩,⟨(R u121 Z2126 121),(R Z7161 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3319⟩,⟨⟨Z653,(R (R Z4896 u12 12) u76 76),Z653,Z653⟩,⟨Z1583,Z5782,Z1583,Z1583⟩,⟨(R u107 Z2438 107),(R Z7356 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3633⟩,⟨⟨(R u1 Z823 1),Z5048,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,Z6794,Z1749,Z1749⟩,⟨Z2668,(R Z7596 u28 28),Z2668,Z2668⟩,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33244 ok33244)
