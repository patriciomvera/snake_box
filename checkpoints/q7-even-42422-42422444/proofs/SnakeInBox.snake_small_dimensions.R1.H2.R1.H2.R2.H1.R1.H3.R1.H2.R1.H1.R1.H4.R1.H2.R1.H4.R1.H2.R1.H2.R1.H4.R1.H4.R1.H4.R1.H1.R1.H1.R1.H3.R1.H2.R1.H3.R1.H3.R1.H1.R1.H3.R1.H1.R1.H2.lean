import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035927976698888203) (lf 57349) (lf 57349)) (node (lf 101166882259080) (lf 7084387492795500675124) (lf 101166882259080) (lf 101166882259080)) (node (lf 1035945575865442498) (lf 8265123246295321624660) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007219) (lf 999903577189777470) (lf 2007219) (lf 2007219))) (node (node (lf 9887797121270128132100) (lf 139646433312779) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12953460911) (lf 1117002670965456950) (lf 12953460911) (lf 12953460911)) (node (lf 14698602707) (lf 1130496974085505032) (lf 14698602707) (lf 14698602707)) (lf 9445881521099197104318)) (node (node (lf 1677893641) (lf 109961364193304) (lf 1677893641) (lf 1677893641)) (node (lf 12953526453) (lf 981886980462428218) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 1130507971483648042) (lf 14832804045) (lf 14832804045)) (lf 3195179)) (node (node (lf 1008911880453030032) (lf 8412553061706957799468) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691323553) (lf 1008922878186094676) (lf 106115691323553) (lf 106115691323553)) (node (lf 134155788124324) (lf 7010456379322219577356) (lf 134155788124324) (lf 134155788124324)) (lf 3514795))) (node (node (node (lf 1597587) (lf 1008911876090232843) (lf 1597587) (lf 1597587)) (node (lf 26941055131685) (lf 7896125296833490157620) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 1117009263874359380) (lf 120410282221763) (lf 120410282221763)) (lf 2023543)) (node (node (lf 9731940489) (lf 7084360455804573614104) (lf 9731940489) (lf 9731940489)) (node (lf 3959840803) (lf 8412679167994082541622) (lf 3959840803) (lf 3959840803)) (node (lf 5839151175) (lf 1130494775330652172) (lf 5839151175) (lf 5839151175)) (lf 3252619)) (node (node (lf 10404369013426501148682) (lf 9371900836136794882072) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 105016045559979) (lf 1008916280579457088) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025195727) (lf 16845832272) (lf 123710025195727) (lf 123710025195727)) (lf 3522871)) (node (node (lf 55528894341157) (lf 954873083708735532) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1026943873765376096) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7453340366678639755276) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859))) (node (node (node (lf 11074084997) (lf 1026937269984591883) (lf 11074084997) (lf 11074084997)) (node (lf 846771849111306380) (lf 8265123228703135580212) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960037978252) (lf 1117010363385987158) (lf 120960037978252) (lf 120960037978252)) (lf 16577781975)) (node (node (lf 12013756563) (lf 7896026202248525037592) (lf 12013756563) (lf 12013756563)) (node (lf 101716973625493) (lf 7527136375461634375738) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967253) (lf 1130514567479771162) (lf 8120967253) (lf 8120967253)) (lf 3293453)) (node (node (lf 10805747853) (lf 9371954879332323426328) (lf 10805747853) (lf 10805747853)) (node (lf 12685058221) (lf 8412670166292385923136) (lf 12685058221) (lf 12685058221)) (node (lf 6510223393) (lf 134703462613062) (lf 6510223393) (lf 6510223393)) (lf 3227973)) (node (node (lf 125906229502117) (lf 7896161321232462676012) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747289283) (lf 8265096220299510841420) (lf 117111747289283) (lf 117111747289283)) (node (lf 827437) (lf 765696604417376282) (lf 827437) (lf 827437)) (lf 3473791))) (node (node (node (lf 9731907717) (lf 1117012562409111563) (lf 9731907717) (lf 9731907717)) (node (lf 16040468655) (lf 8264979114614571089974) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 9371981940512506298464) (lf 16040714439) (lf 16040714439)) (lf 2105565)) (node (node (lf 14295408773) (lf 900825488791437336) (lf 14295408773) (lf 14295408773)) (node (lf 16577405111) (lf 8412634134196832010298) (lf 16577405111) (lf 16577405111)) (node (lf 122610245066955) (lf 1130525563267301412) (lf 122610245066955) (lf 122610245066955)) (lf 3277083)) (node (node (lf 4228112411) (lf 810742498040643628) (lf 4228112411) (lf 4228112411)) (node (lf 140200551866551) (lf 1008911876761583680) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779)) (lf 3293521)) (node (node (lf 1035927981531652258) (lf 981879283881033772) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172895966150788) (lf 1008918473831350348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144045712428351662) (lf 855785095410728998) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1008900880973791243)))) (node (node (node (node (lf 548869) (lf 918836583665713163) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 7896071253637961613364) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514207752328) (lf 9371927890719907987540) (lf 110514207752328) (lf 110514207752328)) (lf 2023603)) (node (node (lf 13758472325) (lf 7084324427007554584600) (lf 13758472325) (lf 13758472325)) (node (lf 106114751766673) (lf 8412634131997808754742) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 1103490769484300296) (lf 14698569875) (lf 14698569875)) (lf 17249067233)) (node (node (lf 12416393365) (lf 8043699234030272217112) (lf 12416393365) (lf 12416393365)) (node (lf 136901614280857) (lf 9150593969139103825978) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034775) (lf 1130525563669954602) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)) (node (node (lf 2886000675) (lf 900825490133614636) (lf 2886000675) (lf 2886000675)) (node (lf 141300197630113) (lf 1117009269243183188) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273252903) (lf 6272613637970259607564) (lf 57731273252903) (lf 57731273252903)) (lf 3342697))) (node (node (node (lf 872488965) (lf 126457259802635) (lf 872488965) (lf 872488965)) (node (lf 3020251173) (lf 9150503893848021368884) (lf 3020251173) (lf 3020251173)) (node (lf 119860459299010) (lf 8412697199984778100822) (lf 119860459299010) (lf 119860459299010)) (lf 8523800679)) (node (node (lf 11879456905) (lf 7896017195049270280216) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8412697182392592056374) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 137998105182220) (lf 122609976631495) (lf 122609976631495)) (lf 3547567)) (node (node (lf 14698111123) (lf 8486466127796380549144) (lf 14698111123) (lf 14698111123)) (node (lf 102816351084699) (lf 1144024269400817728) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202833862863) (lf 134706147819630) (lf 140202833862863) (lf 140202833862863)) (lf 3506491)) (node (node (lf 12148056227) (lf 1035937877001551916) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 1144037464077221984) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 8191264172823892541452) (lf 66527500755045) (lf 66527500755045)) (lf 3408249))) (node (node (node (lf 13221601413) (lf 1117009263874179083) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 8412724202890844700724) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 1026940568922259546) (lf 6376005711) (lf 6376005711)) (lf 206716307161192)) (node (node (lf 10182981044251920580612) (lf 9150404799263056248856) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857884217955877012) (lf 8412580091001303466042) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634328) (lf 1130534358689366042) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3244303)) (node (node (lf 14832377997) (lf 9371972893730832941080) (lf 14832377997) (lf 14832377997)) (node (lf 35738356244535) (lf 8043744292016778559552) (lf 35738356244535) (lf 35738356244535)) (node (lf 140752589668572) (lf 138002265931850) (lf 140752589668572) (lf 140752589668572)) (lf 3211591)) (node (node (lf 1368103) (lf 8486457131592242069548) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 8043744298613848326220) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324303) (lf 909828290133966874) (lf 69826438324303) (lf 69826438324303)) (lf 864774695634010119))) (node (node (node (lf 13490069641) (lf 123152416636939) (lf 13490069641) (lf 13490069641)) (node (lf 12819226791) (lf 7527136373262611120182) (lf 12819226791) (lf 12819226791)) (node (lf 184723389923404) (lf 9150621013826612281444) (lf 184723389923404) (lf 184723389923404)) (lf 1810621)) (node (node (lf 12282175635) (lf 8265006119719660945432) (lf 12282175635) (lf 12282175635)) (node (lf 16577454263) (lf 7896161328929044070458) (lf 16577454263) (lf 16577454263)) (node (lf 9224371956933029675210) (lf 1130496976098770982) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244321)) (node (node (lf 53330676293657) (lf 900819992575393836) (lf 53330676293657) (lf 53330676293657)) (node (lf 1144019871287689398) (lf 9371972915721065496640) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 12416589991) (lf 1008900881645305900) (lf 12416589991) (lf 12416589991)) (node (lf 12027736550504384708614) (lf 9371972922318135263308) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1949872) (lf 101166210482214) (lf 1949872) (lf 1949872)) (lf 1144008871808172043)))) (node (node (node (node (lf 286739) (lf 102261695397899) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 918844287226576948) (lf 102816082665643) (lf 102816082665643)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (lf 1859795)) (node (node (lf 385055) (lf 7895981166252251250712) (lf 385055) (lf 385055)) (node (lf 1581233) (lf 7896161326730020814902) (lf 1581233) (lf 1581233)) (node (lf 1531270608053633044) (lf 1130525561388253192) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17249018049)) (node (node (lf 88520954912905) (lf 918817893981454360) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 9371972912422530613306) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 1130525564072607792) (lf 69825364451415) (lf 69825364451415)) (lf 3375413)) (node (node (lf 15235063971) (lf 8043645201829859950636) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 1026938376207237206) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143526567) (lf 828755799320117260) (lf 131407143526567) (lf 131407143526567)) (lf 3506539))) (node (node (node (lf 1409392645) (lf 1008918473160097803) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 954862084163272756) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 1008923971389489238) (lf 44535388921869) (lf 44535388921869)) (lf 7986667575)) (node (node (lf 1812111379) (lf 810731502924365848) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 16577716439) (lf 137998642053140) (lf 16577716439) (lf 16577716439)) (lf 3227913)) (node (node (lf 10805797013) (lf 8265123213309972791320) (lf 10805797013) (lf 10805797013)) (node (lf 9224227823600260169882) (lf 8265060184905422045248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1144037465621479638) (lf 1130525565012131902) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3350935)) (node (node (lf 125906229436579) (lf 7822338316140471222316) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 1144039663100477540) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960491) (lf 828753600833699860) (lf 7449960491) (lf 7449960491)) (lf 3539321))) (node (node (node (lf 73735) (lf 117654858416139) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1026919678201331764) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 9371981937213971415130) (lf 7449731147) (lf 7449731147)) (lf 140754200461496)) (node (node (lf 14295408787) (lf 7527109335172172431384) (lf 14295408787) (lf 14295408787)) (node (lf 1396180759832092722) (lf 981894682412531770) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1794139) (lf 1130512368859136032) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 990879889287708812) (lf 9372062965723380514840) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823350956063) (lf 9150548936441364922432) (lf 69823350956063) (lf 69823350956063)) (node (lf 140752589668512) (lf 16442523728) (lf 140752589668512) (lf 140752589668512)) (lf 3342663)) (node (node (lf 10847144912193109417990) (lf 8043744281021662281772) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571875973) (lf 963882477557563468) (lf 125907571875973) (lf 125907571875973)) (node (lf 13503584176538449985582) (lf 828753601639006240) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1035911484024225803))) (node (node (node (lf 221195) (lf 125351439925259) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 8412580088802280210486) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 9372063007504822370404) (lf 1728595) (lf 1728595)) (lf 1720444884563640414)) (node (node (lf 12215058578) (lf 9150449835259330035736) (lf 12215058578) (lf 12215058578)) (node (lf 12416639157) (lf 954865382698156090) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956382669815962) (lf 1130512369261789222) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227941)) (node (node (lf 10625756967207516225560) (lf 8412535047308448284716) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 954875284611039308) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 7305577262904345001996) (lf 7047258181) (lf 7047258181)) (lf 3490139)) (node (node (lf 11879620745) (lf 9150611975841031946284) (lf 11879620745) (lf 11879620745)) (node (lf 127007083520195) (lf 9372062994310682837068) (lf 127007083520195) (lf 127007083520195)) (node (lf 974931) (lf 828759099868315690) (lf 974931) (lf 974931)) (lf 918833285130780683)))) (node (node (node (node (lf 1204357) (lf 954868679756480523) (lf 1204357) (lf 1204357)) (node (lf 102266259734699) (lf 1026930678283665460) (lf 102266259734699) (lf 102266259734699)) (node (lf 99740291179273090748661770) (lf 9150611997831264501844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2040053)) (node (node (lf 1433745) (lf 8486276976612030644248) (lf 1433745) (lf 1433745)) (node (lf 3691421747) (lf 954863183674900534) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 1103463281961631756) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162371)) (node (node (lf 50031738740763) (lf 8412670144302153367576) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414164371814629418) (lf 9372062984415078187066) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658228184424664121374) (lf 138001998348358) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3522869)) (node (node (lf 12013887651) (lf 864785693569187884) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 1144031966519083094) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 8191120057635816423436) (lf 131407143297191) (lf 131407143297191)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 112157300195339) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 8412679166894570913844) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1026938369899003990) (lf 112713566560397) (lf 112713566560397)) (lf 16712130743)) (node (node (lf 14161191059) (lf 7084369463003828371480) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9371972910223507357750) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 138001058578458) (lf 5839167513) (lf 5839167513)) (lf 3178765)) (node (node (lf 12684845205) (lf 8412724187497681911832) (lf 12684845205) (lf 12684845205)) (node (lf 1548475) (lf 9150503900445091135552) (lf 1548475) (lf 1548475)) (node (lf 1843297) (lf 138001863278660) (lf 1843297) (lf 1843297)) (lf 3522881)) (node (node (lf 12148056197) (lf 8486421102795223040044) (lf 12148056197) (lf 12148056197)) (node (lf 11953940565911115702276) (lf 136352864600170) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 876645) (lf 828753601236353050) (lf 876645) (lf 876645)) (lf 3359103))) (node (node (node (lf 1188963496369373188) (lf 1008926169741606923) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 7449600047) (lf 900822192269770806) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 8486529217773582450784) (lf 13893198023) (lf 13893198023)) (lf 2105595)) (node (node (lf 14295441557) (lf 8412553050711841521688) (lf 14295441557) (lf 14295441557)) (node (lf 105015777091751) (lf 1144024268998164538) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558297154224209946) (lf 134702523777060) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326229)) (node (node (lf 990895282853150860) (lf 7822230229749414133804) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 106115691405495) (lf 981890278997311552) (lf 106115691405495) (lf 106115691405495)) (node (lf 7181475939) (lf 1130534363252768862) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 12282355879) (lf 963864885371519020) (lf 12282355879) (lf 12282355879)) (node (lf 125908377182341) (lf 9150566957436944203852) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911023) (lf 828755800930730020) (lf 16040911023) (lf 16040911023)) (lf 819749693805658123))) (node (node (node (lf 1206988890263601156) (lf 126450951569419) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 167130062790700) (lf 963880283634581558) (lf 167130062790700) (lf 167130062790700)) (node (lf 14430150867) (lf 1130488177992351752) (lf 14430150867) (lf 14430150867)) (lf 140203773386943)) (node (node (lf 14362787986) (lf 963880281621315608) (lf 14362787986) (lf 14362787986)) (node (lf 106115288719513) (lf 8412679170193105797178) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810651) (lf 1130525563401519142) (lf 1810651) (lf 1810651)) (lf 3260711)) (node (node (lf 12953329809) (lf 7084387488397454164012) (lf 12953329809) (lf 12953329809)) (node (lf 175926222913568) (lf 1117004871196672076) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909316706469) (lf 666609717644263436) (lf 125909316706469) (lf 125909316706469)) (lf 3277151)) (node (node (lf 101166882275492) (lf 1116987273641803820) (lf 101166882275492) (lf 101166882275492)) (node (lf 127008023044291) (lf 8486466160781729382484) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023669) (lf 999903583229689918) (lf 2023669) (lf 2023669)) (lf 1144013269854748683))))) (node (node (node (node (node (lf 90117) (lf 1116992771199516683) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 900822192135553076) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 8412697198885266473044) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056439) (lf 8781650082664010203198) (lf 2056439) (lf 2056439))) (node (node (lf 11611021453) (lf 1144050653250650123) (lf 11611021453) (lf 11611021453)) (node (lf 12953460909) (lf 1144024268729729078) (lf 12953460909) (lf 12953460909)) (node (lf 14430134467) (lf 134702523547656) (lf 14430134467) (lf 14430134467)) (lf 9408965512754617893054)) (node (node (lf 2214797321) (lf 1117002668952191000) (lf 2214797321) (lf 2214797321)) (node (lf 106115288703129) (lf 9371927876426256826426) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810645) (lf 1130512369530224682) (lf 1810645) (lf 1810645)) (lf 3244331)) (node (node (lf 1335331) (lf 837764095804915756) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 1026937276695609428) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (lf 3391845))) (node (node (node (lf 1597603) (lf 1035933474257109003) (lf 1597603) (lf 1597603)) (node (lf 26941055131661) (lf 8043699249423435006004) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300482) (lf 1144030862041235540) (lf 981897982156300482) (lf 981897982156300482)) (lf 8523817079)) (node (node (lf 10805715085) (lf 900818891721572376) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 963870382929657910) (lf 3959840787) (lf 3959840787)) (node (lf 6376054855) (lf 1130507969470382092) (lf 6376054855) (lf 6376054855)) (lf 3318163)) (node (node (lf 10404369013426299748362) (lf 8043744270026546003992) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 105015911276715) (lf 1026930679088971840) (lf 105015911276715) (lf 105015911276715)) (node (lf 140202833862875) (lf 138003608961118) (lf 140202833862875) (lf 140202833862875)) (lf 3359035)) (node (node (lf 10773348923200854310916) (lf 963880282963492908) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14161584323) (lf 1035951073020133472) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 7453376395475658784780) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627))) (node (node (node (lf 13221568645) (lf 1035944469373550603) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580074636) (lf 8412697181293080428596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (lf 16577781943)) (node (node (lf 14161240211) (lf 8264961083723387158552) (lf 14161240211) (lf 14161240211)) (node (lf 9002857885867424759972) (lf 7822284280641524072506) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510256153) (lf 137999044706330) (lf 6510256153) (lf 6510256153)) (lf 3326221)) (node (node (lf 12684894357) (lf 8486529178191163850776) (lf 12684894357) (lf 12684894357)) (node (lf 1548469) (lf 954868681233039424) (lf 1548469) (lf 1548469)) (node (lf 1585320401457250336) (lf 138001997496390) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3260741)) (node (node (lf 125905692565637) (lf 8043735273822407524396) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907840311491) (lf 8412670172889455689804) (lf 125907840311491) (lf 125907840311491)) (node (lf 630829) (lf 8191120065332397817882) (lf 630829) (lf 630829)) (lf 3506559))) (node (node (node (lf 110511187370117) (lf 1144034160575987723) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745452199) (lf 8412553067204515938358) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 1117015860944126048) (lf 16040845519) (lf 16040845519)) (lf 2105533)) (node (node (lf 14295670933) (lf 7822284261949826400280) (lf 14295670933) (lf 14295670933)) (node (lf 12819292339) (lf 918836585679126586) (lf 12819292339) (lf 12819292339)) (node (lf 122610245066907) (lf 134701181108260) (lf 122610245066907) (lf 122610245066907)) (lf 3293467)) (node (node (lf 6375596059) (lf 9150395803058917769260) (lf 6375596059) (lf 6375596059)) (node (lf 140200551866543) (lf 9371954901322555981888) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789635) (lf 6051198665889813790732) (lf 15369789635) (lf 15369789635)) (lf 3342673)) (node (node (lf 11879637157) (lf 9150566939844758159404) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 17248936113) (lf 882806693175001126) (lf 17248936113) (lf 17248936113)) (lf 1026915279751708683)))) (node (node (node (node (lf 155655) (lf 963872580610506763) (lf 155655) (lf 155655)) (node (lf 90068884478223274941366282) (lf 8043645206227906461748) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514207752328) (lf 8412724220483030745172) (lf 110514207752328) (lf 110514207752328)) (lf 2056419)) (node (node (lf 112711552835717) (lf 900814493674995736) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460909) (lf 918834386655871030) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 1130512367248523272) (lf 1744981) (lf 1744981)) (lf 17249067201)) (node (node (lf 10805780617) (lf 8265060162915189489688) (lf 10805780617) (lf 10805780617)) (node (lf 12953526425) (lf 9371954898024021098554) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 1130534359763107882) (lf 69825498701915) (lf 69825498701915)) (lf 3244337)) (node (node (lf 11208532131) (lf 7527136367765052981292) (lf 11208532131) (lf 11208532131)) (node (lf 7121298999747529801888) (lf 1144030867007455316) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231)) (lf 3391851))) (node (node (node (lf 1409359877) (lf 139651399532555) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 7896161325630509187124) (lf 26941055082509) (lf 26941055082509)) (node (lf 119860593516738) (lf 9371927891819419615318) (lf 119860593516738) (lf 119860593516738)) (lf 8523800663)) (node (node (lf 11879587985) (lf 8264952076524132401176) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 9371927874227233570870) (lf 12148170899) (lf 12148170899)) (node (lf 14967038163) (lf 1130525561656688652) (lf 14967038163) (lf 14967038163)) (lf 3383707)) (node (node (lf 14698373275) (lf 963853890255241240) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 7822338327135587500096) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140202699612375) (lf 1130512370872401982) (lf 140202699612375) (lf 140202699612375)) (lf 3522875)) (node (node (lf 15369281699) (lf 109962706370604) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 1035953272043389028) (lf 15235342531) (lf 15235342531)) (node (lf 197919140266084) (lf 909804097522712588) (lf 197919140266084) (lf 197919140266084)) (lf 3424633))) (node (node (node (lf 11074183301) (lf 1144030862041055243) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 1008905279691817012) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 9150612001129799385178) (lf 7449747535) (lf 7449747535)) (lf 140754200477940)) (node (node (lf 10268876947) (lf 9371765728147973521432) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 9150449853951027707962) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549304248285167640) (lf 1130494776672829472) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 3260687)) (node (node (lf 12684796045) (lf 9371981900930087698456) (lf 12684796045) (lf 12684796045)) (node (lf 69823350956091) (lf 8265105220901695832128) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958095008) (lf 1130525565817438282) (lf 123709958095008) (lf 123709958095008)) (lf 3227975)) (node (node (lf 10846928735012479320070) (lf 954857686116761644) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342661) (lf 8265105227498765598796) (lf 112713432342661) (lf 112713432342661)) (node (lf 69826438291535) (lf 101165405372442) (lf 69826438291535) (lf 69826438291535)) (lf 864774695634010123))) (node (node (node (lf 13490135177) (lf 1117015860944044043) (lf 13490135177) (lf 13490135177)) (node (lf 16040452263) (lf 7822284278442500816950) (lf 16040452263) (lf 16040452263)) (node (lf 1513262256791076940) (lf 9371981942711529554020) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 1153058959936684220)) (node (node (lf 14429659283) (lf 8412580072309605793816) (lf 14429659283) (lf 14429659283)) (node (lf 16577388711) (lf 8043735281518988918842) (lf 16577388711) (lf 16577388711)) (node (lf 9224371956933029675162) (lf 134702523793446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3277089)) (node (node (lf 1297071879269629976) (lf 7527091331768779194412) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1144019871287689390) (lf 1035933474525855808) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1035953273856082082) (lf 828743704692031500) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277145)) (node (node (lf 11879637129) (lf 9150593961442522431532) (lf 11879637129) (lf 11879637129)) (node (lf 12027736550504854511622) (lf 9150621000632472748108) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 17181819056) (lf 999900283486847014) (lf 17181819056) (lf 17181819056)) (lf 819754091852234763)))) (node (node (node (node (lf 548883) (lf 1116994970222805003) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 954873084245606452) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 9371954912317672259668) (lf 58829979623499) (lf 58829979623499)) (lf 1859763)) (node (node (lf 647199) (lf 8043555118842196099096) (lf 647199) (lf 647199)) (node (lf 1450129) (lf 8043735279319965663286) (lf 1450129) (lf 1450129)) (node (lf 117112149942421) (lf 134699302060040) (lf 117112149942421) (lf 117112149942421)) (lf 2105569)) (node (node (lf 101715631349897) (lf 9150503878454858579992) (lf 101715631349897) (lf 101715631349897)) (node (lf 9150449853405433594008) (lf 9371981919621785370682) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 69825364418639) (lf 134702926594110) (lf 69825364418639) (lf 69825364418639)) (lf 3391797)) (node (node (lf 11476983971) (lf 8265006130714777223212) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933327044768) (lf 1035945575461994582) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 127008828350631) (lf 7010528436916257636364) (lf 127008828350631) (lf 127008828350631)) (lf 3162479))) (node (node (node (lf 2483134469) (lf 1026932871938015243) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 9150593984532266614870) (lf 42336231399437) (lf 42336231399437)) (lf 17114800375)) (node (node (lf 1220755) (lf 9150395792063801491480) (lf 1220755) (lf 1220755)) (node (lf 12550824099) (lf 9371954895824997842998) (lf 12550824099) (lf 12550824099)) (node (lf 1108007568553951430) (lf 1130534358286712852) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3260681)) (node (node (lf 10805797005) (lf 8412697165899917639704) (lf 10805797005) (lf 10805797005)) (node (lf 12953559227) (lf 8412634137495366893632) (lf 12953559227) (lf 12953559227)) (node (lf 1144037465621479630) (lf 138001460822078) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3375425)) (node (node (lf 12148121765) (lf 8043699245025388494892) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 126457259835494) (lf 1613893) (lf 1613893)) (node (lf 7181262891) (lf 6272613645666841002010) (lf 7181262891) (lf 7181262891)) (lf 3187075))) (node (node (node (lf 319495) (lf 1117010363385823243) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 9150611980239078457396) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 1117012562409242714) (lf 6375989319) (lf 6375989319)) (lf 2089211)) (node (node (lf 117110136283283) (lf 7822257240352062128152) (lf 117110136283283) (lf 117110136283283)) (node (lf 1396180759362289702) (lf 1008916280176803898) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232909840411) (lf 1130525562998865952) (lf 52232909840411) (lf 52232909840411)) (lf 3195157)) (node (node (lf 990895282853200020) (lf 6715425585324827770924) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705591) (lf 8265123235300205346880) (lf 69823216705591) (lf 69823216705591)) (node (lf 140752589652128) (lf 16845176912) (lf 140752589652128) (lf 140752589652128)) (lf 3195211)) (node (node (lf 88859811120685952352403462) (lf 8265105209906579554348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377247941) (lf 8265123241897275113548) (lf 125908377247941) (lf 125908377247941)) (node (lf 13503584176538181550126) (lf 855771895499833376) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 83569997447179))) (node (node (node (lf 352267) (lf 1117018059967332359) (lf 352267) (lf 352267)) (node (lf 1369129474381430828) (lf 9150449851752004452406) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 1117019159479009382) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640382)) (node (node (lf 14362542226) (lf 9371810764144247308312) (lf 14362542226) (lf 14362542226)) (node (lf 101717107974297) (lf 9371900854828492554298) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101305051) (lf 1130514568285077542) (lf 15101305051) (lf 15101305051)) (lf 3162407)) (node (node (lf 10805780625) (lf 8486322023603420708908) (lf 10805780625) (lf 10805780625)) (node (lf 35738356162593) (lf 963882483865796684) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047258149) (lf 7453151215494289850380) (lf 7047258149) (lf 7047258149)) (lf 3539291)) (node (node (lf 12416491657) (lf 9371972904725949218860) (lf 12416491657) (lf 12416491657)) (node (lf 118211393167559) (lf 8043744303011894837332) (lf 118211393167559) (lf 118211393167559)) (node (lf 811059) (lf 855785095679164458) (lf 811059) (lf 811059)) (lf 1026919677798285323)))) (node (node (node (node (lf 1335429) (lf 963875879145439243) (lf 1335429) (lf 1335429)) (node (lf 102266125508770) (lf 1117002670831239220) (lf 102266125508770) (lf 102266125508770)) (node (lf 99740291233317385788735498) (lf 9371972926716181774420) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007269)) (node (node (lf 1695889) (lf 774702705905336344) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 9150539923744552026166) (lf 3959857203) (lf 3959857203)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3187075)) (node (node (lf 50031738707987) (lf 8486457120597125791768) (lf 50031738707987) (lf 50031738707987)) (node (lf 1414164371814629402) (lf 954873085050912832) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105785658228184424395685918) (lf 134703731900490) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359031)) (node (node (lf 15235113123) (lf 9150449846254446313516) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 1008926176720978010) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 8781415867995595816972) (lf 135805189808295) (lf 135805189808295)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 1117004865827602443) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580123812) (lf 963869283418030132) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120960038027460) (lf 9150611998930776129622) (lf 120960038027460) (lf 120960038027460)) (lf 17114783975)) (node (node (lf 1269907) (lf 900819991233216536) (lf 1269907) (lf 1269907)) (node (lf 169328347856932) (lf 1116992771199942710) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120967255) (lf 1130507970409906202) (lf 8120967255) (lf 8120967255)) (lf 3195149)) (node (node (lf 14832328853) (lf 8486511163792654336024) (lf 14832328853) (lf 14832328853)) (node (lf 12953559221) (lf 9371864829330008408128) (lf 12953559221) (lf 12953559221)) (node (lf 6510338129) (lf 1130525565414785092) (lf 6510338129) (lf 6510338129)) (lf 3547567)) (node (node (lf 15369412773) (lf 918828889097732140) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342723) (lf 139651399532650) (lf 112713432342723) (lf 112713432342723)) (node (lf 876621) (lf 828755800259641370) (lf 876621) (lf 876621)) (lf 3383707))) (node (node (node (lf 1188963496369373188) (lf 1026940568519524363) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11879702699) (lf 7527109351664846848054) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 1026943867457142880) (lf 14966972619) (lf 14966972619)) (lf 2056413)) (node (node (lf 99516071190661) (lf 837753100688637976) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819308727) (lf 7822338323837052616762) (lf 12819308727) (lf 12819308727)) (node (lf 1558295504352788506) (lf 1103490771363348516) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162395)) (node (node (lf 2214846491) (lf 8043591158634331406380) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117051) (lf 9371927879724791709760) (lf 140200686117051) (lf 140200686117051)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 15503581351) (lf 9150548925446248644652) (lf 15503581351) (lf 15503581351)) (node (lf 7822338331541218279556) (lf 9371927886321861476428) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718415) (lf 855785095276511268) (lf 17114718415) (lf 17114718415)) (lf 837764092583575563))) (node (node (node (lf 1207006482449645572) (lf 1117019159478976523) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879702701) (lf 1008916279908368438) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 1130493675550572552) (lf 14698586323) (lf 14698586323)) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 1008916277895102488) (lf 1253401) (lf 1253401)) (node (lf 136902151184567) (lf 8265123232001670463546) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 1130534359494672422) (lf 15101305045) (lf 15101305045)) (lf 3309863)) (node (node (lf 15100813457) (lf 7822257251347178405932) (lf 15100813457) (lf 15100813457)) (node (lf 106115691421857) (lf 1144026468960944204) (lf 106115691421857) (lf 106115691421857)) (node (lf 134155788370116) (lf 8781316788803793485836) (lf 134155788370116) (lf 134155788370116)) (lf 3318163)) (node (node (lf 96768164659336) (lf 1144008871808679980) (lf 96768164659336) (lf 96768164659336)) (node (lf 127008023109831) (lf 963886875604074580) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056437) (lf 104465953521726) (lf 2056437) (lf 2056437)) (lf 837769590141796363))))) (node (node (node (node (node (lf 155653) (lf 1144014369366392843) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 7822257255745224917044) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490503876) (lf 981901274113589332) (lf 13490503876) (lf 13490503876)) (lf 2023651)) (node (node (lf 13758505101) (lf 6641602569237720039448) (lf 13758505101) (lf 13758505101)) (node (lf 11879686289) (lf 7822338321638029361206) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 138001058430984) (lf 14430134419) (lf 14430134419)) (lf 17249067257)) (node (node (lf 10805780629) (lf 1144024266716463128) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 8412724206189379584058) (lf 12416622745) (lf 12416622745)) (node (lf 1810637) (lf 1130514568553513002) (lf 1810637) (lf 1810637)) (lf 3309867)) (node (node (lf 2617548835) (lf 9150422824656682041388) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 1035944475950366804) (lf 106115557105825) (lf 106115557105825)) (node (lf 61029942616135) (lf 8191048000041778364428) (lf 61029942616135) (lf 61029942616135)) (lf 3457383))) (node (node (node (lf 106663500726404) (lf 1144019866924613643) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288703019) (lf 8265060178308352278580) (lf 3288703019) (lf 3288703019)) (node (lf 113263389532354) (lf 9372062998708729348180) (lf 113263389532354) (lf 113263389532354)) (lf 8121147495)) (node (node (lf 11879456909) (lf 7527082313574408159256) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 9150548930943806783542) (lf 12282405043) (lf 12282405043)) (node (lf 7986733143) (lf 1130512367516958732) (lf 7986733143) (lf 7986733143)) (lf 3350935)) (node (node (lf 85232590957989897410068490) (lf 8265105198911463276568) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 109964048547904) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025162959) (lf 16443179112) (lf 123710025162959) (lf 123710025162959)) (lf 3391803)) (node (node (lf 10773348927598900822020) (lf 1008916279237279788) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15235326147) (lf 123158724952160) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 8191246158425383026700) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3252619))) (node (node (node (lf 10000375941) (lf 116555346771975) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 981883681927544884) (lf 1433647) (lf 1433647)) (node (lf 5436465227) (lf 1008926170412744794) (lf 5436465227) (lf 5436465227)) (lf 16577650871)) (node (node (lf 1220629) (lf 8412535036313332006936) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 8043645209526441345082) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120868889) (lf 1130525562596212762) (lf 8120868889) (lf 8120868889)) (lf 3162383)) (node (node (lf 14832378005) (lf 1026904285038542872) (lf 14832378005) (lf 14832378005)) (node (lf 1548461) (lf 9150539929242110165056) (lf 1548461) (lf 1548461)) (node (lf 123710025212065) (lf 1130525565549002822) (lf 123710025212065) (lf 123710025212065)) (lf 3342661)) (node (node (lf 125906229436549) (lf 8265096202707324796972) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377182403) (lf 954875278302806092) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 8781415875692177211418) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 10268844169) (lf 1026943867054456843) (lf 10268844169) (lf 10268844169)) (node (lf 12819226795) (lf 9150422830154240180278) (lf 12819226795) (lf 12819226795)) (node (lf 1071978770998051014) (lf 1144037459111002208) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2007261)) (node (node (lf 117110136283269) (lf 7896071238244798824472) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388647) (lf 9150503897146556252218) (lf 12282388647) (lf 12282388647)) (node (lf 122610245001371) (lf 1103512761596231716) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)) (node (node (lf 6375858207) (lf 6863008545114027376684) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833775) (lf 1026926275271098432) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789603) (lf 6124985642184786214924) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 12416508069) (lf 9371927868729675431980) (lf 12416508069) (lf 12416508069)) (node (lf 12027664488512300269574) (lf 1026932872340865100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 2097390) (lf 891813892429758502) (lf 2097390) (lf 2097390)) (lf 1035922479140667403)))) (node (node (node (node (lf 286731) (lf 1026922976333217803) (lf 286731) (lf 286731)) (node (lf 90068884532267570048622602) (lf 8265006135112823734324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490503816) (lf 8486511196778003169364) (lf 13490503816) (lf 13490503816)) (lf 2056403)) (node (node (lf 13758734477) (lf 7527046284777389129752) (lf 13758734477) (lf 13758734477)) (node (lf 11879686289) (lf 9150503894947532996662) (lf 11879686289) (lf 11879686289)) (node (lf 5704933397) (lf 1130514566271811592) (lf 5704933397) (lf 5704933397)) (lf 2105593)) (node (node (lf 12416458905) (lf 8412634115505134338072) (lf 12416458905) (lf 12416458905)) (node (lf 16711688377) (lf 1026922976736215098) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1130512369932877872) (lf 69825498701911) (lf 69825498701911)) (lf 3309873)) (node (node (lf 11476967587) (lf 7822284272944942678060) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 981902379933450326) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214755541699262988326) (lf 828753600296828940) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3441003))) (node (node (node (lf 2483101701) (lf 954875276826345483) (lf 2483101701) (lf 2483101701)) (node (lf 3288703013) (lf 8265096207105371308084) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 8412724221582542372950) (lf 1679437) (lf 1679437)) (lf 8523800631)) (node (node (lf 792721505079361672) (lf 8412526029114077249560) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12550856883) (lf 8412724203990356328502) (lf 12550856883) (lf 12550856883)) (node (lf 14430134471) (lf 1130534357749841932) (lf 14430134471) (lf 14430134471)) (lf 3178761)) (node (node (lf 120409073868947) (lf 9150548914451132366872) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 7896125303430559924288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579599) (lf 1130514569895690302) (lf 140202699579599) (lf 140202699579599)) (lf 3244351)) (node (node (lf 99517413499043) (lf 1117002670294368300) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 125357748207716) (lf 14161633475) (lf 14161633475)) (node (lf 197920146923620) (lf 8781559983183671934988) (lf 197920146923620) (lf 197920146923620)) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1026938369496236043) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 9150593965840568942644) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 9371972930014716657754) (lf 5302214727) (lf 5302214727)) (lf 1153058410315284664)) (node (node (lf 99516071190675) (lf 7084387477402337886232) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 954873084648259642) (lf 1499191) (lf 1499191)) (node (lf 1549304248956272664) (lf 1130496975696117792) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 3293455)) (node (node (lf 14832279693) (lf 1116976278525526040) (lf 14832279693) (lf 14832279693)) (node (lf 69823350956087) (lf 8412679173491640680512) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214564941984) (lf 1130534361910591562) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260743)) (node (node (lf 10847144907794593103878) (lf 9150539918246993887276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377215173) (lf 8412679180088710447180) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438291503) (lf 7453340374375221149722) (lf 69826438291503) (lf 69826438291503)) (lf 918817891967762443))) (node (node (node (lf 900803498022609028) (lf 1144037459110920203) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040583343) (lf 8043645207327418089526) (lf 16040583343) (lf 16040583343)) (node (lf 184724396580942) (lf 1117018059967381604) (lf 184724396580942) (lf 184724396580942)) (lf 2089087)) (node (node (lf 14429905049) (lf 8486367048604578218008) (lf 14429905049) (lf 14429905049)) (node (lf 9076653869361651925158) (lf 8265096210403906191418) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 138001058676774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326241)) (node (node (lf 1297089471455674392) (lf 7822239236948668891180) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1144019871287656622) (lf 1116998268758081600) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1876069) (lf 7010429357724455305228) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 12416508041) (lf 9371954890327439704108) (lf 12416508041) (lf 12416508041)) (node (lf 98531217821735768159698950) (lf 1117004865827848268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2097328) (lf 101166210678822) (lf 2097328) (lf 2097328)) (lf 837768490630152203)))) (node (node (node (node (lf 548899) (lf 1144016568389681163) (lf 548899) (lf 548899)) (node (lf 837765199746654370) (lf 963880283500363828) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 58829979607107) (lf 8486529211176512684116) (lf 58829979607107) (lf 58829979607107)) (lf 1728691)) (node (node (lf 647215) (lf 8264916047727113371672) (lf 647215) (lf 647215)) (node (lf 12953460881) (lf 8265096208204882935862) (lf 12953460881) (lf 12953460881)) (node (lf 1098999269653364932) (lf 137997836943368) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 2105537)) (node (node (lf 828750302635262088) (lf 7896161310237346398232) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1531963) (lf 1116994970223198266) (lf 1531963) (lf 1531963)) (node (lf 69825364418591) (lf 138001461477438) (lf 69825364418591) (lf 69825364418591)) (lf 3424565)) (node (node (lf 12013854883) (lf 8412580083304722071596) (lf 12013854883) (lf 12013854883)) (node (lf 9445602263833815416992) (lf 117661166813270) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805726941383) (lf 7453250294686092181516) (lf 135805726941383) (lf 135805726941383)) (lf 3244399))) (node (node (node (lf 4630618117) (lf 1035940071326973963) (lf 4630618117) (lf 4630618117)) (node (lf 103915460059301) (lf 8043744285419708792884) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (lf 16712130791)) (node (node (lf 10403094675) (lf 9371756720948718764056) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1026920777712959542) (lf 12550824083) (lf 12550824083)) (node (lf 6510272597) (lf 1130494776270176282) (lf 6510272597) (lf 6510272597)) (lf 3293449)) (node (node (lf 14832378011) (lf 981868288764755992) (lf 14832378011) (lf 14832378011)) (node (lf 12685107381) (lf 8486421113790339317824) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621446862) (lf 1130534361105285182) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3408193)) (node (node (lf 11611185285) (lf 8265060173910305767468) (lf 11611185285) (lf 11611185285)) (node (lf 11953868503918561476612) (lf 1117019164847833190) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076604459) (lf 7010483408616565243930) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 581639) (lf 1144031961552699403) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 9371972909123995729972) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1144034160576118874) (lf 7449731143) (lf 7449731143)) (lf 2056411)) (node (node (lf 10268876933) (lf 7896044216647034552344) (lf 10268876933) (lf 10268876933)) (node (lf 105015777091763) (lf 1026930678686318650) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275530) (lf 1103473179177041956) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227925)) (node (node (lf 990895282853200012) (lf 900818893063749676) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216705583) (lf 8412697187890150195264) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859683) (lf 134706147213392) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 12282290339) (lf 8412679162496524402732) (lf 12282290339) (lf 12282290339)) (node (lf 117111747289221) (lf 8412697194487219961932) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114718439) (lf 8191210140623480274976) (lf 17114718439) (lf 17114718439)) (lf 1116976278524854283))) (node (node (node (lf 614411) (lf 1117018059967332363) (lf 614411) (lf 614411)) (node (lf 167129056133164) (lf 918844287360794678) (lf 167129056133164) (lf 167129056133164)) (node (lf 6107603027) (lf 1144050653250650218) (lf 6107603027) (lf 6107603027)) (lf 1720444884563509310)) (node (node (lf 117659959230610) (lf 918844285347528728) (lf 117659959230610) (lf 117659959230610)) (node (lf 136901614297269) (lf 8043744288718243676218) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853205) (lf 134701315129382) (lf 14832853205) (lf 14832853205)) (lf 3211559)) (node (node (lf 12953329817) (lf 819749697295401004) (lf 12953329817) (lf 12953329817)) (node (lf 175926223028272) (lf 1026932878649098316) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139018789) (lf 666609716033650700) (lf 57731139018789) (lf 57731139018789)) (lf 3162463)) (node (node (lf 12416589961) (lf 1035922479409578028) (lf 12416589961) (lf 12416589961)) (node (lf 127007486189767) (lf 8265105231896812109908) (lf 127007486189767) (lf 127007486189767)) (node (lf 679987) (lf 909820590197129258) (lf 679987) (lf 679987)) (lf 1035926877187244043)))) (node (node (node (node (lf 1597573) (lf 981890277923356683) (lf 1597573) (lf 1597573)) (node (lf 102266259726498) (lf 1144024268595511348) (lf 102266259726498) (lf 102266259726498)) (node (lf 113813212455107) (lf 1035944469642133588) (lf 113813212455107) (lf 113813212455107)) (lf 2007253)) (node (node (lf 1695919) (lf 9150359763266782461976) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 8043744286519220420662) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653250196) (lf 1130488178260787212) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3195139)) (node (node (lf 10404224882845061103626) (lf 954846691000483864) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1414164371814563866) (lf 963880284305670208) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 105785658223678075989245982) (lf 138002266783818) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 9371810775139363586092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 1026940575230492762) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 7453277316283856453644) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 1144026463994478603) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 9150548929844295155764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120960038027404) (lf 9371972927815693402198) (lf 120960038027404) (lf 120960038027404)) (lf 17114783959)) (node (node (lf 1466515) (lf 7527091320773662916632) (lf 1466515) (lf 1466515)) (node (lf 169328347856916) (lf 9372062982216054931510) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510272537) (lf 1130511268944838682) (lf 6510272537) (lf 6510272537)) (lf 3244301)) (node (node (lf 12684845197) (lf 1008889886529028120) (lf 12684845197) (lf 12684845197)) (node (lf 12953559213) (lf 7896161332227578953792) (lf 12953559213) (lf 12953559213)) (node (lf 6510338081) (lf 1130534361507938372) (lf 6510338081) (lf 6510338081)) (lf 3178821)) (node (node (lf 15369281669) (lf 9150503889449974857772) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853827) (lf 1144050658216755320) (lf 117111478853827) (lf 117111478853827)) (node (lf 876589) (lf 7305676349792728727578) (lf 876589) (lf 876589)) (lf 3408255))) (node (node (node (lf 145136138895364) (lf 1035947767908483083) (lf 145136138895364) (lf 145136138895364)) (node (lf 11879702695) (lf 7822257256844736544822) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 9150612004428334268512) (lf 16040714443) (lf 16040714443)) (lf 2056381)) (node (node (lf 117110136316053) (lf 9150422813661565763608) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505339063) (lf 8043699252721969889338) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 1130512369127571492) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195163)) (node (node (lf 4228128799) (lf 8264952087519248678956) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 8412724209487914467392) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913024035) (lf 828753600028393480) (lf 6913024035) (lf 6913024035)) (lf 3244369)) (node (node (lf 15503646887) (lf 9371909854331165917228) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 8412724216084984234060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718383) (lf 828755801064947750) (lf 17114718383) (lf 17114718383)) (lf 963864884028997643))) (node (node (node (lf 9887797121270128132100) (lf 1144040757645852683) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879702701) (lf 1026930678417883190) (lf 11879702701) (lf 11879702701)) (node (lf 14295916739) (lf 1103473177297993736) (lf 14295916739) (lf 14295916739)) (lf 9445881521099734106302)) (node (node (lf 18143619751945) (lf 1026930676404617240) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639129) (lf 8412697184591615311930) (lf 12416639129) (lf 12416639129)) (node (lf 15101305037) (lf 1130500274902138922) (lf 15101305037) (lf 15101305037)) (lf 3326247)) (node (node (lf 15101075617) (lf 8043618180232095678508) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 963886881912307796) (lf 106115691389105) (lf 106115691389105)) (node (lf 134155788370084) (lf 6272586616372495335436) (lf 134155788370084) (lf 134155788370084)) (lf 3342687)) (node (node (lf 101166211170440) (lf 9372062976718496792620) (lf 101166211170440) (lf 101166211170440)) (node (lf 963883583378350274) (lf 9150548947436481200212) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2007267) (lf 1071965575314260038) (lf 2007267) (lf 2007267)) (lf 864791188308672523))))) (node (node (node (node (node (lf 286725) (lf 864793387331960843) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 7822284277342989189172) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514207752328) (lf 9150566961834990714964) (lf 110514207752328) (lf 110514207752328)) (lf 2023635)) (node (node (lf 11610988677) (lf 6862963498122637312024) (lf 11610988677) (lf 11610988677)) (node (lf 1450157) (lf 8265060179407863906358) (lf 1450157) (lf 1450157)) (node (lf 14698569923) (lf 1130507969201946632) (lf 14698569923) (lf 14698569923)) (lf 2105599)) (node (node (lf 10268876937) (lf 7822338305145354944536) (lf 10268876937) (lf 10268876937)) (node (lf 16711622837) (lf 1008908578226700346) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 138000118448170) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 2885984291) (lf 9371783753541599313964) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 116561655185492) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616103) (lf 8781343810401557757964) (lf 61029942616103) (lf 61029942616103)) (lf 3228009))) (node (node (node (lf 1089541) (lf 123158724870151) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 918833287144243252) (lf 24741897609229) (lf 24741897609229)) (node (lf 119860593524939) (lf 8265123247394833252438) (lf 119860593524939) (lf 119860593524939)) (lf 8121147447)) (node (node (lf 10805715081) (lf 7822230218754297856024) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 8265123229802647207990) (lf 12550840499) (lf 12550840499)) (node (lf 7986667591) (lf 1130514566540247052) (lf 7986667591) (lf 7986667591)) (lf 3449251)) (node (node (lf 12550627475) (lf 8412679151501408124952) (lf 12550627475) (lf 12550627475)) (node (lf 105015911211163) (lf 1117002671636545600) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862871) (lf 16845832296) (lf 140202833862871) (lf 140202833862871)) (lf 3440955)) (node (node (lf 11611185315) (lf 1026930677746794540) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 1117015866312949856) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 909804095912099852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375481))) (node (node (node (lf 11074117765) (lf 116555346771979) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 9371927873127721943092) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 9371954915616207143002) (lf 5436465223) (lf 5436465223)) (lf 2039929)) (node (node (lf 46732801155093) (lf 819738702179123224) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 8265006138411358617658) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120967193) (lf 137999044902938) (lf 8120967193) (lf 8120967193)) (lf 3211535)) (node (node (lf 12684894349) (lf 9150611964845915668504) (lf 12684894349) (lf 12684894349)) (node (lf 1564735) (lf 9371900858127027437632) (lf 1564735) (lf 1564735)) (node (lf 141302345490593) (lf 1130534361642156102) (lf 141302345490593) (lf 141302345490593)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 8412670155297269645356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 9150539935839179931724) (lf 117111747322053) (lf 117111747322053)) (node (lf 69826438324327) (lf 855785094605422618) (lf 69826438324327) (lf 69826438324327)) (lf 837753097467133963))) (node (node (node (lf 110511187435657) (lf 1035951066443415563) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040452267) (lf 900825490804703286) (lf 16040452267) (lf 16040452267)) (node (lf 1513262256791076940) (lf 9372063005305799114848) (lf 1513262256791076940) (lf 1513262256791076940)) (lf 2007229)) (node (node (lf 7822230218758660702340) (lf 8043645190834743672856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819292327) (lf 9371864826031473524794) (lf 12819292327) (lf 12819292327)) (node (lf 120410684874907) (lf 1130534359360454692) (lf 120410684874907) (lf 120410684874907)) (lf 3211553)) (node (node (lf 1318945) (lf 7084369473998944649260) (lf 1318945) (lf 1318945)) (node (lf 864796144299327662) (lf 9150611986836148224064) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363)) (lf 3424597)) (node (node (lf 11208532105) (lf 8412724198492798189612) (lf 11208532105) (lf 11208532105)) (node (lf 12027736546106338197510) (lf 9150611993433217990732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17181819056) (lf 909828290939273254) (lf 17181819056) (lf 17181819056)) (lf 1116987273641295883)))) (node (node (node (node (lf 548875) (lf 1035930175722176523) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 8412580087702768582708) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13490487432) (lf 1008922871877861460) (lf 13490487432) (lf 13490487432)) (lf 2056371)) (node (node (lf 918828891648401540) (lf 7822194189957278826520) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953460881) (lf 9371864823832450269238) (lf 12953460881) (lf 12953460881)) (node (lf 5704818709) (lf 137997836746760) (lf 5704818709) (lf 5704818709)) (lf 17249018081)) (node (node (lf 12416393353) (lf 8486421091800106762264) (lf 12416393353) (lf 12416393353)) (node (lf 136902151184537) (lf 9150611983537613340730) (lf 136902151184537) (lf 136902151184537)) (node (lf 69825498701855) (lf 1130514568956166192) (lf 69825498701855) (lf 69825498701855)) (lf 3326257)) (node (node (lf 12013838499) (lf 7896071249239915102252) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 1008923977697722454) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 131407143526599) (lf 8191102043237306908684) (lf 131407143526599) (lf 131407143526599)) (lf 3457387))) (node (node (node (lf 4630585349) (lf 981896874993221643) (lf 4630585349) (lf 4630585349)) (node (lf 3020201997) (lf 8412670159695316156468) (lf 3020201997) (lf 3020201997)) (node (lf 44535388921925) (lf 8486511197877514797142) (lf 44535388921925) (lf 44535388921925)) (lf 7986798647)) (node (node (lf 1204243) (lf 8486313005409049673752) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1008906379203444790) (lf 12282388643) (lf 12282388643)) (node (lf 14967038151) (lf 1130494775867523092) (lf 14967038151) (lf 14967038151)) (lf 3211529)) (node (node (lf 119859250946194) (lf 9371909843336049639448) (lf 119859250946194) (lf 119859250946194)) (node (lf 9224218816401005428890) (lf 8043699256020504772672) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1008928926708973774) (lf 138001460625470) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277119)) (node (node (lf 125905692565667) (lf 1144024268058640428) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 1117018065336205412) (lf 15235375299) (lf 15235375299)) (node (lf 7449960523) (lf 8781650055176219508748) (lf 7449960523) (lf 7449960523)) (lf 3473785))) (node (node (node (lf 13221798021) (lf 1035945568885194763) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 9371954894725486215220) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 1035947768177016922) (lf 6375989323) (lf 6375989323)) (lf 1153058410315284664)) (node (node (lf 12147925139) (lf 900822190256504856) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578662) (lf 963880283903017018) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1549304248956256280) (lf 1130507970812559392) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 3326223)) (node (node (lf 846764701211852940) (lf 1143997876692402200) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823350956079) (lf 963875880487796800) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564941984) (lf 138003608223824) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293511)) (node (node (lf 10847144912192639614982) (lf 9371900847131911159852) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 8486466156383682871372) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503516619794991923246) (lf 8191210137324945391642) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008889885857349643))) (node (node (node (lf 106507) (lf 1035953265466703883) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 8265006136212335362102) (lf 1450033) (lf 1450033)) (node (lf 184724396580940) (lf 1144039658134257764) (lf 184724396580940) (lf 184724396580940)) (lf 69826438225983)) (node (node (lf 14429905043) (lf 864774698452910104) (lf 14429905043) (lf 14429905043)) (node (lf 106115288719541) (lf 8412670162993851039802) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224362949183415074970) (lf 1130507971215212582) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195173)) (node (node (lf 1297089473536073758) (lf 8043600165833586163756) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1144019321196298414) (lf 9372062987713613070400) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139264549) (lf 7231790286609372577804) (lf 57731139264549) (lf 57731139264549)) (lf 3440987)) (node (node (lf 12416589989) (lf 1026915280154820652) (lf 12416589989) (lf 12416589989)) (node (lf 118210990497987) (lf 1144026463994724428) (lf 118210990497987) (lf 118210990497987)) (node (lf 974947) (lf 1071957877524906022) (lf 974947) (lf 974947)) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964048203783) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95669055742114) (lf 1008916279774150708) (lf 95669055742114) (lf 95669055742114)) (node (lf 99739700883462732043010058) (lf 1026937270387376212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9224480056518695862450)) (node (node (lf 9961593105864873558022) (lf 8412490000317058220056) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1466419) (lf 8412670160794827784246) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364884) (lf 1103512759717183496) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248821441)) (node (node (lf 1269787) (lf 8265096191712208519192) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1144016568390074426) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 134703463465030) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3506485)) (node (node (lf 15235080355) (lf 8486367059599694495788) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 1117010368754810966) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 765688907835981836) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 112157300195335) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 8265105214304626065460) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 8486529212276024311894) (lf 5436448781) (lf 5436448781)) (lf 16712130775)) (node (node (lf 12013707411) (lf 6863008534118911098904) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 9150611981338590085174) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120885333) (lf 1130496975293464602) (lf 8120885333) (lf 8120885333)) (lf 3326217)) (node (node (lf 10403094669) (lf 9371927857734559154200) (lf 10403094669) (lf 10403094669)) (node (lf 12685107373) (lf 918839884214009920) (lf 12685107373) (lf 12685107373)) (node (lf 1144036915530088654) (lf 1130512371275055172) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3440961)) (node (node (lf 15369347237) (lf 8412634126500250615852) (lf 15369347237) (lf 15369347237)) (node (lf 11953940561512599404548) (lf 1144040762612105318) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13355938164155175485482) (lf 6272640667264605274138) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3416479))) (node (node (node (lf 1122313) (lf 1008926169741606919) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 1116991671688314932) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 9372063002007264231514) (lf 7449862223) (lf 7449862223)) (lf 2056379)) (node (node (lf 12147957909) (lf 8264979098121896673304) (lf 12147957909) (lf 12147957909)) (node (lf 12416639155) (lf 109963645894714) (lf 12416639155) (lf 12416639155)) (node (lf 1558297154224275482) (lf 1130494776941264932) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277077)) (node (node (lf 990895282450497676) (lf 7527082324569524437036) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 96114251522628260181950494) (lf 8486484164185122619456) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913040483) (lf 138004682096720) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 15503515811) (lf 8486466138791496826924) (lf 15503515811) (lf 15503515811)) (node (lf 125907840311429) (lf 981896876067078220) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911055) (lf 828753601907441700) (lf 16040911055) (lf 16040911055)) (lf 1143997876691730443))) (node (node (node (lf 1155085) (lf 1144039658134208523) (lf 1155085) (lf 1155085)) (node (lf 167130062790702) (lf 954873084379824182) (lf 167130062790702) (lf 167130062790702)) (node (lf 6107619411) (lf 1130480481410842632) (lf 6107619411) (lf 6107619411)) (lf 141304358887615)) (node (node (lf 14362787992) (lf 954873082366558232) (lf 14362787992) (lf 14362787992)) (node (lf 12953526455) (lf 8265105217603160948794) (lf 12953526455) (lf 12953526455)) (node (lf 14832853197) (lf 137999850012710) (lf 14832853197) (lf 14832853197)) (lf 3227943)) (node (node (lf 15100813465) (lf 9371765739143089799212) (lf 15100813465) (lf 15100813465)) (node (lf 175926223028256) (lf 112163608674380) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134550210374361710628) (lf 8191020978444014092300) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3211615)) (node (node (lf 828759099600830600) (lf 9150620983040286703660) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 127008023060679) (lf 8412679184486756958292) (lf 127008023060679) (lf 127008023060679)) (node (lf 1666396739890462770) (lf 855785096081817648) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116991671687872523)))) (node (node (node (node (lf 1335443) (lf 1008911876090232839) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 7822338320538517733428) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 9371981933915436531796) (lf 120410416455883) (lf 120410416455883)) (lf 2007221)) (node (node (lf 13825851536) (lf 9371720692151699734552) (lf 13825851536) (lf 13825851536)) (node (lf 3959873587) (lf 8265105215404137693238) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 1130493675819008012) (lf 1761367) (lf 1761367)) (lf 3227907)) (node (node (lf 10404368998033136959498) (lf 9150539907251877609496) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414162721943142426) (lf 981894682815184960) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 16443179088) (lf 123710025195735) (lf 123710025195735)) (lf 3424567)) (node (node (lf 1351717) (lf 918844286689706028) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1144034165542338650) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 909828289194442764) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 1008922871206674439) (lf 10000343173) (lf 10000343173)) (node (lf 846773498580123788) (lf 9371909858729212428340) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 990904631520952460) (lf 1035945569153761366) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114783927)) (node (node (lf 1728659) (lf 7822239225953552613400) (lf 1728659) (lf 1728659)) (node (lf 169328347742228) (lf 900825491073138746) (lf 169328347742228) (lf 169328347742228)) (node (lf 8120885273) (lf 1130512368456482842) (lf 8120885273) (lf 8120885273)) (lf 3260685)) (node (node (lf 14832328845) (lf 9150593950447406153752) (lf 14832328845) (lf 14832328845)) (node (lf 1581245) (lf 8265096213702441074752) (lf 1581245) (lf 1581245)) (node (lf 53332689952801) (lf 1130514570432561222) (lf 53332689952801) (lf 53332689952801)) (lf 3195205)) (node (node (lf 99517413499013) (lf 9371864818334892130348) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571876035) (lf 7896161338824648720460) (lf 125907571876035) (lf 125907571876035)) (node (lf 827469) (lf 7453250302382673575962) (lf 827469) (lf 827469)) (lf 3441023))) (node (node (node (lf 145137145552902) (lf 119853881704459) (lf 145137145552902) (lf 145137145552902)) (node (lf 12819243183) (lf 8043618185729653817398) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 9371972933313251541088) (lf 14966972615) (lf 14966972615)) (lf 2105589)) (node (node (lf 12147925125) (lf 9371783742546483036184) (lf 12147925125) (lf 12147925125)) (node (lf 12416639143) (lf 8265060181606887161914) (lf 12416639143) (lf 12416639143)) (node (lf 122610379350219) (lf 1130514568150859812) (lf 122610379350219) (lf 122610379350219)) (lf 3244315)) (node (node (lf 6375612447) (lf 8412526040109193527340) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 8486511185782886891584) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181459523) (lf 5682263784414951669772) (lf 7181459523) (lf 7181459523)) (lf 3260753)) (node (node (lf 127005875364007) (lf 8265123224305089069100) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 8486511192379956658252) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773452495) (lf 828759099599880230) (lf 140203773452495) (lf 140203773452495)) (lf 981879282806915079))) (node (node (node (lf 1207006484530044938) (lf 136347495776267) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1450159) (lf 109963377459254) (lf 1450159) (lf 1450159)) (node (lf 14295916691) (lf 1130494775062216712) (lf 14295916691) (lf 14295916691)) (lf 9445881521099733975230)) (node (node (lf 2214797333) (lf 1035937875659374616) (lf 2214797333) (lf 2214797333)) (node (lf 16711622839) (lf 8486484160886587736122) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 138001058709546) (lf 1843421) (lf 1843421)) (lf 3162411)) (node (node (lf 123705863905425) (lf 8264979109117012951084) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691389089) (lf 981901280421822548) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099004218327990436) (lf 828747003226963980) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 101166882275464) (lf 8264961099116549947444) (lf 101166882275464) (lf 101166882275464)) (node (lf 1035941177416278210) (lf 9371909876321398472788) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 2007251) (lf 8191246185913173721150) (lf 2007251) (lf 2007251)) (lf 1026920777309929483))))))
set_option maxRecDepth 524288 in
private def p29444 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e7e01480789f3b342c7c18ce69f3701e46504f998b3217827cbc2591a153e561b982769e0314fc2364ec788ae3b1a555cf0103a1297e32a86530cae2aac1a58a5e8e5f1e5c3974ee3812e3b8c0b847058ef61c127c9c2610bc13e0e0c68f828e831e943a04f91831a08fa7c7c7310ea13e3632b823304313e2e3bd86e29e473c8c04b4f898d8e025a775c317012e3bac08e4e27812e11b471386c49f0f09842f24f85877e387a7c1c6570462086a7c0c6e902d53dfe028807900b63df635886bc9ef70c5c1044f7980e6082275ecebd016a05627bbc34b06e93dd632b8f6a9ee71ef4392c7b70e493dc63b18f6f8e621b0a360c7050ef61b027b6c7ab0e6d3dae0c9826304393da631186489d231ef43b6c7b70ed91c8e74887228f571eb43d54f678d9a025a7b2ced119711d963db87649ec70a6c15e4f1180a6195c76681cb1e2232da7a6cf4d0ca6195c1b54e979d2e1c8a7b0c65305220daa7afc62b0a1a19d27aecf4d1e6d3d6e14d82ba9eab195c7aa4f59831a086a7abc6530cae3d341b74f558436007c75e469b9d9a1a6c3794f538cb207bc2f64f5185220e327a7ced119753d36136825f1df53d2e14f835306351ee63dd87b91d511b4e36987b50d5d3b060538ec09c47388c63c4f498cb217b27a3c5a30bc13d1623185329e870e7400b4f41816a3af279bc6530cae3cda79dc2db01e1172e14d8f3a83a7014c36586f9012e172c0e94ee9812e3ba43804f3f8caa34147258d029e7b1e9437b46e98dd21ac63d286b08d371a6c38382769e770aec742831a9e731eec3914f3786d63cd617b836e9e6719547258d429e633a943244f2f8e023c0c13a4e43807e390a753cea70c913cb6679858b1a7d1aee3da86ba8d571aac3dc86749e57350c7848d4e9e5309347834f278f6a1c02780cf010ded3c960298f0e9e13117c7844f238d8a1ecc35c4f218092023a77fc03d007e055a352c751012e1a9436746a38de61bec34d86a30d5a1d3c77f4f1f8d92025a350c0970d8a1b2434d86a10d5a1d2c77fceff00b93c7604b83e70d923c6e3d2874a9e3308dc10c4f178a6612ca78ac6fb0ef61d3a789c05300aa33c2788c18304393c3e0c481cc9e1319543298f089e1b0bdc0fc4f0b803e0872784c4af0a6d3c1e04b86c50d361c1c13a4f059c963512781c7b50e113c063d286c88e1b1a8c3864eff80120f9a77ec07100e632da764c0971d921ab2370c7970dc13bee32c85e69d7f197432c86570ca6028c75f42d98cae194c1be82d906d13b7676e86f29df31ecc3794ef78f6a1b7277ac2431de7063410e4ef18f661d1a777c44700aa058c04b86c50d921a6c35087590e96119c28483e49ddb025c775c6dd1dd31ed43634ee78cae194c12f838106d53b96372816c9d83197432c86570ca63b02771cec90dc93b8632b865306fe0daa76fc0b301e13b763d986ac9db71b9c76cc7b50da53b5e14883949dab1a8c37d478b8f6e1e2a769c6fb012e1a8c3664ed18cae19547654ecf84ca0862766c18903953b2e05d812e9d931ecc3624ec78caa114c2278ec59a8e392c6a64ec381320dba760c09901523afe1ca836a8bf7196c30685fb079a125275ec6570caa04ba75dc45f0a6d38463118e109d7319642f24eb78cae194c136836a9d6b0a442f64eb38d0e175433e47218c3a0f1c28084948d531aa43904e859d0a1c8a758c6331ce93abe1488ead8d2a17b2755c08508813aa631186749cdf39bc3914ea7857a3a963d487138f6e1c4a750c61f1d411a9e3d586a70e6e0dd2751c69b0eb211a2750c2a505893a7e34686391cd90bee31c86190d220bec327464d8c321a343264e9d8c321a343254e9b8bea0af274cce3f00493a5e35587329d2b18b433a43098672035c1844e9382d20dda748c6ab0e660dda747c37705a23a36399871b8f761c6a184c619054e0c241624e8b81b2054a744c61d08f2140c06c84968e2b1c541bb86a70e6d3a1e3dc8e858f761c42741c5030cd53a0626089c69cff0a6415e4e7d80d6103273dc9e71cf312ec4ea4e778c6e39d63488619061a193a3d1c7a30bed1d9e3d687669ce7194c319867c9ce31dc43c087289cdf1eec3d34e6d8c32192a735c17d0aa539a6353871f05a1399e2fb876f0f5a1e8a732c7ad0e290a0614a8281013d398e282808502f60552730c19b04ce085a70cc60b0bfa386272fc33f0cd5397613282149cb7098c10b4e598a020f4c21d457b8c3615ea72bc62d069a0b3a72ac01900420f6a729c18f031a0cba728c32d065e393e0c68e4d84ca085a11ac18d046a0852712c3a71c49392e22c83a70855194634786509c9309d437987b30e0d0cbe32b832e9c8f117c257852e9c8b0ffc32083fc9c87029c088806c9c830cd415382c29c7f063c0c886169c7b11641fe4e3b88b610aa71cc6330c6e14c271bc5e50bda098471ac463013d38ce27e843c9c631a44328446b888a11aa2a1c50b0a851dd63d987749c5f13f42204e2d8c321942715c6190c66193a714c7471c4f1ecc3ac4e2588b2108a711cc8d09a63242710c61f037616022a2c5450cd5387e0e281b10049387630685ff1c3714141a2866a9c330cfc70bc5050cd5385613382188f071edc3c14e1389fa19aa708c6490ce61e9c707c7bb0f71383623e847f0049382e14f8349063138260c9826303c1381e284847709a9381658e84bb1641) (ReplayFast.packedGroup 6 0x964038816100a2025c36487a50dee1d2c36287b30d5a0f8c66b8cf31e5a07340e88015000e0b341f68059093e3e3266bc07100a2025c36487a50e961954329839d1f36335c04e8d198a6e127c1f24cd78d8a1ecc35680510cae08740c68d1919ad3e6e1ce8051012e1b243d2874b0caa194c32b858b07da127c29b809d043a060c3db4c9f80e2014404b82950cae096c7c18e290432087410f8183193e3e6c7cfc65b0caa194c32c845f1f7a14ca7cdc6c50f661ae40388cdd194a00b403c4c9f80e2014404b86c50f661ae464f802d1f3601447d44c9f8d8a1ecc35c80711f3e327a685c25900e2058402880970d921e943a58d0519d2342c7e1cf091a05342e2c58f431a0d339e14a8fc31a9a339c2228d5699cf342c7ba83471e0a05840388051012e1b1436487b30f4a1ab43a58ce71e333c246a34ce7873a014432a86530cae0f9402e849f005200b429b8cad19ce027478c4f9d8d921e9437b86c50f661ab46858f7519f60d1c78280510cae3e7412d81851f4208740e580fb003e3f3e16680f09f9b3f1469f84451a853f1622684471a913f0e7a486550ca6118c299865b0cb209847dec5531f7302ac04f4fa98b161eda7c6c0fb01ed38a612d8f8c9a7b34bc16cc2d91a4134ee7e184289a3300b402e4d1186fa346214ac2951d71343e0288fb91a7933f62dd846899c300a403e4cd38b161a82366c0970d9a1dec3cc85d28d373f3410442958caa33f414a8e4b08ba109c2158d45085a0e5c1d08d3b005e353c0388051088e1a6c122826d1a6205847e3469b888e194c2f0858308d238a4777429599fa352c03880511a9e111414a824504c209b41338d111a6234240b082251e0d0a5667e8d4f00a2194c32b82951a1e3424670809102c2056c6988cd306de0dac77382cd05ce0dc4688869b19f1338632985e10b0633f46a5844500e2014432b8f371a620dbc6708f431a8a3e6467c824f1f513d0e2228051073a0f9a79bc6530bc2160c222807100a2094404b86c70d921ed43d286dd0e021d2c37b84151dde35147cc8f0f19f13bbe02883e69a1f196432b8219013e0a342f6429599fa352c6a782951e6e34c2670cd4b088a01c4028874b0f4a1b2404b824f05ce33e214accfd0136111414a807100a205846708d0904a2025c36286c70f661ed43ac870108d210b4209842f0862083469d8cab043e3c82670c0510cae3dd410e8cf9031a09547e28ce099fb3d0c1368245013a134c32a8cfd1f9e34b46978427085610b41cb8eee99fb3d0c1358261048a02742698163052a01c4028865519fa343c7258427085610b41d08fd31a8634e42298fbc9fa7058c038805108923a8e04b8ea30d89343e0288d491a1e33cc2248189012e1b1436387b30f6a1c1c38082751f9b16f41074cfd9e86099c269816319f93d0e32d86551fa63d0c3298fd31f9a134c32b8d2d06d60a047a44fd39f9a134c22e8fd29f9b0a5432d86551f9a09447ee845d1e873d0c2134fdd89a6058c03880510ca6352422480970d8a1b243d987a50eb21d2c37b8fdd0bc2160c7ef8d3f1f323c3c6794fdf88920144236850907d53f7603884d31a92058c0288449012e1b243d2874b0d8e1ed436e86c50f661ab42308d3f023a3f5e0578013000a0f9402d849f01f603ca7d6c0511f593f36269816300e23f347ec8cfd99fa3cfa7e6cd490892337a7a1c42b0742110404f80a51e910a5608d8119052a3afc698826d1e6f3cdc6914ebf80e2195c18b8d091eea099c7ec821d19f2352c0c1818d04aa33840168d4f00a2194c22287b7012e160c36385e10f6a118434e8f431a890a5632b8fcd1fae3f3c136865306d63cdc269865b0caa3f4c22e84270856027c1d082951d7e11027edc2e70b453f5e2698fcd0caa3f4c22e8427085610b41cb8fd7048a09b47778d2e9faf134c7e9865508ba109c32d842b07421104042809e9fa734b41368f371a393f36269811900e2195c18b8fd31f9a3dd4133821d03063f5c7ecc65704ce0874011865508ba10aa7ebc0510ca634fc6a48cf308c2112412a8fd58bc2160c3db4fd3862e046467ec45309a601c432d86550cae337c22e8427085610b401183970742110467e8eef1a0e3f46133821c9ddf01c47774cfd8cae0914125809f043a029467e4cdf80a2195c6828f7504ce0874679818d04aa337c7e2c097005a3f127d9cf991a851b3e36780969f2f16d420a8fb29a6b3e5c12882531a563e6469a4f979eea34046818f991f2d3f2e7cb8fca9d8b19547624fcf8caa34ac6988e4b09a634b27e6cf3f09a634227e5cd0104a634d27e4c66f06ad3f1e04b8fc58d8a1ecc356805c9f8710b42334fc180a2009c02e4fbf8b6a106a7cbc2511f2d3ef604b86c50f661ab47ddc0511f7300bc02e4fb78caa1d743b187a50e621d2c36783e7012e0e5c1ce825108563412713c53f1c4d3ed6358875c9f6708342e184189f33194c7cc441584a20c5c0098015024a105410746a180a21a827d8ce4b1a953ebe36280969f5b001c02e4fab9dfa32dc7d4c1890f6d3c16782825704b233ba782ccfb04aa34d2769cf051a952d6e2da8b008f6f3b4c0e647a18f6e1e842fb4ac583120c5c10f820894bf1954329865714be0d241a68b0294db1954329865714da2d6c1a98ac49f4301447d04fa78432087c7cf4fa580a2017a7d1c49f0a7214c27d0c02d00b1)) (q (ReplayFast.packedGroup 6 0x35146a3866f16060c5c6818d1184b6332a57ac161041a01c402886550ca6195c1f682610bc2160c6658d1119f233a41288317012e2c0c56886c507ee1ecc57a87590a1a11b2688c16100e2095466fc051012e1b143d986ad00ba001c3db4ccb8cae0864659c28d013d105608484151a56118475c4cab9a96342420b8e29086232aa20ac10900a2083420a8eb899633e74090c317024132be337851c99431b143d986ad1a1d10560b08443013a01c432b845d08c234fc6788255012e1b1436387b30f6a1ae436e87010ea62b1420b8009082a340c7148219194a087c03e4ac584aa026c038842d085e10c469b8ca51c5201246818ac5011d04261f181091a312f4e7df843119d238a46504751885a11a217cc3e307ca0fac1cb839d1e663cb46a64109821234c467781631d72111c106807100a21174696839d05f23d0c232c5891a650be63a4874b0f6a1e943a986c9082e025c218824f194638a46804109888e0f8c038805102c20be47828465012e1b1436386c90f661ed43d286ad0eb21b743a58751093e04245e980fb020a016c004802b1dde32cc2c58cae97a719540798bd3004214e469d4109841a045c32e865b0c1e180c65880f901e60bb408481528ea31b243d2874b0d8e1ed436e8161088e0834038805107ca004c08f42f982c2111c03880510ea20be404b8255094633e217cc751093e0be40b0844707c6083402880570caa194c32b86c50f661ab43ac846d0a722f4c07d805b081a00145688b9f0a1a3afa5e9c09b0c1e180c07b8181070e0bb23a8c45d02c20274223807100a2195c58f809704a2095466f8ce9073a38a410c83e51942087c3a884311ede338258fc0510d8e1b243da87a50dba1d2c14a83e485f311740b08447041a01c4028865b0caa19642a782f9012e094412a8cdf19f233a46658e290a7e10f4650843117a50be622e844707c6083402880570caa183c30186530cae1b1c36487b50f4a1b743a5829507ca127c65880f901e6103417682f915a22e7c1a58b1e9963058403880af023d0a560b0820d00e2004c1ce8125062e337a106c20d1962348414a8eb90ca6196432b826b195a34ac1b58d110bd90a5614a8eb89e7f3c246954295852a32c40b88f489a4334847a44d3d872e0e747998d489a7309ac69c4d21841a348479f8d3c9f2f194c32b815b199e3e36173836e9e7f348412e8655052a194c65885330a7214dc24f80511d7234e622386530bc2160c69c4ee79dce34ba64fc45507c619543298537093e014464f8397073a3ccc79683ea9e6719542154c9f88aa327a69cc74707d534861f18cb11a330fb475c47478e8e1ecc3ac846c99630a54654c4631d711bfe22f8d428dd3097404f469b995238a468343ed8c16180c3298d18841b0a5432a865307da094418b820d08b614cc374869b19ce3d2234dc655052a116c21583a11c9634dc0388cf1031200bc028805d0d5a1ecc37f869a8de716f410446e98dd2195414a8653041a116c29983ed0cb2111c3798ce70bd91bce32a845b08560e841cb802104a201c40288cf71a720624017805d0d5a1ecc34c86f3002e3b3405882cd196203c40848d2099cf195421583a1084e097404f80a51c5d1ba61068655052a116c21586530a66109c21683970a6e127c1f6825100e2058402880970d8a1ecc3ac86c90f4a1d2c673853908ce3cca106c295041a3f143748f8c995b09ac7cc46e9852a08347e2844508d73c246a141718c16180c32982610bc23e7c2d1405f80be1ba40b8420d87da09440b0829500e2014404b86c70f6a1b743808753041a11ac6568f8c88d708341f6825100e2058402880970d8a1ecc3ac82951e7e3c64795846b1f1b3c2469f4f2b8caa194c29985391e92343612e846d1f6511ae32a82950ca63cfc299853907da0944038816100a2025c36387b50e021b143d98759062e141c6868189041e104c2358f2a9e8f01443298fd49e7f117c2318d46841b0fb4128807102c2014404b86c70f6a1b743808753041a32b436287b30eb21ab418b8d491f5a33f41074d0f80a2002402e4cad862e09440b080711f2d08361f6825100e2058402880970d8a1ecc3ac82950caa194c1068d4d08c614cc6a4853908d908361f6825100e2058402880970d921e943a586c70f6a1c0436e86c50f661d643568317052a195432984151a1e335c1f2842d082610c424f8fc1041a14dc10f809b08c6023c6564d1984c23d1a687c0510caa194c68c8cdd88c6355a66bc0510caa194c1f28fa308cd0fb60b0829500e20fb42088cd719ba3f646878ec508963cca687c455088e355a66ec4111e7e111c6834cd78caa194c22d8537093e10ac1d083970046392c1a380510cae33747ba8fd9043a3c1412d80970d8a1b243d987a50d5a1d2c6878ce719ae33c2673c05107c9337632a865308b614cc29c842b072e109c21684111e7e327c3a387b30eb2119c68343ed99ce0fb422584511a910fb6673825902c20a540388051012e1b1436487b30f4a1d643a583ed1eea34147e18f7500a21954329839d1a0e11b47d183e4993f014432a86531a310fb6673825902c20a546858c9f07da0a540b0807119ba34367848cf099bb096402880971e12335e36487a50dee1b143d987070d5a096402886571a1a335c10f821b003e060c0c681cb19ba0b347d080fb01e1335e12c827487db) (ReplayFast.packedGroup 6 0x3b346778cf319f2134c10642098dae0822362c44308c23c4c04b86c90f4a1bdc36387b50dba118c02b86c5062e1b5c0fa81cb18fd1b5e0088189024a33cc2698cf88d8b015c0fa8c868d4b1b2c3cb87790886341465b8d031a0e342466684d30a7e128c28b43558f2e1b5a16cc46307d9015e7a482d900ae194c32b825f06d60df47b2416b86e605aa16ccf491d721d2c13080570cba196c32a865705b21b1416c82610d4a0d541f686f31f3e2bd2379c65304c20b642f0858300ae01441f68f9f199610547688cb504aa3eaa352c3e307da0d5614986e885b3015c1aa82d90d490d5623086fe85b3015c22e86f31da20b647ba805708c61054221809b196e09441aa842d085e10c465e8c9d00920a1c04742d980ae11743798ed105b1297e12a8ce885b3015c2318415088632d412a82d90b12331a3a5c0571e9d1b16661812f016a1b1404f46ff80ae3b4465f46f39da23302362c0a50156056235ccef10d591a967688cc288d73c2c097441582ca3b44662435580ea014475142d980a201d43528f42852b09fc04f420d94be29b2103c2fd05d9042672585a680af3d24084825d00ae110c103820d040e110c22684530caa194c6a78d4919ce14ca103c4430caa194c223844b088a2bd47628533195a339c69f40578212097402b820702c23b9c7cb42078212097432986571f1a081a106cfb31d71081e1038057021209747ba820d052a3ecc69786b91a0e10546ab42958dfe0a5468382d91a5e0d5420ac6550ca6195c18b866f16050b666ab829588c2350a103c05702120b6402b810904ba3dd403882071d72014432985e11a0e160c6978d3d04a23c72103c05702123dd410682071f9634bc0388051012e1b1c3da87010dba083432a8657052a0c5c580812500221bca14ac05702123dd468342078caa195c22e8d491a5e1054683405782120974235805702c23ee47cb405780ae0424329825d0cae0dac235828080af11ac084825d00e2014402b8d35012e1b143d98759040e0a5475c46b984ba3dd410686550ca6195c1aa85370a663c6467386b9062e2c042da8f9f1a7d1ae62578d0286ab195432b8d451a123564725831716b6352a14accad1e563512103c07100a211ac084825d00ae34d404b86c50f661d6475c846b021209746568d0d0a7e3ee4668405788d6081c75c83e3021209747ba829500ae34c214ac0510caa194c29b8533093e14e469c4057841a015c32a86571a123cdc18b874b1a95081e75c846b021209747ba820d00e2014414a82071f72333a103c507040e389a14ac10904ba11ac32985e10b063dd47dc83e3041a01c402880570caa195c35c8355199a025c18b82950e972b44213842b0776102235ccfb71e0111ae23581090ca6097432b8f8c88d73ae40848f75041a195432b846308ba118428c846b1a56340c20a8d3e8a3305840b18d3088d701c40288519012e11ac35c82511a291ae60848f7508d633fa103c65b0cb2059c29f854f040d1466235846302123dd436287b30eb211b4691845d19fe345410686550ca6195c58f83170a1a2c0a235c1e902110d5666782511999081e32a86530cae2bec6238c45040e0d5468042958d921e943a586c70f6a1b747a18eef052a34b2084c10905f3195c12f8f6082e32aac04b4121849e3b32084c1091a5e0424106812108860be40b8846b08aa355a17cc4430caa0be47638d5908aa11447d88d1885f3110c32a83ed1c96353c2278d4882430484084851902c201c402881711e0a025c36487a50e960be464f846a8d37040c0b642f98caa194c29b849f00a20be478c4519841a195430586030ca6195c04e845f08c6116c66e86ff19ee35242d3858b189e2bfc62885b50696342c5ab828b043104860b0807100a20424090869b1e0a025c36587970ef21ae46a78161041a19bc6578519041a195430186530cb239b425d8c568d7305840388051012e1b1c3da86dd041a32c234dc261199633dc683825503123d1a090c1610212083403880510caa194c32b809d02423c1404b86c50f661ae46a78d570cde2c0c18b8d071f4e1a6a20ac3170b662c02090c161021201c4028845d08c2352467b8d43073a095404b86c90f4a1d2c1f385891aa504260848ac50242042432a8653195214dc2998171093e14e479f8747082932863da8752824304240908ac58886111c225844502e23b12090c109024205c47828f0915892f4e12d809e958b19543298537093e05c4038816100a2025c36487a50e96105436387b50ea61b143d987590d5a14cc29c8d4708ce10b456284271a7d2b1610680711a1e10c47df8ca51c52340a20ac05105f104860b08109041a01c4028845f08c6116c78280970d8a1b1c36487b30f6a1e943ac87530e9604846788cf319f60e745e98cd6824301c40b08051012e1b1c3da87530e021b143d986ad08c6117c22d820d024234fc5628d0f082d0486038816100a2025c36487a50e961b1c3da86dd0d8a1ecc356820d02420c5c7eb8124824301c40b08051012e334c7ce410980e2042420a8af5024234c467781631d72194c13085e11996160c680824f19bd2bd632a8449088a3b4a090c4150212083457a8f051a3201c40b08051012e1b1c3da86dd02c208340388ca10242195472586cb0f2e1de436387b50ea6058410680711f3a32ac337853b0a31346632a86530cae))) (q (q (ReplayFast.packedGroup 6 0x343623c84949a1714a43448d049a0f38dc2a44d058bb619ea681c1851f423b740e54d018c0a193a67fc2a5058533ee22f840099f311243c04cf78c7a1a24293867e99e700a421a8cf180b633be7be807a99d31adc3b1846c99cf178c3354cd186d60db419c8cd099c3112c7514cdd8052016a66bc4d10249334e280866a99a30ab41974ccf868a0902536c187041629b40d14ccd88f21c82665c54108cd331e1cc83e4998b02cc07c4cc38b060ffa65ec6bb0dcd32ee0e6801507cd32e617482e30c2d32c612485870b9d32be1368e34995b117c1fe4cab85360c62654c43500f5329615d87130e6a0dd2651c54102d908e611c866a993f0e7c1ed4c9d80460f7264ac5411f4a1acc375816c992309242c38e490399323e24780c8991b1504645c7811dc931ee63d8366990f0e7c2004c85862a0472640ce3f038d31fe358805c98f709b433d4c7984da083263bcf3d0eb9314633c826d06d9313e1e48e190af52d6e136809e96af0e7c1ef4b1f874a0e8c30b4b0382c61e0257fc44b08d119de136867706d92bee3428e2a95eb151c3354ad18e361c4252fc24714bd2b163468e2c95570f2421d4a6d8de21c0a52fc221030e3cbc10547bb8f6603ca3dbced50d6a01723dac1031f491ece32282ec8f5b3c541f3405f80a2017a3d2c0530f6d05c6029817083a7095c0e946a380aa1a8a1abc05306ad1e8e0398f7a8f3f1124780479d84963e523cdc457195d1e660378f7e8f2f195c728479380de338202ec05100b9016e028805a823b01c408e41cb80a6072a040c06f0101082e039820a823f01c408f412580e204921f4c05507d10f9e02a83e680f301bc03c441980ea10621f2c05507c90fae02a83ea839f014c0e741d180a6074220bc075082d01ee037807a80ff01bc03f420f80e6083a20dc0750835048e03881228c9718643254465821a11923c7c7ad0f451c7e3d6871e802f1e9400b47878f4a1e1a378c7a50de11b563d286d48f031ecc7d746998f661a6239dc7b30f251ce639d87388e571cec39547198e761c623bfc7810efd1dc63c087708f131e743c747858f3a1e122fbc7bb0bed1cc6398879a8efb1cc43c4477b8e621df23b1c7310ec51d1639887448ef31dec3cc476b8f2e1de239fc7970ed51bae3cb86ea8d3b1ed434e46ef8f6a1cfa34fc7b50ddd17de3cf85f6802f1a7c00b469d8d3a005a34cc699002d016602880588243014c09047578c6a39b23a9c6531d65194630c86508e971864718457d8c3615f2163c61f058d0b2630f82c88d07194c34146818ca61a0233ec6530cf90cb632b832c8cf7194c33d467f8ca619fa24bc61d092d13ae32a84ea89db195427644ef8caa13ba274c65509d1160630d85808aff186c2bf449d8c3a127224cc61d0931125630e84948937187424d42c58c3e0b12165c61f05950b0e30f82c28c9f186432743318cae0cc2195c657065513c632a84f085f3104417c472d8c6a3a72380c61f1c811bfe1d38e3c80af015c64346fb80ae325237bc6890cd51bce08680f080b33e0402c46dd820a3b7a02fc54100bd1b6e34985ec8daf12bc365c6930a91054608580f0829f0544334814e8c9718dc32546c99e061c021c9cf8b0df50d5e12a8161062e3b341ab86f70f4a1cb21c5c3930cc60e2a363c50d13a11b16398875685f30be403e46a58f661b6a03eced100f9146602b8c8480fb01f47a4446585be03c203ec07d03d6015c0f48c84882b3ba410743ed84423c1a16cc2670bc1073602981cc8413197432b8ef50431025e365809680fb3d2475c86570412096c10e80571a22118c230807d082a31e203ec2091a221184231865704b6087402b807d082a321a03ec07107da082412d86570432087c10e8e291f063c4c16c8fcd082a015c03e8c8c882b007c30786030c1a07d417684b301f101f602b8c7f191e31ec63b8255006610c4791807c8413082475c83ed88ca32ec1f6841488cb14641f6cf0905b10836230809e84133ae4130820d0156027c10680570c061834231846104120fb463c420988c2118c10680570c061834232820907da3242232c0570c06183464683ed89661b12104c443041a02ac35284651dfa134c10487b50e921ddc1f6810b0d8a127c28b853905220602362c10b0c1e180c07b81f505d90fb626984611e26118c22180570cb6195432986590cae321c6458317073a2c0c1f6854915f50fb628683e48413134c2308463088602ac32d86590ea60fb408582091a5e34ac1ce8417085a10c4651803d011e0a0c2a481808413118c38086dd09a6195432b8317041216f458043ed8e02015c63f8c8703120c5c2d9820e841b0984232805707da31e4054820d013d0fb613086a508ca3bf432986c507da178478485830d8e33e46a58d4f00a6062422287b68d8f3c2413080570d8e1b2471146c78cb2196c784854f04c2015c3638317190e1b26054809e8d8f098402b86550cae2bec04f80a90a76323a362c46504191a9602b8c8103ea33fa232c46504a2093c677446594be3402106c4611e26118c2218efd00ae025c35282910d8a083463c81f51971083622184611e26025c36487a50dee118c1068cef1a561194787420d859a015c1068e2303ea34742698d228d8b110c2308f13012e1b243d286f704c21b147888cb48d8b110c2308f13012e1b243d286f708c6183c30186c505da) (ReplayFast.packedGroup 6 0x47400280110d8140f637186e10e0a1afc3d1800700f140ee19c8e16a073134c0924fc982ca09647e446c1848e1b0281bc483206b0ebc30b5033820a03ca818c0bf095a03e2817c45d075e1092816c52720571a242a450298cae0ccc33550278baa18ec33d502588f2408e322861685e70bcc7ce50218ac215ea797c57d0af6013c797501f8c8a12ca80ec2ab01a60b2280dc0251c1a034424b50198a16135280bc345011a08fa80ac3bf07a20092809c34d06ed40466ee8de70b6a37ba732ce650575343e687805c8ea718ec3a9500f84563642806c4131c0d402e282843ca01318f42975007837615f2366c4510d9940163d487131eb51da620984d48c6318c416847198e321da2801c47b09dd40063468ff49a8f11346a34fff9cd21efa354c2d10d521ec27fec50b09ad3fee014805b1efa1e4a7fcc627053e0af47fbcad105a13a3e313829f06923a3a7fac6370c9d3fce3c787be9f030cf47c04ff18d22193a7f7c1990336185a7f6c6630cbe1964159861703360cba7f5c58b07d53fa6212842b09ee210a7f3c075089e1e027f2c25502ca3c7a7f1c53b0a353f860528233011d3eb631486729f57096c118818d042919de020806c8a8b3eb40c086770a8a3f8431e8faa9fc30db412f8f5d8d26179a2a2c3130686187c7ae85448f731ee43d34f0b89023c2a714c4ff08f238a233bcfad06263d740c084ff0686187c33b866a9fbf10c42178d6e9f5b060427f86190c6e1a3c7d68657067219aa748ce9109ad3f760518d749a87111c6a183ea9faf16d452f4fd5805210c403d4fd389a6105a360c2230d813f3602580e68d8301e43608f789f971a3c3354fad86ce3eb47e2c09903013f0e3428e6c9f833ed4234479980521e627dfc6bb00f5323e01c8c8e9f7b16d42e84fb784ca027a7d9c02b00b534c60a48d3086ab0d5406446d3891e016c36980c89f63030409745458a8e151234ec69d0d5d3ebe02780249f5b0d9c1b4826d0a4e3eae344867a9f5318dc7d3c68f1cd93e8e2b386c98c86185a139c24704e61b247bc4fa188aa16141f34f9f817603e27a4c4591e913e76152834305893e6e1938e5c9f3318e417a864e9f2f399439b4f958a0a02340ac4f8b8f7a156c3d04f8389fe15327c0c28307293dfe186874a9d73035c162487b83660b0a181c0dd06060b12433c4fb0cd5213e27d8494908712042754829879215ea18fc31f10de219a18fc31f10f620a4421868d063e21ec32584b5109d20a62818eb910523dee1e68f6f892a3d96308857a9ec311ec3904f4f84ca0db279fc6191e7d3d261d383fe9e8f02341214f3f8d1a19aa79bc04908723cbe1d083da9e5b39b4302857c9e5713d423d8496863f0c7c75c44dd8a22137278ec47b09353c661a5831c9e2b07041644f1386060b2a787c4f7011a04ac0ab431f863e20a2773c6950522179a18fc86f10ce0c7c26084bb1086213c759c3cd10fb11e424c4879879a1272437c4ff10bb203c27f8693106b17b40558d06904701ac08a480f8d26154a400c299069a0b423fac6110afa15ec02783a307b51f4627d857388f2125a290c3d30afd0c7e0628f0f10ce148442e87d10fea15cc407831f0ecf1c9c7328f628ae713fc32b83390ae6210c30e87e48ae721e443e862300e201d471184750ede39943d58767057e1924248819f0ae60ecc2c0886e8fa3038c06b8843098a1f42290c52108f6120442184b7109d1f96349866a8a433c3c43384f30caa031429084eb1d6621bc30d8693027219aa290c4f30caa21e443e86230a0e147c42785210f7a19d43f2880f0696208c34b8e5f0c3a12dc42147e590f221f428386230a421ef433a834709e6195443c887d067204ac1968601055a19ac4008697069a208a290c52109e61c4c392831f101e04ac3f2431f90f221f40388073063e3d2c18e829b10020d1c1a587f510460bbc1a1869702fa0e3a3f2c3391dce0cb41978265013e05ec7318155106a020c3f24ee7852e0a9c7734f0f9e1e13044214f1189f23c2a787c0d9098e1f42785c12b09d53c261e6857a9e0b15940124f038cc61792780c50309293bf628584d89deb01ac2074ed78d2a3b5a777c26506d53bae377875a9dd31a5433548798d0e21e2773c2bd0fe93b962b2856300493b7630d866a996709f465947e58b861f92769c3370cd53b362ee809e9d8f3db41bb417b82f6027a762c0e305913afe06c84969ca306ec16148799ca2141441a85bb10f139467288eb990de3ace2dc88789ca3194c30d866b068a1f942de88789c930a2c2f54e4185360c7a71ec18d042d38c6141838c9c5f0ce4715c4f90cd538a607184969c4711d426d4d5984ca0c9c1b746838c7a1a0a6abc0530e9e3c6c76a8f1f001a07326a9c07508a21e026a7c0a3013d3536334843a9a97109c21583a11c5d352635d87489a8f0e746a2c3e71a871ae402e4d3f89fe056269ec6b900b534ee05d81508aa316142e7454b8aa219842a54cbd80f232f40b64d398c2e38fc0128563038d34de08a80f0995b0e7c2578cac9a6b00d421a80809a670e040c04d31828e19aa697c021016e02e420085958b1e165430b4d2d8ad6185a695c61f0cd5348e05984af01e50eae31f867a87530eac1d486169a433e3c1f24d1980e609447754d1186860b0a20ac07304a20c5c20a4d0f9dba07321c4cb1f07b50e161c483850cd5)) (q (ReplayFast.packedGroup 6 0x19c412c835119c144fe26184b5129a03b4620513da22e14141a286571e7e301462984c1225e311289dc19f22730a1c12151378c5a0d34339513582aa05dc26288b0a26307742d051058cae441487f832708563edc0ab815500420074896c17301cd29161098a55148944ae062811702ad295628283450cae186c335808d21e61a4c52a8cbea21b44345184a558a0a0f0c1eb842b004a026c093815702aa032c0c04a458cae02341a2850520e6291489685b92256295479f8a530c4644c42608a4922671a4c2f251318822171422e8d4b1492444428587710f8619c2896c657225a195c1a285051e7e4434897c693222944b604683450a0a117479f8d4b221944ae88b8657068a141434390ff196617aa88bc45d08560e8465f4a45a22e291283fc55b0c4a41fa742ce85195543be2ad862921dd44a627e86ca9cdf0d2c7b48e6f1955449e7388e229d4b1a3489085e49c933d8c7528f6887574484343868104ca39241d5512188ba099c89051258336087404e842b22470ebc1d0857a8337066c0c6857ca2430874011842aa23313045d247c181d600923c8c6110c0a12ca3c4ce870ce50a5e31485c721f60a5c3c483470f810a5e23a855b0c5243ec3c687910f1e1dc414b91191c45447e1e490209ccf156c733511d8f52192288dd0370855446608b904ca22f16e45214bf38a1614345f950d58986435288ac2870bd5444e25d8b7ca22311d480c510f890a185a886ca4b0982295a87fcd050d0e43fa884d10918c5442e3e18cb6a213142c62951078b722d72882c6870cfe43fe2fc866aa1a716e45244e5b88ba396a868c34504ca087404f818d05130a241214e1d883e10848698e1c95df16e45774e1d811a0d1427b865502ae055427580b90bfe3874879869321fe4344881c0d5030143fe1a290ff0049434e210841f21fa02341a2812921fe0874012825b21a544067208e851eb51a063438680a1ff06346598242a1fb02341a284f702563c2c65a815509d602e481950efa1de43ee2ad85c70b6d43e61a58b0ea1ef06342bf50f5960e0d2c63250f3867a3ba23e0c7c10ce543c61eb81c30afd43be3c7878ca1db0a2c72d50eb87ae110215fc19f057d43a61a585caa1cf06dc2c050e589822eba871c4c1177143860db857ca1bf2d0486ec5b91685436e2dc8b94a1b318cc33f50d7898212d45cb50d5896a23e248ac4bb1229434e0da8242a1a3110402782850485433e60585b9181d42c6108809ea1133dcc3395073945e16e45185039898212d451e4a1b8982286a002c24b000934660b08d18882b058420a4fe988ba3fa23aac39b0ea93f960298fe49fc711247f1455188aa1542697c4611a5d34ce0558d32a04b00cc8444feb82c640e27ecc61d20493e0e0bb8f829eeb11547f54f0f84be3ee226ec47709b93c2e19c8f0e8f4709443d1479b82ca1e6a75cc4f5216133261a18eb8998300c403d4cbf8a0a41ca181c33b060532de1a68e94996b13e478545a780e2195403a8cc11c9632fc0398cb71eea32d47ec8cc90c16180c2d3423584ca08d2866c68f1fe90bce06b82f2a04f1a1c8134e738d0a39ca85ed0bd2192023a865c1f50bd1432600d801d218f085c04e8424a18b162c35150c3825643062758615065d42fe03880731c8142f604c809b042e008c21250bb88c642e6133809e8b4f162c2d3831ea16f3bf442f50b58c120caa859c17d1f0542c6095909ea15f0ab417650ada03e1b72855c6351ce935163038e6c839f35140e7454586fe1512854c2a7066a0cb2351cd450d45429e23186790a65429627d849684630cbc11887969d7712a475d44e38186138a851c0a1195d42860c282550395427e23d84eaa13b15a40124e5b8d2a17aa6acc1931cb50476193826505b602ec07c83671ab204bc240811d0c7a12ca1dbc03b0aea0eda1d5c36b07560d9a84dc45b09ca14ca84cc0bb1e75425e27f83450fc93c0600e83a1206e0a9478050958b421674175864101f10e3e0ba833f0d160e3a775c435006a111c1cc8eeb198e1d2478d86ef0eba0ed426184669dd710d401a84b9097a0ed47758466982312e425e84bf182141fe83f8648a093162c82443218a02126a11ac3210469424e79583daa12313dc21e508f8a0615ca846c57b2117184424d508984560202843c6930a9d42161028e0a9dc33b8403e4f2583121e923dcc24f1e491c263dc8f688d3f1a7c38450839e6239fa840c12b055a0cb283fc5f70f4d41f62b0857c9c2f187c70b50298d2a40a22d2c713057d16862d286050b4141ee343866aa0f31a1c76e50778c4619c283ac6951cbd41ce0468440a0e3061482a506f86963aa2836c33906d541ae38982ba9a8b00540038d44a0bf0ce482f50698d5a3bc41f24d499a9201ea833c3111589329614c8ca49f8718cc7e15065869a3a54831c37520c31ce43e24f95868a3e5282fc4f90256054a70bc3431c2d41761888afaa0b715842d150598d661d3482bc3e50012016a82ac2490f491a8e35181cca0a7184430a819ca0a3087410b904f855a413619b832ca0970614824c25703993c0678080e6a08f119c63fcc7f0eb9411601e80a100d91d56222842f082e0ed43a08754a08711841ff4d058d0e34127c6c2691f19410621c903f8742108a81ec09901f214ac1b746c18c7e19f2271c4e3025d04761ad852b025d001618b8223207a) (ReplayFast.packedGroup 6 0x19c28a6d1a11c3a295421480232299295619b8e1d14aa0a5c04681af048146868d09193098216e44b049e38b7a278a8d2c5bb1445468e14b9016a34346748a884c117b9467e2dd8bd4a33b0a5c8cdc287202d46664fc85c118d9465e8919161085546562608aaca32716e4528462f89fa15222cec5f90bfa16722adc55b053218bc2fb5191852617b28c7c5bd184546365a1898d8b7a2632782c5810afa0f5c782518b8b7a273a88bd1170bd5462613785eca30f461c8b385c1182d461e4e3912d8b72272a7c3cf870bd93e4e7c985ec825b0ce427b812d083e04ac86184eb0c2218543cb832d0afe0f5c89651858c261e5a8c1cc75230316f44fe517f8aaa067c2be517d8c6e3a728bdc6130af53a9630d83c9088215ec2c086110c0a011c69c4e1d9d4a38748bd51698cae45a28bdc41f09ee04b409590c309d6185419c832d04ca085c00d912da25a3eda8b4c339025645a2896c08502aa44b40ab51798d2a1a345b64a518b7a27c24b0c5bd13cd257e4af89610b8229421bcc16706f10a56149829492bf16e42de895ea2ef18cc33d4ea59d4a430a8bac1a122e70a6415d4e758c1239d2861c4f90672430a81ac3ad206945c633085e4a2df16ec2de89bca2db1a342f2516ba0fa16840f185e8a18f12dc2608c2c92af16f42dd8956a17b431c85e8339025632d40aa903302ad45a627585ff0cd5459e2dc85bd138d3a9670e90c71d4a2f964db89bb97ca17042df89ba97cb27bc2e18be4a2cb27e42e18beca2c71a348b0c45d0bc926de2dd85b90b7a26da8afcc5b219317044f450c7803e00848634ea5a192448c0cd8024944f25842e18a269c3b38747524b2b8b762caa8aec5bb0b722f0a8adc28704754566137823aa16b407c85a51578b762cc285ac4b306da42d2670c28719c145565ee8c5b0b7e2f825eec5bb0b722f728a9d12518d945462dd85b917cd453601083af229a3cba8a7c5bb143d453680a857b0b020ebc0e18024a28f171c339514588ba17aa096c489025a13aa74dce9b0921450e2df8bc4a2830a1c2f651258b7e2fb2882c6410b39440e1d38459084943ce61890d18b7230b2860c40500861032752c3370cae13e409584eb218217fc24483ad042643cc76984250d26026c012808702ae440c0aa4e1d866e13dc14b90c299c306dc11d484788ea41fa3bfc5b918b911ae25b8c30875716e451742979c3a0a5c892821314a90a5e70e808d08d601c403782972242291486883ab1d4a3bbc0978d811b0e3614337884b1102450c44142979c3a02341a2850508d6080c1099105108e1dfc6709147052e4512423c85f2282211a8a2c5b910813b4e32b8ed2a27b383424a513b8ca618f430b50f5a1ea140410991359c1a125424b83a1225f03440124e418a023902886c2870bd143d628083d501161102877c5f10ce94256010842aa10f1434614507387421252732c68521b139061e9849495df0f542204a45803e008410e876f813a10aa38bc1171c81150e010801d01cd11ae70e8717224202341a28e4b040610441d590d11cca11ac3b78a45224a150c577912f0b72437c60d8c0b0696188c2858cab1ee619d22a1cc230a863012522d1251d4a4514610476fa24a41ca235ce1d068a023438b8e6507564484725846b210e1dbc89282030822450c5228475098216e458290ef21291dbe8928411068a0234732846b075643443b785b91d4a317489e8c70a1df0a6c877476fa24a3a943b75087868a0234732846b210e13042dc91251491421e1a2808d1cca11ac2dc91251d4a294a732c5051a96421c04e8177043a006c00f812f01ce055a235c46b21a20eac1018e651ce2319431184c1098a2c1c87a893d096e0a6c6558c310e4e03b438f82d1155d39c62608b60988b13046224e65a1a20eac8868345011a43447328203082244d47528b1518c60d2c8888e71195544d67528c74a21b3a945b64e6584062c045ac8c5505360d2c18c872722763992235c08d068a1414752910d14ae352c89a809d08d5434604683450a0a0a2c34a8e5b048610ac8688021072205d47e685f5825e055a26dc08d068a14147ca8155018a045c15e85f509b5452e0b383769f9718647e551498906009288bc26f06f11c5e70e8213011a0d14282820314aa441438b877f19c2451c14b85b907961b2c60543cb898e12ec5c1891907962fda14bd1171c96104414b84c10b72425628286cb18b212dc6168641090b12cc30884852129451e8a185b91835450e28285b909821b2c62f4ce1868a141432b8f3f19c2450c8a2c5b91831450e42291170cae16e41a285051e7e104489e913318b944f65b3850b22221dc43e18cb7156e130c25a894701da30ea670c5b918e11dfe88b821314aa1dfc670912f8b72300a670d12f148b16e42608c42908b445c876477f868a141432b8f3f0edf16e462547179c3a445c2828345011a44141098a550cae3cfc5228e4b082244f48a08c23184243b42a1cc170a0a10b486f85430d96303a2a1c623108a142c3b78efd2032045c2fa815702aa03140b382bd0e221c5c707877f19c2150a3b7c76f0ee21eac3e18f69196e16a454c91311839450688b85050d9645042609119096e1314618893d079732fc1d083cb0f8131962608c64a28311d41a285050cae3cfc2088c6318ea142c80c90ed0ee22db489fc7c3196e44fc55d4ce18cea)))) (q (q (q (ReplayFast.packedGroup 6 0x2e3a701c6570672140c83c8e029ba7374c70085411ba9374e29e853b1ba546be15982b500493ae60a9815701460602701c5031c0611ec75c812b09de116c24a83d3235b0e8421251a9a35216ec2de89bea35327ec2e18bee9c07380c28183390cae46141e983cd23523cfc8b251a9a2de16ec8d1c4bb098e2dcc74488f4a2df131c8bc8e89120145968b79164a32f140c8cb51998c8607742b0859ea30b140c7b7515f93c2170c5eb5063a0c619ca72cc57b230a160215fc0c5057d380e8af8e591c0626d62de85bb136945ee2d1859f08c20ff2701c2b913d2380c1e9917b0a060ce430d865707a610fc044857b0b0218443028797024e34e28afd15f22ef116c299515f85720f2a861c61b207542f61e69020a0e70ab41b0832c825b13e4861812d2179380e2e18be093770e84214476f8d0a45da1e5c2970d960f2c3b78e0323691dbe70183cb08521dbc89189ba9d4b2f442df8c3887973a941e5876f052e380c8399199234614048af84c7092e1c8406c8900a34741cc8cc847922be12ec61c85c113b1465e06c849c8797380c8cb86871c060a5c1e98cbf07a642d41e5519d8b7e316a8cdc5c31355464e59b85c31331462e5f085c313d146061e9857aa2f312ec5ca51638b822662876c65721d942d62b2857a994b13ec2a4476f994a0a5c3b790732359421e2859086a0e714048b190b50855329614b84f50ede11ec8398ca522c61092652c29709ea1dbc23d868d0c3a1c847698ca50b72453287ac34d1ebd1b2e27d86ca9c3b07ac2d0476f9c061dbc70e8429224645423b7ce031c3a0a5c3b7861d0d0e1404769919723251dbe3b78ea5a1ea0a5a3b7c2971c3a380c3b785b9052e11fc30a82971c3a140432b8a511d4a16f44d6476fa3260f2c159876ea2cf190c2b486168edf0ce428083d30ede126c2208137065d2bbe2808aeea29f01b41004aef81122bba726c32f1c9a0cb21e5c339229e14041e991230ede459c220842b055a02241e55167867214041e991230ede11041978089024e00928a7c61d0a0240a270ece031c3a0a5c2148503216b008c00e91349c3b16e414b8e1d216943fe343903aa11b036484650b5852e42d487ad0f5233542d6701829721fe42d41e3914d8b7a269a89fce89172142d62808e4b216a258287fc3390a020f4c22084950c2218542908797026e127287bc50107a63dba3b7d1230ede2112876c2ad1fb142d625d8495080a11e45c84e5b8a2230b270ec5010d95381e0628e7e9c073ae414b4dff8aca06ac2be4ca587a6311623d84f509292f0e3208616951316e45b34a5588ba17a24e3c5bb1511270e2dd8bcc936f13d423d8959809e012c24d42979c3a311414b89c712b246c461049599c3a271c891842b136e311414b8e1d12b2271c4e18c1d224610ac22e809d180a392c5a191970d261a1c6078c230a16295454c836d069a1c246ff85851c05295626384bb123a03b45fd49c7988a0a5c60b919d0b82272a4acce1d188a0a5c5e2842907420ebc2df857b182d0a5e70e8297236225644e382970d1a18642828ed2938f0a5c70e91ac861b0c3414881f88f17186432b82ad0c72185a14bce1d052e1e2c891842b136f0a4472d4845a1ee085a3c5c2970f1638744228959988a459a3c5c2971c3a109c22e90ed136d0a5e14b86871c3a465c14b8c451c3a1e2c8a691668f171a1c8db46a78d4e192214bce1d052e1e2c34991968f17387414b89590f16270e725856122d615ec22e83c308551e2e4e38c451c3a392c2088a552246465c2158663013a16f44e289c91386142c8d387bd0eda1e2c703901921f6270423882032169271e6228a55231525668918428852f16e414b462f8b8a09bc2f54297852e1a4c62285bb0c5e2f0a14bc5b9052d136e1a68ca48797027420e802506da0ad419542979c3a31144ac915d1806306c60c8b411816142c26d8c150b7a271c1e58023085611746228e1d1c960cdc14b83cb011a09040c585a089b7311470e8c030822469c2de87bd0f8a271c389876d0e72468c26d837984de0de24accc4521fe453c52a85bd12b143fe1d58c459c3a31143439197227e141470e8c45227e45e432b833921fd44fe89f8e1d188a1a1c8c089baa27f44fc70e8c450d0e465a8d0c3ad096544fe70e8c45227e46848bcc42b074245e42ee8eab013d45e634391790cf546863438d0522f317e481d4eab8a0a3aaa8a6c657066e14148d190ff196544fe70e8c450d0e109c8a28287136d311670e91af188944468d98c48988b38746228693232e453462291110d2618bc4dd5111a3423112632c4ff0a9131168a68e1d233a46e430d9123085240ec72591b9224610a42088c65188a46a463191792222142c3b8913ea1ef159487b51a9a3524462622cc4518a531966328c74a3734664260915ea36f4584213519d9c3a46748dac42708ba44328d9c5bf17ad45368a68e1d235d46c68919163085546be3468619235a40ee32b903aa35b458c213514d9c3a45343499197229a46b4349862f136d46b68a691a18d2638748d0911508ba02346a551ab850e1b6a8d0c6932303109c1439144a29b38748d0914d1c96448c215845d22d6460420891ab13c646b42de89eaa35b444428587710f86469c2de89f6a357392c26085bd098a225473e89a4a303448c21491811c9613045d491a9879210128d3c5c70c52) (ReplayFast.packedGroup 6 0x482627f83c70e42127423e84410876050471d854aa40f04ac277520581320db237bc4ff06721bda294c5490aa614a40bd46f78cae1bda180c3011dad34ae0968693067213fc32b8d2aa40747b41615201869a0dd28ffc7bf226d47e628f8cb49f4f18d47d3436386c6177433e4fcb825a0ce427f86571f95435e28184969cf324e444dc4bf185904b644d812d12c2226c86b812d1cf231b426084bb098e305c61c8e8912893a0625d91fe9cf339e48fc889b025a3a0474485bd098e225a740d1f9113604b42de8e809cf347e444d812d0b7a39e28ffc4c7124d47f686391fb89762fda8fcc12d1136435c5284a238b7e288a4dfc5bf137d47de34a8281072947d63208617213b159c84e51d7878e10ea864c56923ad226e44d90c8a3a304ac19649d9897e250244dd1d10976131c26085b90b82276444d8e89139547ce4588e89146147c617b8f518d2a3d428f7c4bb098227028f6c1a9037200928f5c64303ba159c1f885a2a3a3435c09691d123bd1e3e14c862d0f1d47a61858ed6a3cb0fdc202448389063e8a5b2c5bd16c9477e4f885bd18d9474e34385d50bc9471e2e091c6a3a3170486b91c78b7227e28dfc2930bd144b62e0912ca34f131425b89248e3307cc16444918e3212424b0c96118b543262dc90c8a337025c3b585169d2318ac23b85111d2219d28afcaa7069a311a89dc511196d444e14c80c70579438e08b8152a1af04b48ef8be4a187140c686500386221932363c50b0d8d3fc665b8e8722e5248e285850d12453e5e27c812b1e223e1688984ee9d633a4c73acf970579399e1e391969cb3117481a842a9ca3140c095900299930c1c57d4bb58bda07c42044a47875210024cfc15302aa011407341b196fa12f447b412d8cae0ce409684f9133e06c24dccb8f097223ea4cfc12d02560ce415391c683633cfc8e9412d8672195c0d891bf133e04b4513499f8cae0ce40d89079054e471c09d8a4692af05a444944ed817e03d20e2c483227506c60d8864723a613b40e24691854e0f5e1828cc8836307140968691036213b452541b1838a0f5c3489165038a06c4096868d0c9613b451884b514751a460e2869107af0f2478283d70af51a468b2812d12ae0ce4153869089db0ce4153817907ae39642bd84ed0af9262e22d84268d230c1c72844ed824e3e1217dc4830c2d071617d81c523a60ce415391c7024e05e41eb857b0afa0f0c70f41c5838a26d2187ced90e9107160d891cf05f6438c8af833903620bec8e982a702f213b409381170cae46a42858ffd0ee21f0c8d3830f038a435a187c4c1176907162b0861b0c82185c24181c485f70ce432b91dd052f0a5c4cf85bd16ed0a5e2dd919a838b0f6c70f857e82f3037c0e282c8825b06c419c82b923a6262c34890c3052e04ac27c812d05f639340bc801b003e26e407342fb89f204ac19c86150c120ad42778ff108b60c3c212801d01ce473214bc2fb03620ae48e9898b0d22430c14b8e670c96170c8e784b513b1399e2dd82fb83620ae48e9898b052e3ac434890c305f62f1432591e493730c3c3a542fb8d22430c19c8e75022e1cb417d91a922be473c8e885bd1ffa11d431682991cce26e28f3c04902ad262e4c58fc323a5479625a8bd09317474c19c86571316478e27c8f3e9f1740542bd498ba3a61cb432b833923a63cfc28291e3052e06c474f91a922be473c8e885bb0b7a142c23a82990c5a262c4dc8f8b196d478e14b91d303620ce432b8f3f0a0a3a7c8d4915f239e464c8e884750a160a643168cb70f7a1c4c3d0917f22e53d3e1978f4f065947863148b929ceb39d48e34297852e26d28efc3390cae47762828f3e908b116c21244ed865e0cb41328844825b04ac27c812d09d944162b091049cb3471c72c82b3056a40528edc5db0bc9474e14b91d322c947661fb840ca3af075c2d151d3852e474c26089b4a20b0fdc88251d58c860fdc2d1438f86160e3a8e9c1b1239d47468e885c30b7625d28e8ca8b0b7a25aa8e7d1cf0b8616ec4e551cf978a16f44d84a2792ae289a8e6c15302ae028c0474845908a085c00d802307b5462e02181fa8d93186c2b086c8a2bf457c2dd85bd13653ff623a8ffc936b26d48c551cb837a16028e4c52b19690a5e14b8657067246fe2829078a36b0f0c2bf4a1b9436240a8d1c4c1098a23ea875ce4b09653c16282808921d5286e2618ba693c7304c26389208f2f278c62943d78aca158c8da429786720a5c50d91a30afa1e5c30a860907ae0f0c78251a38c2615947264f058c36195c8d7861694370a5c1eb83c3024e3c140d591b49427285c50d8a12852f0ce472c850503620a5c84d843a852f049c282861b0cae0a5c21f80890af6160430886130c0a34e28c2c41f0875444e22d853492ab255486b91131711380e8d7832a92ab2e045d384b7171d06c632b83390a063cfc8c283d9078a0ce44aa82a701c60b240d891b492ab380c8c283cd07a646fc4aa91a31451471e726819b065d25562e18954a38b12ec50a51c3884e470622d845d0edd291e0dd82c8947f228c25e8a14946b28d45238509147d28d6286850b146946fe51285bb149546f68de88ab097e28da8dec4c7097622a20bcc3391c9a054c0ab801b02f2023a75cc3391d7146ee8d7832ca373227425e89daa36f131c25d88f8a36b0ce48d78025024e39328d8c8fb097e)) (q (ReplayFast.packedGroup 6 0x158c0249233071134e632181dd22f5341e050808e916f158c1e2857a83570cfc0be8ed6833b16042be856307b503566ff861b01aa140c0ce85ed0cb206ac70688b70b0215ec24d86130c0a034469c41ab87b2472a0cec19d20fa06ac81088b795a203520ced29f052209fc45b819d0b0215ec0f181ef2529067645b929f01aa0f641e292751d6e2b442b281ab03aa0672568c50307b20f1480d48b7916e06ac0de80d50a062b4464ac57b0c22158c897849a95a303541e288b7035606f491948b784fe0a4c14880d50b0215f41ec86110aca078426d8525862601b40fe44db8a063afa06ac4db0db603548e5902109b622dc2c085251d5a17b433086631be239547e68099192922de93c808e8a4b3ab40cf86db171629ec3168ad089b703542bd86050c26160494f829104fe078c0f7923d01aa15ec305861b204216040cf826f0522136c3f284ff116e09fc292920b242e16f490a45258d263c0c2a485250bc122de06a858103de078c13f82910af61814309929f247a03548e5858103de07c4148826f0af6158c0cf90b509b622dc0658024916f05dc08a40d581aa1a4c45b85ec8b2f165c30b4c9f8a0e153245bc0d505261a4c27f8d068feb1a4c27f862182ee154a274c34b116d035631087f509d249e431084e90bda198c06a8ead1e42327c6f88e54993f1fd42f686630cb2186c756857d0c2618141c48043009a08040fd815905fa076464a44e98c421fd406a929f05263c8427447f5a0fa15840ee92a5037a327a274c27f05260a443fa84e9037a25548d1925b01da198c72ac1811f9913a613f8293052239543fa861b0afa182c3098605071201342748df181da2552274cdf10bc61784817925b09d24a426f8c09f245637c42f246219caa1fd494f861b20863ab41b49223033e15e40d58f2f056e01f430b862115a3284c5938b8b15a229ea911c61b20fa15f430586130c0a15941c4804303f6078413585e8a08709bc14892a1253e0a4c790829104fe09bc72a87f50c3641f42be860b0c2618142b1856507120784021804d03fa0c4c3028955164e2e2c53d926120ca141c274810d2445035633085ed01aa19843fa827f208606f42bc81e307b60e7c952925b25454a9632185a2a547468c4aa504384fe035433087f520fa15f42b1925b22e2410c80f895481ab19842f68eb504de03541ed85630afa4a860cf84db94262c9c5c584db14f503561498f2104fe4a7c75a84f9003606f4021907d03c207f4189810d01a93ad63308eb4a53f186c94ed28502594a6e1a68ff1053214f438a52998aca06bc2be52979ed64a4c2cf419b8336087294ac6130c0a48f2949c5d904393f360ac8155016a3f3264ad22b19294a469159222a51f0134073525b8bca118c2f04b6fa4b62dba8ddc025024e46ea17dc64505f54a36120824304fa08723c4c34b0f123d6a945c4c717812c6e58d84b716394a2628f8842a37346e44f552879db60322540ca8100f94a1632b928386721f92940c0d91e5549fe1108374a4fb170c2de8ae2a4f70884655500f8b8616f459b4df18cc605626eccdf1201e376293cd2430bd149de1a6834b12c9487e094921ea4eb096c10c527384b60852938c04f0af5035600c80d5244532a601a8ca8a4df0a9c162526d817603c275ecebd02a949ae1d08024959b2b4c2608acca4d3235c933c4c111a54996132821c841716d41054f339e6601f2931c3ad08451c5638a82baa4c33d2442284b2a4bf09b42f0525d88be0ffa925d24b13f920063168800a4b72c641a48abca4b30d2c1bb5023854a408a92bc42108753c5e04e83ff1e2d495627c848902524514929c84509dd451627c84eb02520092568d17315a22002540d145084d29ee53b8a7b09822a02910c205244146de5dc85bb16f129ce3218eb70c2d29965328a7294b30d2c52c51b1a36e46c2928c0bf0c2d493e04c836aa49b3adc176524b98ea081458c510f8c8a443a924c57d0c26158c2b282c9248f033c01249a1934a13044d0524585520aac0124eb7855e3ada921c09901361782920c48109d148fe90a8a1aa34719141ed839f09653ade1588024992b17842f44bf38bce3adc03e4b89a34623dc2638b809597040c64a4a7395960d4c539492597e6249250dca1b171148f61b582eca47704a42775219869619d47b9831ca03b407416482a9004923c690c88f0a467140c80d47e589fe1f925c5cbbd24662e2a91cc08d201548de06b82caa46b18541764a5d89822972593cb2716361304590523389822ea286ac1770a9530061a5831891bf0d2446f492597ea14446004923924624c42888924836343540d85231926e14244974a6b95860d4c5354a65869a0d2c532522f8e3e1efa916c0b70172185a915c09b030148a615882eca44f05cc04f52258a0a10fa911c12f029d13a627c84e8a4433d6c1a58e84a00b0a6c14c8a608be340147b444d58be2135290fc48909d523c64788b44a433486425b9219098a239290ec86f025920d641a8552a437117c206520fa41e12dc262892aa4332cf425f88e2a417482c5c352179712240c25c8b969a97352c71948f196a212e44784d4b9a96107471d5215934213144455213970e13144805211a42212dc2628890a423270425f888ea41f2fec25f891ca4133d84904520ba4162402906c6410b3d482e25c8b9493b727344ed84b91139) (ReplayFast.packedGroup 6 0x2e2450d49bf8b8226fa537c4c5098e302a4cec2872649261e5ae84c1168125de87c8b6691bf237c4bb85c112f32ae45b48349162125de2e0896792ce29c41a98ac892cf0d341a58a6291bf237c4b3897906a6267246fd27712ee0d244c348cb89d2237c47944e989d2232a532ca6516dd29ae5328a5d94d60d2c530834d14b929ae53584c113fb29bc1a98ac6939b27f44f684c1139d26f62df89bc911f223c4e653498a0a10ea63fcc7f26894d1e223854108d9106621793450b6a1d6c6508418a68b10bc95f534384ae337a7dac46d1f6a016a9a0cf7108d13ef61d083de9173094c7de44e989d222e2530c34b069a298252cc34d14b14cfe2e189aea3c318ac8f0533da3da0b1a99dc1dd03fd4ce627f8f02a66f0f34686533589f621e2809d013196d4cce34385e49ceb0a6c73a53318d1a179a997cd630aea35ba975c53509e613ba718cf8f25d50cf619e8e30a65b07742d1861305d94cae3319140856f008c01082b6a65306cc8eb508b8a020f4c8458520a64f195c32a8b00a64b0d040d9823aa647199432f8552a643029c33b506b8f0615de83585f30aed4c7e374859e9e63189c7989172a63b0e7c1f0531b8aee17cc15d46b98d724a5298cc5bf12254c5e32f85eca42716e4909473d9de21cf26a4d2950862352298ac431208d3b1e17e8d249a0b189c763452d8a5a3412989cba121ca2e0a988c5b910b94c3e2fc865f0bfe4c3c98884b308c21792988c65f1c6d4c3e32f8f87013d246e60684c712354c3645981a1128d4c2e26084c512754c262df8bdea60f17742f3530584fe07640ff53039dae1792980c4c5124d48c60bf85529247248c9188940a2b30d2470583750406456297fc08304853a0e30e83451d0532761d684e10855006e00d8c9ca5fb070483e47578d0a1d5a97dc0c50ae5395672a80249daf118c76b52f983f207ec0358312a5ef120493152f58c3634c2979c53f02dd41de2859076a27b140c89e4d07807a341a978cf33074201f23b4c04d09290c661a9829f063111de23b8768816b02d405c84ea99ff0bc467f52ef84aa074291ac60724694bb632090c90ace0092862c45521894bae0ae86cea5d30bdc0ee81f8a5cf140424e5013a0c2404a3d6c18908aa1eb2972c02900f14b8e0b3880ea5c30cfc0aa52df9fde085296ec45b09ca40fa96dc39d089a0f9a96cc0bf01f14b5e14f831a9afb01cc0388d7c84e7061c1108272a5ab091c13b52d38e8a1b0a968c0bb01e54b3e01f80e6a59b029c0c052cb98b230542608c68a09711641d384008efb161c82586fd0efa16aa6abcd5707ce003c00a87a4a59316f42e752c787422112962c33d050608ea0fbd04503ed4b0e05980f4a583140c24e51e982ea0cfc8f452bf888a11a295ec06908194aee2eb859e9a030c1c0dd92bb0586198c680857ca577184c2be52b9a48a009406682c4a56f0cd416452b580d647622b3c56707f2168a959c0e31f3919c631285c70ce14ac630884eb09de0ebc4224ff39fe619d28f1c65523c5484622d842293d7038c795488fa4222254260888e939b27344f584c31139484626384c51389276e90889da8eef145c08f8ef70eed4abe2808440a55b0cec95642ef85de3a82956c2ef19fd0a2e19e828b0d2a0e42875ce3b21d54aae027926aa55318b47ff8e94a2a745448a94fc780a23f1a953c42f076d4a8e2298cc6a543098c04f5295889a0e741f252918162056c08f52898a7a057c34d46d380561b4a1bdc38306f619aa91bd2370e69427e27a909e8d171a2c93cc33f24df187474152618c563ffc7af525b9d0e3d8a91fc42d084948f6095832d86720cb291bc725244b0a6c18d52238a02125290fc695051617b2360c6870d81482e845857ea0533144814836ea0a3099c7f79050a0b3111c82c43638d0e0d8a903c08d2449475e1a1923686030cec18051a389f2481a8c2c50123ad05e61a18178a0f3194c83c50b38d2e42ca8a7c68d0bd93e0e3478f82a0371a1480d511989e64a22887c4f9243d436619a926ea06702cc8194f01875a3c02366c0750d991eb62c587ad20914236017805aa087010474c501b8c6619ec13690d8a00f00fc036487b868221ea7e6c57b1bfe40527c9c3410cd53cbe02683da9e2f0aac1624ec79d8e1922781c6890ca619aa766c5db1d993b5e1308fb89ceb39d492c4c959f261792566c561200d217688c8b868f23142c74a428981060a2206ac0d507130d0c0dd857d0c2605e492440d581aa0e24292c345011a06dc89c438981aa141442e80d51e0a14146ff838907a632521c4c0d51d5e3c142828dff071240842c0857b033e158c2928791159a009490f91850a692b3630286110966009428380ef1dad1e4606a8505071240844aa857b0ac614943c88e3b087514967a4843a87130e2406a8eaf1e0a14146ff83c3004a2b3430885610af21494781921f025213bc20f80ef0a693c0e3028611004a3c0c4aa45258626149404c827f229d3c0e78b80ef0a4b0c4c0f08525052607e276bca13164e2e2c7f88a7a959b15f40cf8389025a3abc5664e559d6e443a566ca13164e2e2c50d923f24264884566438981aa14141c483d321190e261c4857b0ac637fc06a8f051caa009275fc27f0bb217a272ac0eb12a90e264aa80d51e0a37fc1e187c081ab37fc30d80d5068a06dc14385810afa090c30586130c0a))) (q (q (ReplayFast.packedGroup 6 0x93e05d8d5f02c20d1c0898d65017a025400f82171ace1eb46584217843a413410b411399fa02fc05e801f193632640f081131ae2164c2cd86168227326464d80bf017a007c0f085911af602ec6af809507c6044c01d8d5b05ce058c6bb845b1ae635d4127837c86c33fac18a821c85cf326464d85910076356c6bd84550b0601c435041139932326c05f80bd003e07842c88d7b05ce356c0898d7485cf326464d80bf017a007c0f085911af611542c180bb1abe01c404a86a1013e056c6b08fdd1f720df2127cd7103c2078c2c18e1d1ac638d46ad40c3864e357a04ac24f012a35ec12685d0812b007c1278245012a078464d8c99017602fc17582e71ada414485c409586c211846b8845d1ae60e742318d77049e025405780210032326c64c858307ce1d2477b8597062a46bc7f585910186357a2cbc3610bbe093c122801f043a359c1288f8d1ad90d86122801f013e0d8410e8d67048e0a4c6b44361848a027c12780210032007c64d8c99235e02fc2c881e10bc20a4c1b08d3d1ad116462c88596849f091400f8d650492093c6b48d671ef232cc10b4f799aca093c6b38245003e087412b8d7b08ba35cc2308d71073a118c6bb824f1ace09546b68095015e0c541938d5f1fd61b7c78d8f78a49b02440b2811d05b635b2713c53b08923ed2398c15f1c4d07b62c38257039a1bf43b1873103d942e61288d6684a7040c02d420b84a6082a1f6c07307d941563b1879e8de7095c3794cd79fde087263cc21d08560c5466b4277849a09da588c4491f8d1a7e01d8d5a8ba335a4287c1e91ad509d604f8fb704d2097c6b38d651ad201cc0c48c79162241520f6c2570886117c22c85d31aee35d46b985450a1e11b20d1c4610801044e0f58d0f1ad1003e007803b83da35aa007cd75022649346bc80a7001e35c423090b91ace027c9268d651af209846b485d10312093c6b78d63265e00ec11082750d3e068a926d24d0227044c0218d79014e01b42018d75001e35c2926cd791aca35ec2e88d63265e1df291fc39b254d42e623080a7217131e62c485871ae231e46bd4f2985ce35b23dbc24704e9166605e9250884702a46ad802d1aea326c64c8095088a111c224844b1ae635c46bb8d7b095e412c2118599059a35943db81ca9a77058c0af8d5f1ac234ec7948d5aa1f312bc6bb4e278892389a29bd2eb0a6d42662c38d78a0af17446b141cf9eea073a818c06320ae04360868d6a80c735d408780ed088e11142258d711ae635ec1d3904b0dfe40c4321859900c6493282bc11505be35946ad80ed01f60b342218c9b1932045417082d705b635b46ba84471ae23e9452386ad0b063be497750318886111c224844b1ae235dc6bd83a707fa019c6574faf9ad60b7c6b24f9b963e3eba7bcc3e71eeb16246bc4f29805a01743568ef106fa35ec231845d1aee35cc25192949e4b00b402e4e35805a351a69ec24b1ad9044e0898d6a801f029c71a800f002a0e746b98f251a7a117479485891aca09ac04f4f29814e111c1f5849f094635dc08592d1013e3b5c6578d5f04d635a46b6816120aa359271ace351e4b35ec1bf8eb89c6b029c2238d3d07ce0f942c484a31aca35dc1358e349a7b029c3a78ed51a7a3c6c3ae844708c6104c6bb4eb99ad207d46b54d3d813e0914133826b1ace35940c485890399343e1bf8d7884eb088413a4cfd85be35aa64ec45b193932c60398f2496df162c22a8f1b1e7a0f9c5b4c01520912c462c387b90dfa1cc458885b50b5635ca385c5870492014c0c1800d002a001c0c48d6704ca085c10e821f064e09d46af870b1e361ac47d0805d1ae2356c5b48d7708ae058c3814b6988be3edc6ba80a708963ca40ad8d60962332c43d6c44b1ae91d462c3870300e601c40068d671abe32441938265043e0862381c24900a61e948388f07030606246b1821f1ace08d47cd8e5d06463932379c5870aa24d0a2e8c1f31ad516ae2c380931aea0dfc6b88459074e392c2e88d6d0b563edc6b387b90dfa1d8c91f84688ba305940b08d7709ca357a2d5cd7506fe35c41d3845904de161c04982490392326c64c85ab1abe056c0b18d611aee12bc27084df2096174407980f700320b3453981d10dfa4ac43b187508ba3029c08681fe8b5713946bb815f1ac2026491390991ad51546001800d1a1d151603a844519bd108e07c9031017a1652209c53b08d90dfe126837f04ea161422384130f2a4b22209c24d06fe09d42c287870b8216aa1bfc585049a111c38587070e1e3c6c39d87631f420fac2e9846908da0e5c1ce850d085a35cc4228d7686fb35a412690c51aca0df40f28d6a86fb35a46bc824d088e358c016805d0d5a1adc39d876319fa1542091c4471ae9047608e8d610de6043401080af017603dc6af849f02c605846bb8d6d095e0dfc2a28d7118a2026404d8fdd240a35ec1b3866d0a4e14ac18a8eb90a0a108c6b992950e921d3c78d8ef70ef21d7409185d108262bfa08ec15b02be05746af8d771ada49b47cf80fb021e127c2578d5b1ae2047478d86b120ad04767cf84af023a359c93687030e160df46b2826903ca07a41858d631ad20d9c0c38221062a3de21becf9f095e04746b38d7124da043c6ad849f01f61eb46bd8c5106e20df4564c2771ad11eb63d68f75001234f255cd0491ae11d9e3b3922494e31a1c76685ea9437) (ReplayFast.packedGroup 6 0x3f943dc8d6d1ace3eac11a8327064608c201dc025073e0e9c6b793451ae5003e75c8d75007635e40078d6100a609741398d71021e1c3c3b1846d0f3e35dc25780f900c603ca087c00f1ac2014c3ce8d6d1ad6043c79d42738492111c2c4846d0eba3c6c79e8cba84bb003c2a08d60832709bc6bd84631aee0154221818b0326358c6b3824707da097469d42179ad2118422c8d7b1ae6085c0c581931ac63f5c6b3421788b235cc22f8d7708c235ec02981e104ba085c34f425d82ca3ca210bc05100ea09342218ea31f8e3f7c013839f0049083e22f820f095e1002107c39f1ade00bc1d38c7f1ae506560ca82e503c105c612480530d623cf47d2811301f63f3a092c05301e603c424f84af059a35dc3378fc90f360d5c18a84d1025e357a091d2a11ace1ad438686ad0e76014404f86e904d609a46b48d7b1ada11446a9827706a222e201dc03b1ac904766ba84491aed044e02e8007039502562a881708127143c6b24053812a02bc01080bb1abe01c40898093023a35ec136826704d635b46b38d65062e014c09181251ae2165c6bb859b1ae63fac2278eec824b044c08e8d7b04d635941338d67031202540928f7503990496089811d1af609ac6b280530176357c1368d6d04ce359c18b8093013a01c404a80af00421bd479e8ef7082a3c7a091c113023a35ec1358d6504ce359c0c4826d1ada027405d8d5f017e02f404a8c9b1932160c2ca8d710d420e4c0e6411d822604746b4825b04ba359c6b281230dea04942c187b8824b048c37a8113023a35a412e8d6504b6359c0c48ab9022604746b4825d1aca02ec6af825f1ada096c6b38317017a0cc42e2809d0042100425786831aee35e433785871625048e05d8d5f022604746b4825f1ada096c6b3831704ba35940c48093013a025405780211e4e3bdc10781250b6a085a08ec11d1aca048c6ad80510176357c08982691ada098c6b380af03b60b9c68c41238176357c089811d1aca09a46b682631ace0c5c6b6800f1ac20dcc13981e71ac5047604980bb1abe01c408e8d7708ae048c6ad909920e2415a091c0930de635e208ec7ad00a6024c05d8d5f00e202547b3870d023a35b40918d5b001e1e746b041238126014c05d8d5f00e2025478f8113013a00840918b6f1ae1048e25784010b06337a08ec7511af1024e089809d013202ec6af809302c605846bb8d6d195e35ec13a8d788227044c6b2811d06c235ec1f38d7309a635847dc8d69024616ac6bc4123823a027c2698d611fba0d846bd8fb91ad2112c0918d6d0226359405d8d5f00e2106c38144d386c235ec3d680bb1abe056c20d83e71ae604740898d6500a601c404a80af0042007c04b86e1196231e46b3441b86c235ec08990991ac90f9e1b08d7b0226359405d8d5f012a11441f38d710b16106c6b0815b1aad106e00790c51ab50f9e1f3866d06c235ec228811d024635b40898d6500a602ec6af80950042106c20085831af21b342e9815b0f2a358479e8fb9039a1c2c6b4441b87ce19b41b08d7b08a2044c6b280530176357c0388095093e12bc6bb816309a6025c3b5851c87cf0d846bd8451024635b40898d6500a602ec6af8071012a02bc20d8d7107ce03bc257836f1aee0c540b18eed1fd50f9e20d8d7106c235ec2288411023a048c6b681131aca02ec6af80bf012a02bc01084010b060f9c29b8d7688370d846bd81131aca162c20d436186c204740918d6d0226359405f80bd017602540108c9b1932497c2c185951ae2106c6b985d10856109426f842d205235d4166844708d231dc0e8441b8226359405d8d5f012a11346ab815b1ac2003c3518d5a87cf014c038816302e2025c16686e106de0c547f54361823a048c6b681131aca014c05d8d5f00e202fc04a80af0042007c33c8d7702c617446b9844f1fce025c7b387070dc23b547f58315043a359c09082cd06ce0dc41408ac8849f0b6c6b5411d8226359408e8d670312110c05d8d5f00e202541278d7108be11846bb8d7b02c642643d2424f8226359408e8d670886014c05d8d5f00e202541278d7b08c611746bb8d7302c6134c1ce86cf0d8a16cc20d424f8312110c05d8d5f012a41242c586fd19623e3c0b183e71aee0e7422d8d72823b110c0918d6d012a093c6b582db0239093e22181131aca014c05d8d5f00e2025404b8f671e3e1b8476a8f1b049e35ec1b084591ae2162c5b483e788860f9a1b0c0bb1abe01c404a84430226359402980970dc2093c6bd8f1f1e3602bc00f8d73043a0c547f58d7708be35c42c5839d07cd093e057801f08c611746bb83611ae5048e05d8d5f017a02bc00f8347049e164c370812308c611742ef8d768247164c370824f0176357c1a381131aca02fc05e801f1936326409185830b2a35c42c886a182c202540578021062e32c420ac125089a085e268842b1ae5048e010824f0176357c038809502c2044c6b28053017a048c7b38705068e007c10b8d6703121e8c2de84148bbf35cc7f583170b211746215842509ee13aa091c1231aee114c2278d711ae6166e7f481a28247165c0918d708b2f12bc0d14593849e02ec6af8161022635940298071017e02f404a8c9b1932025c2c98d771aea111c2228d711ae612bc2ca904a8b2711246ba4591842e359a127cd7b0226359484c824e85cf115c22a84511aee35c46b984af2095)) (q (ReplayFast.packedGroup 6 0x3ba226fc67908c6497a269c26d0cf21144232836b0256429c32b833926461f92232c15525c241b2228c4f909fe429a227c0ff194510fe346911488570f242c0407780ee088c6ec426984d20d9a211c0df019e427220dcc7b0cfd10561a483531651104e07f8ca31db6323a200c44f1fa50fb602e844720d10fa6025804702ad0f9e05c914887270c1427d80dd092e185423e847f26790e4616c925f06550dfe2df85bb18dd0df617a8ea086c312242438e1e86af11748204351860a475a1a7c3af08510cc63498e1286431a4c43343198b7e16e45eb424981be092218bc1b522710c2e06f800c85df11e423e8d3884ff1a1c13f930685cf3f346ff8ee5202a472a172d1731d0e44da170c341248a0b22147c3d506410a1619d8f1284ef0d140a9427587ee44c2139c5b918a909ae1788d1084c70fdc82d425d868206cc67f424f887a0e842154249837e003210bcc11042e13142638bf4846b4c2c48d423188b6027a10bcc11186630442618bfc841f083c49f891f096a24b2107c20f234e245a107c4c112290836483890b0982244a0f6c6891a1648c404f41e188f239020edc3410556033c78a41d18c3e3e4a0e7c3c725cd07361e68f650931072e3028f0883270d0c762418b8c0e136a0c4c6d5019105c62de89d282cb16e458341259f0a13aa091c2050631048688f80d4823b0094706811587821262044c50301120f5421f40c38672195c93740958c2618141764093836e41f2048c44902ca1e02031c4391375014e27488cb069a0d4c4664027867e0e42007c33b05dd003615392b6800f001c0078d5b00c602ac6b08103022a025477c800700c6009c0078d5b1936326402982cd0c8a024c6b2828f050a04840488d67055a003412b8d7b1cc2185c0e784ad1ae100360498d65012a3be402982cd0242359c0038063051e02440138645022a02ac6b0800f1ab6014468181cb1ac600340f78781215e056c06141159aea009c223844921f235c2048c0931aca025477c8053059a04846b38775000e018c0558d611aea009c24f800f1ab63eac6b181851a064284211809104ae35b46bd924f0cf219b46bb81138a7e146a049ccfd00a7018c049805301e202543ba800700c602ac6b08d75004e127c04c800f1ab6044c6b884af022a35dc0af8fe30cda0c2c0f7836d00be358c6b6834f069a340a089c0951de235d4013849f088e3dd41f540958d5a001c03180ab1ac2003c3da8d5a80c7009c04a8d71095e35dc0078d5b1ad2018c6b281710eba35d42248412821b134472540959ad2018c6b28249004e127c04a86ad1de23be47ba81cd002a0fa204ac00f1ab6014c04a80f101f63e9204ac00f1ab635a40318d65004e127c0298c9b19320b3432280951aee12ac792805d1f4a358c01781231c7e3e6c6b740958492003c6ad845300ba044c0048d210df9018e003800f00a635ac23280ac804f014c07c8faf004e35c47ba80631ad209240078d5b004e35c402980f901e640c4351406380a603e4031824f1ad9018e0138d7100a603e40799031059a018c6b28f75000e003c6ad8255015635840ae809480c7014c67e80f8804f014c07c80f320620b34003809b001e356c64d8c99004e35a40558d61022a07a416d82e105ae35946b68a4704aa05742c18094807712ec2608b3c804f003c02980f3000e09bc08680ac800f00ec6b8811d024a001c22f81891aed001e0c58d75007635c403180271aca09240078d5b00a603e407982cd01f6064c3568ef90396074400385832096321c6b98c7f1add064e0078fa51ab5062e6ba811d007635c40138d6500c6003c6ad84af1aee14ec0b8875d08d904960c58d67023a00ec6b88063004e3594124800f1ab601440928f1f00ea35cc22c809f04ce35ec0c985830aa1064e0138d6521320c7a0c5c11d00c6009c6b28249001e356c02880731e3e04960078d5b00c6009c0b88d648247014c07d80f105ae35aa08ec03b1ae2014c091811d01e5048e01d8d7100a640c407c811d895e047201dcd7500c6009c6b28249001e356c2238f750d45009e031826f001e356c092826b1af635d4013837d1ae1009e013812500c6098c6b3800f1ab635e40c981db1ac63d240914027824a09ac6bd80631aea112c1318d6700e609a46b68245001e356c02981931ac6062c6878d71004e35dc10783f703be03e2013c00f1ab60144029816516221e0401387590075064e016805d0d6a1c343db41238316003c6ad812504c6359c1358d7b048a02740298d730b6a048c7dd8d6f009e00941cf8d710b0a076c5d94125824a35d20c4d24d1ad50496031826f1af2027c09282171ae20dfc0c98cfd03c104966bc8053024a35c41fd81dd01f104962c18443001e356c031837f1af6118c22e8d771ae63d0c3a78f1b1f1e1c343ae86b708da1e7c7d285391ac203ec0c0837125aa09e46b3821f1ab1018e6b480631af1043e674805c80c7024c03185870b1235ec6b882610419018e04980631af6003c6ad8257021e2f4c04f8d6704be1ee46b686f91df21cbc3b586ad024a35c422a86a2824b003c6ad8fa501f60492087c257001e356c22186a31ae2117c22c8d751aee35cc2a281ed02c605940c48d5f1ada359c1938fab030a358a031c00f1ab609846ba809f0886118422e84631ae235cc6bb8f4300ea1d3c78d8ed51a8e00b46b181e31aca) (q (ReplayFast.packedGroup 6 0x484c0bb854d1937141c9544adb89fe1a4c5c18b23193e286426288fd02ee15342838a3115b63fc483280c5022e08b464d89a6993f13fc3498343098a23f40bb80d702a6045c7a5872b0f8a327c7544a8383da2a0c5d84b9b868a2afe046850502a92a0e2dc8bba94ef29f42dc8a7e94cf0a7c1a986310e3a4aa4392850725ae045c84f456f9fe615bc7f845f581c6140c6b34249849202342fa40278d2e05f40134a5994ee131445d441594b2299c52c8415157d29665cd834914b22a0a10dcfef04353a1e741812c9cd7194c3438e829acf31dc24b41ed8ca607b43438e831b0534f61a0849b1ace11fc23e81bf035a00922fac5031e56125c23f85f48d17194c34542498a063cac24b849d08fe11f40978d3c823b0ce4281808d02ae049c124800d035a0472730d1731cfe067c06283789cb70a9c0c94d3d9a7a0f72709d1c5142d0de67ca83791abd075e0eb90529af70d146bd4d6181c631e2177c61105dd188628186208a5313fc294424f833e35820f6cfc31c2607b46bb863d06c614b48e48505013e02141278eaa83db25547e181ec9aaf187c6ab41ed9cb6194c70984ff250617e41b181ec9cb713fc81685909cab0a9c182887a8a531a242944e419d3e29e2715c375040609bc80b4e1f9d3e29f270ed1e914352ee62de8bb89c27384c6c14e17a1ca2e82709cd771bb31a1c3298e1b0bf20a1c6af9017031a099610e8fd104ca19f26c1cd210a37170428d4ad795aa16e456b4d7d8d0e194c70b4d7b811a09026bbcd7716ea16e45bb4d798b722ee26bbc5bf0b762eb234ec1830d3931be291902a9207240c6374a9b824e2a6a6bac3c124450a3606f924684fb02341208d5f04fa0a342828157013e48e422d841f1aea4a3400683ca9aeb007c109812e9ae702cc07945998b3203ca6b8c3990769359e6b382c89adf13d478e4d6d8c364a126b5c339210135a622383e49acf185424d4d65853218b41a68fff226d064e0d981929ac70d2493f8e0a9ac30a1c6afc3451e8d356e0af816c9ab3038c1a184990c2a0b126abc3350661351e27d880e9a7b01348f34d3b8c2e0ca496f430381ba0c0c30a8eb5092d34868a68bac9a1f099449649ff853e0a6c4ff4d03879a39b43308f6e99fb1a347964cdf85361c4c7ad917f0f41293e8f789d3096e27123c9c4310f2529061a2823a946b3dac11d465f946a293c52043958cbe199c1ca4cd79896142c62e4cd380de01d46c144e189c2116c9314cc798ba30ec25a8c1888ab11541f54cbb888a10c42338f7101010bee706849a842f0bec72a420f842e083a658c6550c2e121e2448486993705dc27f8276890f121c0124c99889611b2056c17f015931fe22e8424960701c45814a4f949e144451b4c7b9cb6317a552c61d19a52a6e065814e91932a6c55288c9096e2302552c4b9098a2a9254dc8bf152212fc54d4ba786d246bc7a74903893e46c45d384bd12052ca65949299202931e61788f9c98ef185423e847f23da064a637d1b1172d30ce30486130b3d26f64de8be70b8627c24dec5c1137930468e391de97eb117481f45219c8218442904b8d822e2e325ebc6290a1619d2274c4e906ed2f4e101831c977b0d243918ac89737296456c4b6986962da25c6d23706ed2dbe31e85270835135e87784d696d30ddc7b68f6896532ca42bd4b3d961e16e458a4b299dca070c2c04b13834e06d40124b1188f2213a56fc167193d2b6e8378f7313552b261a492d695732b6c2608ade94db13149454a57927216e449e4a4b85fe3fd2523c5b917dd28ee1a4829f2551095628f912884a309541288ddc9463496c83749b9833e43a24bcc24714d9259e4b3897893570d2c912492d8c121804307861519ad247e05e80f89237184c304860f0c2a3fbc94b491786a63d7a48ac3531d29241e5d088f98b722e9247bc15b02d91e8e00f87a285130cfc144400582c20012466c447198d232e182932880bb00a402e48b982164b322b3c6410acd22c625192a28a5b18f4296486780de35f2411c6451e011ee61a192488f6f0ce48dd47b5856249423d6c3a723411e9631a859e8f47006492a465d8cba3af23cec5032269017e081805e8f3713dc92b47958c3e408a2c8c591242d1dae27e85528ea31a1c8ed474f855e459a39dc4f922d11cbe5c68b9f0a1a2e6a387c04b1d310bae17583a88e17088c972470786720d14939470580920e8421c83dc8e07139471d46fd8bae0fd48b546f981c2034484e45b389fa2aaa0c5c18b14ae21bc52584bb0982131c2d946f58e42181c74e418b831645f451d418b90de292c25e88b1096a28c40c58e9c8de706347e846e98ca641ea367c40f190e1032366c3451e7d1b161e48ef48d470a7c31846a18c560d2c7bb90610ce91a7e27e8f028d0713fc735467f818a438a242c64107ee12122efc3c921cd174e27e8ed28b6b1a4c63243218c3a0c822a7c69309fa153a2d9d1f3147516ae1e990208b371eec07845978b72458a2c9c569043916462c884bf098a2df22c8c8f7096e23e22a8d3030bd906c60d889b91701151605581808a6f1954715451d8c6e400a28dc5b91355143e283909e89d33a3416744d381ae208a232c035076a4b4c03d4451977a2ea425d8b9884db1144274865f0aa6118c136867908a21194269833f23ee3d140958f3489d309b433c845108ca134c19f81591e82) (ReplayFast.packedGroup 6 0x21141e549f58b0215f41ec8ee493e7186c7728f9b0af518860128ee507870f0c2bd42fb8d261882007c2fb001d26564f985c317d1003e00791ab17c9250e56b930117ed23fe4ca85c316650bee030800e832b195c6ab400f801e0654329868703da302c7418e8711fe2f9432986871d06140c9999185078e2a942f68aef1c2a412c2208409029607c40f5849b20a60bea47fc6530d0e3a0c6b085030c3a18fc29684791a1a0a5417583bd190248cc0ea81fb0bd201a476648f98b76243244dc6870a5a081a120c5c10b7227d20caceaf11fe250c3128c0b11f2317c5ae8ba11ac229240ca89391136140c1208573160a03141a58f630e22316c7079146832b3abc47f88f916ba302c5d08c5f0c3a003c17e8e8900d6465c26d92810a324c141e7860708fe310c0ca8c7b246a2b6c1b548f991fe23e463784c7129131be47f88f918163a2425d8c3c84831874322824091f331bc47f8e8118de302c47f849f11f23334263890d0b76251247cc4c711f131be60588ff05fa31bc64d8e8901b212ec26d8f2b25822e44303847d210e0f3c0358adb03aa48ca64dcc6f05fa302c47f8eaf1936036425d8f2b15f22e442989087069601ac6fc930506d5326e7448c0a98df0bf460588ff1d5e2c8c7338b3300d6170c4ca82870402069c0da8c0d9c1a136a605c8ff181a31bc8638c0a98df23fc8fe8c0d91fe29bc0768bf99272130448c45b18b62297a4a1c8ff17f2003c62c84c7128612ec7448c3697f323fc00786472595090623c865706723a1c28185731a1a0bac06883bd24661c3c0968fed1fde090247fcbf911fe16a40078c0d127608d425f8c2f199a4c22606cbf911fe30342d4800f098e12ec4948ccd0b7e243a606cbf90b52003c11a4bf9801e23fc07685a917f230bc25b8c0c97f312ec2608bf91cce16fc5e74c0d981a16fc7338bde974716e461f48ff801e16a45d18c6f098e23fa637c00f0b522e8c2d4800f09762e4c2608e8917092dfe279866a86b332cc2f64241826e0902199c33306b247c25bed17917492d9694792cf081d295e30e86170cb6125a3b4c3cf0ed2103a4dbc3cf081e00fc24e4769807e126237cd1fb181515a61b2809e895b084c11d43fb854a0b6c07980b30589039625f8ace81a7039406943958a062df2175c769092d0196349918906e9018634982ea801f190c0ee80650ace03b403082f70522003c90f81f92676010475b81c705da15a4864835d095a28741fd809f26423b041ca8c808aa3131445142eba2521544341406180ca0774030869305d616841fd86f885d7018434982d78bae081e14a85ec80c3081c03280ed03ba2e2423c8061241a16841fd829505ae2d92030c065040e03b45c485d500c23d142eb84790c3a07742b3865505d63adc07791f480c3175c23c861d03ba159c32184b316fe163c2ca806114e50b5e33085e680c30b5c03046f9852a179a256c611095a4a92175c9b7188a0a548c542758e1e126a030c5d90bae027c14a80612675081e03281dd07ee09d410385d9257a027a032cc6f0ea6019452b864703ba13fc3fa859105de429424a86f905d531de63b88a7097e28aa63bc4b7098a22a2637c1dd040e1d4c0328a571d7e30ce27f817b101d081e2eb83f50b41019617b8291243e4ba499d8041186601945de93210602071a032c2f705224cec974804103ba190c074820700ca42741ae92bb013d30ce02091eb00d6003c5de81c68ea707742ea90270ea60d942d0845f237e027a5e1cb4d170316e45a74a579702295c87984c7125616e44934a57970212ec25f8a5693b3276461a84c7125d276625d89d89463165c5184b818c8e2e044aa82ef09b52e0610382fd00d64c1499d828717012ef600f80f2840f0bf40ee8643040e4cb461984610bb2027c14a806526752ea691480f2970304b41b542eb9a720e7c952419583b207540ca8025077a0bac2054b7f9e9a3cca5bec61116cb1be424b40d381a6009256dc1ff215e09bc1a3837520c23aa256cc4f318dd2b5e25f84b712312a0e60d84c5129126be28189ae94ef034417d4a3196ca26524d7ca1d0df215ca007c00f016626ba3dac7b501e528760ee91d4935f47b49564907a26e18bc90049059abe48e465f804f1f790f9e1f38bc2919f39fc0c5449188ea12447b1484382ee1a0a2b7c2ab0add1dae228872f9af22eba355c5c1135d1a0e349876a88a31a0c22889070976131c47c85b922dd11463418e1d08a11a0e22886950d0515be0bb8d3f212e0cc46838d3688a307b420a8a771086114435588cf0ade2c8425d8b1d1d12131c470456f853e189c0f68905143a036474484db1e5611c45188e130e5e15bc384472f8e5e142c2888b8e946331dc26d4a1d8a06240c2b980c501c6287447d88a3146214f473a4a1d898e3fe450b49059742131c25d88f9a27e23f2467ca770d5607b420a884308a21a4c14f850319361522355c1ed082a29dc42184510d562b4c25d8acf1d12131c46746ab8a06189c3498621119e12fc5678e290fa2280c062854905320af428386ab0e2111460f688f91752131c2288e89120923e656c86930c42241425f8b991c521f4450e80c51ff1210e53b81ed082a2a0c56b8adb26262c9c14f88f9170212ec5be92a90a0e14f42858bbd16fe045c27c884291f3130447c4adb95ae07b420a8a7715062b6c27f8693053e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4912163c68916dd06e6182924503710aae27d82ca850b3a0473c41b9a572007c90140cd83760aac18282c7019a0b9a07ac0f5258611fc85240db8372036c14243f1939a130426388be862f0fc418b8a9487e3130425d8a908763130425b8a3684eb2a8425f88c4846b0cdc7a741d7929223141a688ea8327084c0eb406184ea018411a819306b30d0428180e31a7a0f3c1de81b320390b661e68580832709d403081930c8e003c11a8287243e4cac04382d915cd064e11a827505fa018411a861d06b20ec44ce891b03250ec6030827526560a1c1ac921f046a003c3238a35036a0b621acc061050e17a42eb8275243e46ac8e98235001e021c1ac8351034e1be49198e0d213a0fc41de83b11f2e109a1acc275046a01840438287265608ec109828d851a48ca16cc1a71c1a435c0688b13051b0ef489e423580c208d41469239050e450480b85e914aa1a1c16c428d846a09d40308cbf0776003c8e99239243e02341a282871abe17a452a81a716261be44b0423580c20a341ac82752356021c3dc8234851b018414685d722190a36030828d06b20d1413a828703663afc4ec8069013d0a3603083590c3e4a1497e834504ea0a1c0d9800d0486050414646f9804200643db9205004200641a286f9024e2e9a1acc061068a09d40078647010e2eac582809b00d246fc1ac868714d6490a5d5c287012606dc90f8ae6960b0184043827523562c1411ac2351cfa4c7477a4b0580c20a1c2f48ebf0bae027a531cf5b22e6298a573d2f91c1208ea555c4c1150712ec5fd4317896e2a7a043c345010e0c5a535c40d081e0fc41f04a35946a4be24ecca3503f525861438243047e069c94946f9866e008400c90b11c05018603085dd8ea21a1c13f85dc883714ac20d44d3a18e1be2030c061149e09d42698a5d12c246a413a84d314ba258428283c910523c1455586110c0a158c7728ef513b2101487584af221d29762818f7a92c301844b08a4f98ca44ca3dcc1bb0f7125864b08b7a939b230c2628a948557184c15482ab1f152586269861b253a09d40078505079220a4305822906d2388430d842b07921414414860b1dea08a494e8f590c8e0c4c20781f114ba223c6f982251bed1e6e9048be489a7134c4ba827489a721bc2694235846a16a4205471987764d243cd8e4b0811134e03084d28483090463544d38c8e461c26084d30b522582269c2412595102e5378bf886a3140c74482ca80c309d403090bd12e90b2e76f85728453186c83a41c796760d2457341a9845206e40d4821880c3071c349827500c21bf47c38c3280c32f9403081c6858b0ce48d791d0851b003c323828d058a083a146c64107ee432414682c50596008407842cb837208641f081f308150b1618284d2851b0d0c1a8828d1dbe0b22146c2ab01e1071e0e38b7a84530d0c68882cb01be491210cc343051a4914162416582ca2c120e3c2750c8e071c10c8343041e47948ec864107ee010c1dd90c9248a0a3438c82c4843301ac1eb835105520aac0dc802507760fc420441c79d5e474c13a911f025a003c32381c7139a086495a85c1150508665d58be8838f3afc10c83690c8e29ac527864107ee4ad486090c90626223c0e38df30452376a527ca4f230e2eae2e090c692eb0bf45f24971975625c42dc8974975716f42e08ab48097012c0124b858d26241a131c64104c50bf61e391851ec20bf20bcc7b90afa184c0bc4b6b868226740d982871c12090c0fd81f9060a411213ac2750c8e140c5b58345132e35846bb4b6b852e360c87b827488a30d146bc427596d609d4323845117562e142d48d67170511461a2800f0c8e13fc4cb8451250a0a1c98b4bab8c8e359c13a8647175616a470b4bab976616e45d54d799abe090c043819c9acf0354670c68722812dae6708061052d265e83c80d492d329fc2de89688bb32dac2de89968b57195c84b42758bb216ac13a8d770bb216ac6b0c2870a060d140468d5f062e069c91983c1088109d6281929904ea22dc9194a758b7629d2481c4db120516ae6c185d90b560a5a5bbc5bd0b862dda6abc1bb06a134fe82281fa9a6f0d148ac4cffa21e06f267dc7110e36395a670c85d134316f44d04c9f8b7a062a64dc5bd138917662ec864723a60352161c341058515be182861f07ae0d0c06b860f0add32560428e368587187c0d98e55060a267448d82c28bb3325432385d92625325698885d980c235da1b7c36906de17647734c81854a344263dc34519c1176e0d18cfb0cf5003e0078365a666176c1b286870bb931be023804b02b12bbe2b0905b073e45ea360c6870a5a0d942eed191013d0d961b285dd0d811a5e27f86971cbd27d60dd8cfe837b37fc0de80248b670f242d982fd9c96101205cc0b9251d003e00782fd15de1b6c89986931f0e27d4632c693192a118c63249f585261bf404f47e586861f9213ac01907b209d44fa49a9976616f44d44275916e186c2bd86110c16181413a42fd801e2bbc6ff82e7003231bc1e68e0d01a21262100c06b05fa0802637cc7b0c8e31bc1074c7b801e2bbc07782e698df003c57780e905cd2f2e26084b71795304e80a8ee50af5302e1e6919685f30be468e4bf795d212ec57641df8c8617640ef859e97d3304c25d8bfe807700ec5a584b7167d2dee4da84c1239d2bbe007864701a92b6e99f8b7a95af) (ReplayFast.packedGroup 6 0x127626284c7193510562628414890b485481689cf226e171c2e291051391105625f85bd1381065602980e5098a461a0c9c4c501ca014c4c640e580a603940c9819503c216f42dd888c832b06542fd83cd0b7a187444885bb0976223444a891b06610c4e02985bd111106562de888a8327014c07281718b7a16e444b40e580a612fc263819302e213ec07281e1266e0a5a072c053097e131c0c9819500c210540b886470626039427d87a28627014c25f84c703260aac0b8c17103c226d20cac193098e12fc029819509f60c4c99b81e116ee2622189cb1d05570f347b2884e832b16f44c9419380a60c4c15581930c4e018424286490f5212fc02985b90e4a237c2dd819517990aae26384bf00a60aac189c3131b050aae4e985c10509064e0c982ab097e014c24e89a30b822e4224ec19300a61e6a0c9c0610325121625f8053104616e45918313999a2f920fbc5b91cfe283a0c9c4c703ee14045ee40538326295402941db8b72250a0c9c0530bea2e240ed85b90815014e313806100a619243d38e0f03260c4c2ac84ff093a31dc453902d0aa222d465b91370a0e17142e38485115d127603080530326189c32487b10e721ea43928713068a45cc730819f22b21274030805303260c4c31386490f521c4c3d887391cc216e447c861b0b5615662ac857f914e130445545598c4e19243d887390f521c4c3238e610b760832189c62700c219243d487130c8e140c18985590b722a0445645598c3a39fc06290a50c1a425a24ec5bb11a10c4e18991bd08f2228c24a83cd075716e445643138c4e19243d487131cfe031424e8573236216e41e682848327189c03080530c921ec439c87a70e361ea438984c5062610542ac81930756186c029862700c219243d487130f621ce418985ab0ab3131c2628a2d1cc216ec53643ab80c2014c18983aa8327064c50244158c4e19243d3871b053e0b1e1a482d08327131473f80ff10023a3c57982c703250eae26283ab098a189c32487b10e721ea438989d48627189c03080530c921e9c38d87a90e260d1430e85030626156499c86a90afe105468280ff1cfe0b4414f8a028d53187428181b90ab115fe1e69335109e0384308913d035e15fa2acc4c7097e156450b8b8f25f639fa2acd33710f2381c8de43138a06018432381f7062628343b5431380c2140c0fb861d037107de26386270c921ea438981f70ae6031473f90d283ef131c25f90d080a7191c18981f70ab21aa447188f1098223a451b836900a6344c68a90968d53191c18986a90c3a39ac84b836900a634522acc1f711420a6431380610c8e238447188f1098223a48fc8a3711ce23cc23a8f6920fe1ea447687a10ab2024c47548e183ee187428181b90d53140c47484bb11c2239499b896083ef189c0308647098a131c0fb8a0113fe23c459f8ac3146e2d1c32483530d5127fe0fb84c7097e191c28189ff159a140c1a28a0d132d27fe0fb86470ed628344ff4a0185322802506d2090c3a39ac84b86cb06d219544c5807c93ff07dc28184c7097e189c0308a0d158e27fc5a58573018a3a9a566cb4b266e2c820fbc4c7098a07dc8d58b3e83ef131c323834503ee187432b9097220d2a568a18c168bbf14142ef8996952338ec1e54a81868a140c4cb82d916520f3494c81c314ed29ae65f926b2471295634984ff0c3e06cc84b81b9050e295432a8d5f06d22a021f6c39907d907de0db809303ed29561a28a5494030a7c5004a5583660a1c4ce81d10486053413f800d125a0b220fbc313050e2b9c0fb41d18ca61a1c0e84a3789fe40b24ead1731cfe067c062837922b927363438ed283ef0a1c0fb49c38b7229f2442c5bd110925862dc88ea8fcb187c3f2491f91d6170444441db83b62ca248dc84f0cc6353464e8ca491bf27548428af891ab16e44e142c3858627ba469c5bf122122fe2df8bd09047263c2e08b4c8f73140c2bf920b216a158c070912e8f5b16e42de89d48f470ce44cb41f78476090c70481f68eef3b942be4753a4fa260a37cc5b91189034e30a80d28adf0bcc2b7411d8cae3a1a071c0e302391b4e32b8e2e84fb0d1413e46918c02246a089c449022502e624980b88cbb00843d146418cb619722ebc1ed17610f0e2b183c2884701c466943238646343a20cc2e3123d045623e811487f718ac16843f7888a10621f3c02110450dbe021923286b3058c3bb407784de01da19dc15f19f1044e0af81128617111c665430182be4bca16bc1010da50b2e31b87ac8587358c58641b98d263b4a0c9c193096e131446a419391a612fc57440db81b60b0c0c9408b81160134220419381b606cc0dc800d054e187c32382cb0616033c21182d70cae0f9c0c991f4859706e472d80da84f709ec0fc41b981b60b2c0dc864107ee43244ce8ebf043906e606d81b90c8e0b5e8d5820e8597036c1a081b3059506e606d8341036606e4165c28713b2411412141b986b2036e5668eaf01b60bcc152864305e207741768f4d0ea60b2c75f836a81b70b5c18285d70676036c18081b900460dbc15390d9026239321b7c291060a0cec7a883fb06dd175e16b869105ae0c148e9836900c2237c6fd43fb8baa17a216bc3fb0d260b5c89943fb87f6191c20585c1111d120e93a81f887f72f9417e8d8285970cd438083fb054a187c077848323d9034e15480d3051e)) (q (ReplayFast.packedGroup 6 0x1ce43d487250586189c03086490f4e1c6c14c85c1058e260a0bfc0dd1461044631386490f621ce43d487251e620a6475380370692382c4bc837481bb00ec313805300c20d1406e86490f521ec438987250e720bec0bf8505011a39847ca81570316059c0bb811705c2092456483791a0a06b40df834d033a0d8c0888b16833b0c4c0ce8363868a14140468157024e29aa0cec4c1160d05fe02987f506c6014c0ce8e89007601841a286471196062c798819f20fa05fa1b1c053033a3a2401d836317c213045e2436380764674029819d1d1200ec2608a9485f7031406b88ce833b067401d84c108d5067601d819d05f60c4e5418c0e85f7191c540419d80762a5431380dd00c219243d38e0f007639ac0ce8be117de43d45e8419d8b7e0dfc61c90f518b5037602987f50076014c06e8e891ce22d0a06ec03b00a62d3c3fa803b09762d8201dc2fb00a600ec06e819d03c2210c36289a085f703740ce8647046b0d142ef419d80a600ec06e88431d1206742dc85bd230e13044f3419d81ba0674030803b00a6189c32487b10e721ea43898e89108639842dc88cb145e1304524419d833a0aac11a406b80d61c62170c1c105920b8430991b485c3070416482e10c2643c211ac053007603740ce81e10c3608d432386c5038a4a7406a866323a608fc500898d00c216f42ec8847132108fe31e841a846b03740298647068a06740e2c5050d8a265a0cec0530076037474488430b72261a088c08d0a0a0d1431e8dd90a5a0d8c1438111244e405c6378a9b031a29aa06ec0dd02e31fd402940dd8076014c0b88b7b033a03745f28eb3052d06760308be5144e0a5c798819f05b105c602988cb00a600ec744862700c219243d487a70e2607140b8819d0b7628940498e7f17be12342ad419d8b762f020b8c06100a600ec744819d038a189c32487b10e721ea43928713068a13042dd8a1f16e23cc473f819f018a456455c8b2902e20ad40938234838b2f74260915c833b014c01d8e89165613048ab417f836e06741438ae682e30d14296863d06c604440e181af0c3632cc913809f0f82020c2b181c5029e0ca411f411199664bfc04f40cd9652265a01dc0530222355c029803b022205c4066806105f605fc18984b70f590c4e01d806100a604440b880cd05f6461c0bfc61f0c4e19243d887390f4e383c1a0869f0b7205fc25b8693120e30f217dc393019b018432382fb062603344aa431381ba0f4c97342fb85f616e426942fb8c4e19243d38e0f01ba073c189417182e20aac08840d3822a034c1eb424981ba073c1a180e3049105c65f280531196044602982fb02e2044442190f7076104460b882fb00a6105408885bb143e12dc5104111822216ec5084111879a044499a44158762302c70943f1978212ec5df417180c23cc40cf82fb00a6191c0b885210d8a210c4aa41718c4e018432487a90e2639fc06282fb00a60fc40b880611e62067c83e86270c921ea43898e7f018a2dec14c806109b60734238907f13510fc60628647068a2a040b88647175625520cec1b7010e067217dc05300c20bec1f885b9147212dc51743b1876228ac25d8a2c87e3189c32487a90e2616e473f84d3018a05c20bfc4fd0d26203c483816702fe306c7669116862716e45c88ba121ea175a17dc05305f60c4c1f885b90b7a39ea1f8c087068a036426d824908fe07dc706431380a6036432381cf17ca136c23f9197079e0ef41a28287181a2c4c189411189f6203c088840e862728d40fbc023050e2c4c19b84ac832b1a4c18980d48077014c0fb8d570076014c0fb806103290c4e2a78523192a352a0cac1950c4e05c432480c50f521c4c73f84b7141106566ab83130c4e302c0b88195140d07de029803b02e2031406b862700c219243d4871303ed0c4e17d8b1a82e313fc0bb8f9f02a6198c2a9403b82e200ea155cd5700a505c6313805300c238140b8911c84ab11ec929909e82e34a043b685b91cce302c5998b5d169a40345aa405380a605c446384bf098a131c5518a7f15322abc66684fb15164cdc2df8ab482e3014c030862702e223bc32487a70f62383c39c82ab04aa2474260893d06262e144a7431380c2149c67b83471a0a059c2a5425584aa0aae313805300c205c447786490f4e383c495920f0976240449e831311a60aac4a243139ec209d449a913b129d09d63448653078e246c552417182e2131c262805300c209d45a18c0f146e13fc611834d25c6341213ac17104ab014c313806108f2140c2fa849703160656062908282e3131c26284bf00a630c407a8bfa80a7014c0b882550b72231445d83f10c8e23242dd819511790956029817104aa09d40f085bb117909d6029825502e2230445d84bb0556230a12ac0530df205c60298647098a05c446483f114b216e42dd8a97150a065612a85b282e3131c0298171032a078413a84fb266e29d213ac1e10b762a1a0cac4c7097e29e41558a9e82e3014c0b889c3199a064e2dc89c682e316e413a40e58b722ab2029c19301ca014c3138061032a19243d38e0f062610540b885bd242a28dc44f91370b8a171c882889882e3014c0c98170882b189c03086490f521c94323888f025a4214934431381ca014c32385bd13b50656189819381ca014c3138061098a064c32487a71c1e105424e81950b7a12142dd84fd1361) (ReplayFast.packedGroup 6 0x6b60d689e287df0fbc9194477a12a04ba0a6c231029911ae34a8e18883715fc26284c714590aae059899e841b191c536820c854f0aac1538aec882b3d8c33f9224856b49b407882b5065910261e380d287f71abc02d43f78e360fea1dfc7a70f62383c39c86730c5e0dd2169c29905a509562b683be838313d412a4179838205e21f7c47d1ae9072e0e58d0287b3003497c43c5920625521e1cf551a750eee1cd83f686a326bc1a8436f877a0dba035c06b0976131c495411d8d2a04721c9ce3107c9034e62280d2815b019c0564389856e40d21b1c33f0a6d0d0e83e820786860b641b18343040e06fc3238b2907120e460748b28871303bc107436386860b641038b7a86870d0c3dc83431bfe2b421a1c647040e286c10381bf0c8e37c2103ca4f037e18fc6858689040d098e0ee826281af0f641e280d6812b3dac2be929924ca02520d6c4c103590d06322861705b601f219ac391196617a2113c693044d0c1e27984ea860b10240f642fb825e0b02178cc3b189631b423b8be685872c7c16142ed9dca32c2164c6612561033e06791b8858738fc69642c187d24732155c4c724cd0a9e26288d684bb412c20241db88d6303a0e8cc4118c612d461040cf819e131c25d8890819f225425f89d280d730c425f893c80af0124946400d801a3a7c0068cc900ad00360678343001a015c12e89f5182100366be800d05f6033c00681db068600340e8806b04ba0a9a06fc1e701be01b2135d21b0d9d0746006826b19920742153c9f517c909ae135887a83b70a9c43d82c30e0106ce4bb8c708327064c636414d88ba19ea006c00d05820d0c178805703b60a1c0a6400d86860bc402b81db03660034164826b933a09fc49641db860e07460679164829b07440a68242837730642618c5c8353006c58f856a81cb3854767867c81b702cc01240cf819e09740df40cf837e0a9406781bb04d5033e06d81bf01ca4acc06740dfa49e0bb2067c1bf03b619145f2800f054a0394323861f01be0bcc63c8343019e344450d83352405037e1798c791afa1f940d480df060a0aac03686fa866b0eec1f79349176a196481b41db837e03949598be5037e191c19a868302ee076a19ac2f3041d0c1614983c285a33d3403e41db83b6483a14fc9bf132906fe757803a832b2fdc25b84c115ed039675782f10075015e1c48eaf00ae0cd403583070076299202bc0e51d5e0cd41b4806b0d261f9402b81f50bd90396757806b060e0cd401d8a65060a0d8c0728c67082a080c4ce924a81cb3abc0358307007606541b18eaf00d60c1c19a803b14ca0c1420d839303660d041438243011a06fc072816906ee1cdc38f862d053e0b4220dceaf00d60c1c19a803b16790d8e757806b060e0d8a20acb1912a22af40b487231c150b861708a6113f90f5e8af8b52866b3abc695833503660a1c121800d054e04dc7a743c3a4863d721dfd15122490e4e757803b00d60c1c608437f878e4aba1b1c03b15122db218bccb303f503960728aba858f17044ee406b868601aa102c20506a60d34560420594b60d2c5344193961e08144f8406b80d613fc2b78193101d0aae1f782c680d701ac153887b02590aa604e836c80d706a403581b3050e26747b581f880d70aa418b806b22da0aaa18bc3bf1c410aae75782aa85530aa443d899d0d222daa154ceaf158a0354155406b80d60c5c154850503520e7c21d4317874e06a2035ceaf06d20aa4282806b00fa3cfc91c81a907860aaa035c2a900d64774301864c80d706a415483171aae01ac3b5431783520e846ac840514350c4e2dc8c5285530aa417dcd010c9a182443d8be485c32c2c5b1834915650aa6170887b03660aa4143899d252638240fc42e19d5e00ec8b2401d803a008c6588426858f0eec20242c3837626f2155c03b1821092627891610ba108fe347864e844f19545bf42258b7a25320e2c0a9048506fe98c8946835b13144a0419d8b7e31720cac77f18c5064e36e8f1701e105fe0bf85870b1237f20bfcde50b0a37ba0b8cdd71b1a089c6ee41119876312c2888c7081cb16e455b40dd8caa13e476e40d79dca3adc7ec40d3909e1b2c75d840480a70a1c0ee8d3f048500ee0b8803b01a62abc02980d71d12130454c40d781a600ec55184bb155d034e0b8805301a6355c06b40d381ca037406b811101a600ec02980610c8e16f44b68953025a071436289650cc6035414d91d3047e25cc423896e82230d1406b80d300a6191c0e240e581ba00ec18b40d781ba00ec2dc80d681bb034c87b80d30076039425d85b91542333453e40d38076034c2dd80dc81a700ec06986470b7a16ec540896a81bb2a142608a8681af465454b40d3832600ee06980531aae035c0698053007605dc32386c5032900ee01d80dd0316034c2b6806102fe04443a980d31ada035a0bfc0dd0076464a06bc0d70556034a06bc0d7007603740c5862700c219243d4871322e6067c14c8ea7018a034c2b6819d022205fc3a941118c4e19243d4871322e61ec439c87251ac604420ced173033e2664807817f8856422c42e40d781ba04b2069c19d00a615bc313817f00c219243d887390f521c9406e803b025a034c58689ef0692382c112837481a7014c01d80dd033a034c2e0912d098227a2069c0d701a62f920cec17f01ba00ec0c5921d00c23cc431386490f62))) (q (q (ReplayFast.packedGroup 6 0x37a429d8dea800737ac0018de500ba36340348dd1014e02d605a86211bcd02d60538d5d005237a422490471bd2026c2168435235a378a034c06f00aa37a439880691bd2112405a8d5d0152377c12582471bc23774327875b19421aec05d8de7073a10c420084171b7213441938eca817737a404c80bb204a375c71e821f00fd02ee216843518fe0e846f140b59bd2112405a875d086e119a05ac0290d62094a034cdef00d2377c0548d5d0156374402a8de9016a1e7c3ae87590d6203f43ba8cdd0b9a02ec08940fd9e361ac422a8cdd0177127c07d80fd0c2102d66e8806f0e6237a2034c06f00aa37a4224809b19d633b41268c990e621d743ad87591ba21ac435d80911606029c0258de11b723574310802919ba379c05d807b01f610b421a80f125a2378c17492f71c7e4aaa02ec0a5014207fa025cd5d1e4a375a001cde91bd6112400183ff1bce0e9c0258d8d014202946ae8ddf049a193c6f7875d18fe1ac421c8068809737ac6f4844900961b0c3b1864e809737ac00183ff1bce0e9c02e8d5d0152377c12682471bde377463f842d1c96409466084f71bae36c405a818d009501766f484490c9e1d74358805c87ff37a4224864f0eba1d6c35886bb07fe377c05280ab015236343178dd087ff37a46758ced049609341238de11bde37743348d8d086240946eb818d1952378c027805d1aba183404d839f080600941ff8e450b1e48b2334cddd014235747928dd7046e393a034cfbb1bc5000e6f48deb089201a46c680a10146193c6ae8dd11bd2040c028875d0eb21ac419d800300b5193e2368de880d337a46f5844900d237440538d5d0052043a310cd5d005237a4224931480d301bc6f48deb08920264310849f0c9e0cec02880011aba02a46ef80691bce32ec331c21f0456088c6eb8e3d1bb901a60288d5d00d21bfa327cde90d5a1d6423384350862378c6f386ff080618be6ae802904a518866f5815f00de37a4224862f0f02466c3ac84d108ce10b421886208c5f059c0288d5d00d2152c41346219c4a379a308cd731b6118366608db08bf70ecc90345f582ae080c38b45ed868a3da45b4834b0f521ec40b387250e722afc1ba826f022e2f4c80b4487890e48ec01242ed836e0d0a0e1c00f0e1106be0d781c305d917966af86f3202d178e75b87b2846b14141a28f3f04690afe7ca82bf1abd177e2ef80c51ec61c443898f390e6a38ac65545df8a0a02341a28f9502ae059c5c645d5869602342ea87350e261c947b1912b2449175692c8f7702ce09bc55f8d5f022e26e21b1c69506c5167e17b8f808a9b31cc2dd85bd0b722fac4fb823518d1149e006818a892713949084489897212d4455426da14609b21e8c4d10a6106ae17b81aa879f49ec3534395a33200ea17dce851ec50bbe31892a90e3e141c39b914b0a99082631682cf245e3a520eec299069a3ac2091c1dd02462c7490f82091345048e10489a302462e643438b950ca6436c5c8861b1c3616ec5b942098b7a2e52091c1231726082433690db1722035417782e51c810bbe09191e1033e0bbc831826f05f62e542dd8d5f16e50bee11689a285df0d3453c866d21b62e44164ce9f01a908262e38b9483f71ce469b41dd801a2852091c12321b62e420dec209202d048e293856121c229e40de85d5173218b45ca85c513464a7c567812306a642220dec00d142a06f45cb806103ba436c5c891991e6229e20eecb95033e41f40ee41bd972a06f40eec5b9172106f63ab8b9921562c7431a800d142a158404991990b3e268c53c81c90532395c38e871322e6067c0d0907d1721037689184292246037463f85e881bb06f406e81fb03ba426c8918cfe8493070c0d78024837b15f4817912322da159406e84e703f6077484d80d50b020f448a240dd849215f489180dd0cc619a417781bc8493448c30888450592092206ec2fb0bc6037217dd1230bca1094330845b037b13ac24481bc85df179481792c70af507ee34985ed0bca117414a40c18c2e38fc06092aa83bb448c212884508ba1a02084cb1f0e1d034e03081bf0c86034a02bc04f00ad034e0df850303ba0e542cf8109092a17540df82ef01a6465c23c85b900d504260df81dd02120e542cf92a508c2077c1cf85df0c1a11ec23f82ef09260f3c2019233186617d4281861d19ce07ec0d3812d05f517d62b6834517c9177e2b6861d037e0e540ee92a50bbe0e7c1ee8a7308061bea2efc08717c904260df83950bbe077430e81df02124a942cf83c707aa0f0423085d51a720bbc8768a7306d64bc22efc2f70d2a349c93c41098c3a0774911860d0c2a11ec17791851cb204222ecc3c901a917461b4807c8b6712ac2588e3e8b5702641b3457f9e0e3a8c10f842d1a0d0b061928fb0847308e4160456f8a8a05622adc0c71479081e215820689073d64241435f8c7e0d7c5d4412589f204922acc61d09e2125a2a9d30d113913c630384f088a737942298dea8aa3003c708454f8c32194c3428e1a847f18e411f452d9bfe3c1431045278c8640840ee8aee842f15ec2be804f042d148e2eb850b1739143e1a291e289fb40d421444fb8ed20a32278c6110f6912b652690391465123627a848c893b07dc012448d88f6049221dc50f0ce90fc65e583f084f71cf46b8425d84ba10ea0ecc1d904f512160d381b514ee2c4a0edcaab03b5) (ReplayFast.packedGroup 6 0x17c3a0848f0771017e35e8ca8802b363421a80351bda00140f88dd70aea00546f78aff0eba1d043c383b9098a16b200ac04f1ba237b407d800100da00146c681f11bae017c2ba800d086a00d46758ced1dae01e43788741076e48fc1dc8397002a0e646f3848b034a37940638fe91b6234bc5b24079886a00d435e822f010101de22584491bde3b5c6f5406788860a5202fc04f1ba237b42ba8435006a32a435e86f10e8204c41db83b91b62005406381a4800b363421a83b31bbe00146dc806700be11a2033c447088a11246f28de71bd60e9c24985050881001621a800100be4d1457f84691bce37bc221844916b637ac6f0823104ce00146ee405f8eb61aec654405d80e2377c0fc857f08d2092c123875b1bc2377477b818d046e321472e4059886a1192027c04f01fe36c2027c1031aba03ec0008ceb19da00fc059800d00da4b3c027805901e203cc74f90c3077a37b400783510bc61534657817e80b333b467580fb02063574000803f00da003405992cf009e016405c836f177a407c76f4059816603ec0818d5d001a4b3c8618d72809f140c2018495218613c4276403380de08547e8821f1bde01e412c8f2280070034073400180ba013c6f580031ba237a429f844900de07fc233875b0eb21d7c35d86eb060201ec000803300520cec6eb8d5d03e2377c138807e8007013c6f58003013602646a780ab1b1a377c02f8db100ee1b7c02c821f0446019c6ee8db902c6066410a80b11909016603b86bd0132026c6a78d8d014e357401480591bd234d43c980811bc6379c216903e80ef017c6d880990136353c6c680a71aba1ac40808cdc80bf013c6f581311b72058c00180990136353c6c6806f014e357401480ab1bbe37a40278deb08923f1c12582471bc20c8c6ee405989a237a40278deb0a7601646e880a700be363402780b51bd501666f4804f1bd61124001853f00ee01646f04077809e37ac6f4807706020dcc6ef80a92512357203bc04f1bd637a4034d0550dd9017e6f4804f1bd6112400180a1014a028c6ae8ddf1ba2014429f80591bc20e2c1b9824b06021b94048854b1041016605e815f08320b8c24f80f10a2e03ec3bd86ed02d9013e0278de30006017c03b8dd101fa37a402c80a90142377c6c6843519521afc36186eb0ec62bfc6f7826d1bc20dcc2a0816e80b3013c6f1800300be01dc6e880fd1bd23574056802f19e601646c680a51bbe0dcc060404f815a01a46ae80a11b1a000c02f80771ba203f46f48ca30dda1d8c02780b7073e0e846f28de708620c2a027cde9015a01dc6e8800300be03f465186e70d7615040348d5d014236340548ddf197a01ec02784310742379a07ec15d018310646f040b78142363400186090c2a33ac67680330062375c6d880b7208501a6001805f0832378403b80691ba101de02f80030c2618246758ced00ee03046f1809b01323ee46ef8d4f1b1a029c6ae8de901fa10c46f383a10f32013e0018099043e08ac1118dd71bba063c02791af042903f666e86af0d7600a403d40c1813602646a78d8d014e35746f48cf3015b017c00186130c1233ac676807781f61662033c0030c26182430a809919d6087c111806680bf02b403b805f1bc602846c680351bd210d424f88cd0e921aec08940ad893e017c6f18de91aba12bc6f2802f07d9017e6f4805f088e01de2578de480cf0f0c6ee405f80be000c0338d5d015a040c0808dd105c61b746d840679bd2029c6e88541014236340548ddf0086127c00186090c2a37a404c8ceb19da0b8c05e84af01e2379403381071b6200c46a48de7074249ac82191af033201dc11e8ec30a522692056c05f093e000c6f48d5d015a374417180bd095e379482c86eb1946056c6dc8325207a0b02056c00305c602f40b980f080bf127c00186130c1218546f4809b013233ac6768de100be36340568dd1014e3ee46ae8ddf049603f40b08db9095e37941748cdd0d5a3bc46b49295072e379c24980c1085a012a174c101026236c207ecd5d005201bc7e340ad9bc2059c0348d5d0152010c1c580691aba02a46ef83730496057402f8d8d00de127c0018de90a8202b407d80ff1b6212bc76f8de51d6e01541cb8392815b01bc771881f102e02b43e4406982ba017c6c68de90052150412986b30dd61a6a02fcde9014202940518d5d1bbe37441b9815d00bd000e001805d80ba3632001c0fd1aba000c6f482e91bc601a407d81011dd636c46918de480d307fc04d809900d237447dc8ddf01fa0ff46ae42e983fe026c04c80691ba23ee46ef80fd1aba0ba41fec6631ff50ba60ff809b000602640348dd11f7203f46ae8ceb19da03ec0808db11ae602cc25884ab163e1c3c02541ff886e37a2034c0fd1aba00a40018de90a82094c08186af0d661aec37588f71b7207fc6f1807b085a10c403441ff81fa357401482530d5e1aec6548de881fb02846c68de901fa378c21a80a71ba2150465486c30ec611ba07ec0fd1bca02a4001809b19d633b41cf840324ba0ff425485950bd103f60508d8d000637a407e8de303fe10b421892c71bcd07fe6f48447014e37440508d8d06161d743ad8f1b0d7633046d8811300120f9424f81071ae5044e050807b1b1903f60538dd1014236346f48435006a0c2c7df875a8097377c6eb804b1efa409205dcdb900d34b746f340038006)) (q (ReplayFast.packedGroup 6 0xc00a8d8d0002011401180151b1a000c0a58ceb19da0cc2011d097011d005600185390046378c00a8d5d005237446f4803f800a337403d86b31bd61bac6ad40359bba1c2c6ef4029802a357401480231bc6000c0028131206644646f4807f19e210b421884291bcd00560118de3000633ac676803f1ba205dc0068e43006a1b748198015077a02440fc403f800613fc97140238766000c27f8ceb19da008c6ae8035020e2c4407a84f10929008e0028cf31bd100261d884ac8007008c6f480091bc6013401f85411ba202cc0828002807f00fc6f580091bc6008c6758ced009e013405981050dba40cc0738645054a32042558108806700cc266404f804600d46ae8de91ba200fc6f580091bc601ec0278d8c80f700140148cdd0d5e1acc35d86eb00f63f5447b842d0175013e6ae8de9026e36e40ad8aca807f37a401180351aba013c01f8dd0809f000401180b30012378c0268ceb19da051408286dd01ce0a943dd837b030100fe0af8aca80130ecc0048023081e00d6059803f020e000a004c023006a00246f1804f1aba02040f68b8b262600bc50d8955018a0014006805b14261ad438680ed14f6028459382911bbe170413c40a1853233ec73f40818046002401a8a1b12aa33b42c0857b239637fc309860501d627ca027c023006a041c50d404b8ae237b201ad00100460062004c0230012255400cd0670361002624f804b1bca00140278d5d003210b46f48447010237440048f8f0d6e00d2004c42d009637940118005252a0f946f380091e6e016c6778d8c8103111c185875d1e361ac41f2800904a500660258de50046001479783a11bce006494a8d8d0e9a050409b86eb1ba236e40ad8ca31bd1013e0268001020e01b2025c023009a2d5c1cf83db0a4a00146758ced0096032c0278579245a391422c8461025a120c8088900809f0004065900703f9012e011804d16ae0e7c29683da806b337402740239bd2008c01a8de5009637ac29d800501b223ea025ccad188a391a01ac0231bd2122c0028ceb19da0f8c050849f08f202cc05185410a7637446f58e430282041436e84b11aba363401a80290032378c0408de70122012a051c0a1093e37a4011848b000a23ec26481070e7e41646ae40a181b235ca03cc53b1bd6117c2974035919a00d421a827a804703646b9900100f202841e68ded1bd20014011840d23b2028c8818de7086236340a08dd10a8224e449d85a9127d008e0689001093e01e405083bd079a01346f68de90916001420192ed1bca028c0528de7084a117401140a5800a4a54218874d1b1a1cfc0a084c90a823742051c90d122616a448740a19bd200146f18c45080a38946f3842f121614ec6f5845f218614ba03ccded000a33ac2808721199a3d841e390f7136e181c70680771bc6103c326800d197e033c03c8dd703e206346ef8ddd044636340a586e880f315d4142855280ef001429889231bd5013e0a08d8c804737b456285a102fe01842a640198d723372002cde9000a013c6e881411b6202840118005009e37440a4801919d633b41c2805d9ba2379422380550bd2377c0998db900e2051c0a4814100ba0e0c6f08161049615fa02ec1f91b6236e40588ceb19da0e3411c90a3085a37ac0b1805c8047001407d9045009e374445c8539026600646f284470046127c88c8ded080a1d1c6f2929507d6379c1ab817e806701846f6402381f6013c6e888b901ee001407d804f1ba205240a08ced0ab219440068db1003237946758ded001e34c42a38deb0946156c5fe4019800a013c6e880fb19d633b400c90450806378c6f681411b62123c09981492582051c01188b90ca21b5c07b84f1001e2ff457a8deb060e152460386890a223092011c005009e374400080fb003241140a08db1026636e403884032582378c247817d0e96083c1f984af013e0a046f582451bbe11240b1853b107e15fa00cc005009e374405081411b61001603c804f1ba200148198db1014203ec0278dd101e6007c6758ced01ee13c4968903303e23a7c75788b909fe42940ab83450e0e05c44ed4005800a378c07d8001004603c476f80191b6200cc0808d5d080601b2019cd8d009e374407d80231dbe36c4018807900ee127c6f28055006635246f34033809e374407d8edf1b6200c49368db901e202bc00f8001014637840b08d191bba096c15a80328147097c1c08f0f1a660aa431e86890299008e24f8079000a378c6c6804f1ba203ec32280ef004636c40188ded001e02947878d33219a029c6f280a3219235242a68de708ba05fa053c461226502966c680051bc601e40118db1006203bc24f80fb0b360abc051839f0bc6010c05040a39bda00046f28d491bce49ac0218d5d1a8605fc130845d013d02860808d5c80ff3574014849f074201fa011c0051bc6013407780791b1a013c6e880fb19d633b46f6800f0122008c1d183a507421e546f3928f0862400414683c116f1024602680ef0c8a00942f1825f070234cc0068131017214a47f78cd08103127c6758ced07ce01fe1cf8de71a923792025cceb19da12cc387804b085a4b1a03cc00101f6013c6e886db1d5a060202fd34100f500562018043206602cc07380b9215a16cc1b740059b1a00540028d5d086a013c6e880771f823eea00acd8d002a010401f8dd71b6237b42ba8435006a) (ReplayFast.packedGroup 6 0x400280031b62008c6f3800b1ba200240088d5d0056004c6f1839f1bd2016c3578ed9002a10b42188d8d1e42052402481331b7202c4064848b07c200a494c8deb090e0062014c011005d00660058dd1002a10b40098de3001237a40118de708623634676839f009200140088d5d000636c4015805b0d5e3b640998db90162032424583e125ea151c7234015800a00446ae80031b6200ac6f4805b0d6e1d8c01192bf1bcd004e0018db100223574015800507f6000c6d8848f000a00446ae80231bce0e6c015800b1ba21bbc76c83b5086636340998031191d0046004800b1ba2000400880430806042c03640119bd200240118de7000636c40028de300720e6c217848f076a1d543a184d10e7e37b403084cf099614e424f80788013008c6f380091bca4a543a6873f002214e400280328023008c6f380091bca4a547c786b7001637440098d8d028e05240998de9000636c400280011f66357477f88b9002210b4047828300b900460118de70012379494a8f1b0eba37a42268468801300a46ae8009002636346f480490022378a004c0291aba127c0058dd1000633ac6768009002a05dc07b84f1047e435c2c84015802a02fc0018db10056002c6e880231bce37941ce805500ea00140098d8d026636e46f480b10022016c6f186ad07461a640c18024802b000c86b8019078900266f284a31bd6127c0058dd119d633b400a800902ea03dc96884f106be049403b4009893e00a46f284a31bd600540118003006a4b6407c8f9f21ae007c01080af0432002427c84ee8013128c6f584a1094e35740018db10056127c0118de7073a015403a80050a622bec004805b0d5a1abc77886991db24b6c2ae829d01921e8425a84b70e3a0b4c55840358016374400080291bca128c6f58015030235740018db10056008c6f3839d00aa01d400280e9006a004c6c681331b7202c420383a300b61a7401240358096000c0058dd1000206040748de5094637ac0148d5d1b6200ac24f80231bce0e74226805500ea001409981491b7213bc058853115f637a4203805b0d5a1abc35b86991db21d8c0c180c9202a12d425b819d08cd00560058dd119d633b400a4029801637446f28ceb19da3abc45c84a31bd600562a380131a623632008c0231bce001484686b70ec64d12005c00b006a37a2005c0231bce002c2228de8801700446f780291bc205746f580231bce01d40018db10002002c6ae802b002a0112005c0111bde00a46f08deb0002002c01f8015a1760942005cdeb0046379c0018db1001601546f28de9007a378c247842f002900fe014803f1bc1012e0098d8c808b014402240118052378412c815d0046379c03a80031b6200446ae8051005601167648252802300446f180291bc209646f5803d1bca015401fcde902ba008c6f38075000a323201ec403195900460118de7000636c42478011001600542178de8802b008c6f3839b000636c401c8005076a0d543a14011805237840118de700ea057412c80151aba0e6c0018db1091e00e40028f1f1f12354c36a87411e4e1b941da842d0866363401e8d07043e05ac6478ddf00223f841058ddc802b01447648014806302c46dc4029800636c40028de90a8200a46ae802b1f6900a66f480011bd6004c6c68caf1bde15040148de50046379c1ce8ded1f423c6c3ae9346805300046578def0046379c22f8029013e3edc1228ddd19321d841dd87791bc6173c1cf8403198500a6011800121463edc80840238006004c6c6804b007a008c0188de30872100c0144031804600c46dc803f1bd6058c0018db10162001464786d10d4a043408f4023807e37ac6f284a308a6000c6d880311b7202c40098d8d000a008c6f18045087237a429d835909a237b45fa817f0b4224a486a8c2e809700fc0178dea807f000c6d880131b1a00fc21c8de3091e00e421680311b7202c40028c8f0db21d1402583b8807f4b1c6f184e108b6000c6d880311b7202c40098d8d000a33ac6768c8f0da21a9401f8dd10292109c32e92b109a2047c0b082d71bc2357465c8150807f000c6d880311b7202c40ad84131bd100c60098d8d006237ac0998dd109ca116c8208de31bd200fc2168703000636c42478039072e0e9c1da8de50e821d74185403f806237ac272898a806337a40098d8d000a14ec09980311ba100d629d80050063057c034816c805f35746f480031b6200140158e2680530e848498e24802737a40018db1006200140148de3091e32a402c86bd00260622014cde9000636c401880291bce10c4222805e805300a41cf8de9000636c40188005005e37ac29d844900be3ed42168d5d1c4a010c2019092805f00a46f4802f1ba2150401f8d5d080600d2017c029073e0004118802f1aba100c75f8f48805f000c6d88031000a3374678842d1c4a124c268802f1b7100a66f480031b6200c46f2844700be10b42188de70742013c6e888451bd2379422380051bd614ec7da8d5d0b6a00a2027c447000636c4018805f0862379c21680050a824d1c3af86eb02da23dc0af8db9092637aa022c003211e0004024843907420f84790804500c6443c1248776808b10e49634035895e1bfa017c0031b6202c435686af0d4a1aec08f800102c605846f58de108b63edc787803480533abc45c402391620c3c6474015805e094a001cced19d6)))) (q (q (q (ReplayFast.packedGroup 6 0x29423c850312b2187432280a31d12010471f8021058644f2020c6530cae010428c40259a4e07cc37d4021803606d4010861d0c8a006c23c8e3f07de11e4051861d00423e8c322801b014a0f74281849b01a21c3a010c01b1d1211e432d8959004a013401080530a32079400d8e89004a159c026405383ce4bb2026c60b0c8a01343058645013619dc28c82df0b4501367ed8f32804b0fe423c801b0cb6256430580a30c8a295c0d380da80373a24735801b21860ef423c8769211e034401281d508f2006c861804d203e0fcc2018316809b006c86184790ed20ef484780d1004a0134257805b00a6178c02b81f50819015e23c801b009a333484790c3077a1da406880250c3a191496382d11fde2902029c2db03b20daa026c04d0036028c7ec8035032e0a0c786404d809a006c66680a30c8a11e430e860b0caa196c24a89bb00fa0a241ae809f07e612cc1a084df05f23bea026c01b009a182c50e404d803611e430e874f0069006e00d834500a5006e00d834508f218743228057009a045405280a31fb215ac7f7915a80af013423c801b051e0d14056401b809a11e424c80a501460d1400d806d0cae015c053406d8c8a18740d48fd8809b0d1405280a30c8a11e430e80ef2186013403680a9163e0f740128fef1af502a632a80a9074243aa056c657014d02a628c8f3b00f9029605281b701de035c2c040a58c164382035c64500d61964736406b8a060bfc05186450c3a01ac58f8fd90ae611e4175834501a23dfc57d802503223fbc0cb85e30476333c12f813719a1028e05280a3055e038489e40a7850e01b44ec40a590fa028e05182af056200941de83c10c1e035c6bb40a3855e0ab41a2805680db41140e2806c80d734343308a4a80c707bc2f4405f80be1fd4031405f80be076c03584d30c8e25542dd83f10792447c41484050ac609740d1917080d7017c2dc81da80bf018c06c805f00d645540e780a280d712ec09181cd0976048c0e7806a814701a45be406b80d612ec8aa406b91aa3a9202fc06309b64b0460583d3052e11fc23e824900bd018e0358063014621bc14291b1079a191c2de90e7019d01ae437806a80c7028c2dc806b00c6029405384bf0b7e10245e840a78b7e102448840a58b72018c03580a304ea029425f88d2814b16e4031806b014609d445f40a38c8e21bc107406380c612fc09140999ec600ca048c00d0071023e766809f0cfa097c2f5408b9eb600ca040c6570d9a0f2c27c898a806301dc01888d911b600fc2de888680ff1b6c3288fa703ea09ac2da4077806201dc46c407b9d36031413e819f263501e6007864880ef01dc29288870b7a236a03bc8dd11a20d0c2e181b7110d018e480806300d316e402240638b7a16ec445852511e9017e2908342805f00bc56b405da0fa081a02dc01f03ed010602080de80b329bc0dd4051808a0b2402280d5007e25a2027c00f1ed101166c18045243e2c8a022c04506e2012c01d8bae80971a348a04045808a2c8c74f804a808b01141998ad48097175c0228ad5175e188c007864900961ea43d383470eda383c8278117009e1a4c5d08bad0bae35dc0148b9d0a4613642d79076809f011456a804b068e413c08b85d70c46003c32487a90eda0cdc32b8d77009e00a45528ba1173a3ff45c1404580a2011470f85d706a60164591805d0e223d6c0cf805b0e3a1c946558203258a348202dc05d0e223d6c0cf80591646175c1a9862d008a0a6c02d405d8bae0d4c38d805d0d46048a02ec059164639dc02240598bae0d4c316829b1fee011402c805d11fa175c65b8e7f222603145c185030ae6048c2888a67173901662eb82cd062a1ef43e287130e4a1ce45318e0b1eee067c6b1805880bb175c65b85071f062e8448b917d0245016e16781c9061901162eb8baf0c460c543b5800f0c921ea439285f1033e016c5918d830d2a4b141018cab068e011202dc5d7175e188c18a876b001e19243d887390f521c942f8819f069639bc7bb83cf00b3080c1378a41134d01460068a18809f013c0258d82809f175c1a58ad5068e175c156800f0c4619243d887391b060ce4195832d024e13fc1098bad0b762dd40468e33088229ac955808b06f1012e2eb83370cae070c0258ba106420a1c4828d768097141c25d8523196a048a022c2f70679010e2e38788807f06dc67e40398072062c2dc85bb14921494512403d94ba035201ccc9f12b900d623c84fa806705945698039161200cc01a403995a600f410381b7007100f656982e7217a0a9c0758194807325fc2de8b06806b419c46b4033839645f400284b915ed00c62dc88da805f00a45484015805e21bc00a8030805f00d40198015005e22cc43791bc805f22940e5802e806b062c87b83aa806700cc43788aa806728fc00ad17d002900c64538489115100be2df88ac802b0054459402ba4e215f2014c02900561a4c096402b8056107c01782950db500be014812c80571b4c2ff91a2805300a40469090805343f4210841f09ca0cdc27b8f0b1966357c72983e901b5008e09584f9139a41cc3438601050e1cec91e8c510bd5006629282ec802b062c442818b0b7222b404981b7040e228a009c505068a02342fa8d7a8023076c0e8400b86961542002c005138a303c86785bb0a4a2f02004c34d20c500162de8c0e80070264130931e8003) (ReplayFast.packedGroup 6 0x1cc03e8023010201bc6cc813f1a12020a011c01f000e026401187e10a1a45f43ee40238046001c00f80990a1a1a342de864b10a102663f485bd1101021609f808280fb020400386191eaa01f409484e7043618dc31c80f8810704f479f4081800e020470a8007010249d4998408180e201cc6e1868d000e186443385a700e201cc6e080810a7e34c46d940818fc2008e2de8868803f001c3198685003e470401180811cca1dbc07280830b562d6a041c07100e60b6c6dd40818046007c00386330c3201c40398081010639cc04c8653001a0e244338845010a3b3204cc2ff1b75020e0118007003e020443391c10c6600343298619010614ac8e1911b1c7602142b482b68107008c003801f0102219c33c91c10d0a18cc329852f09f2020c9588085011d020e64e861900e201cc30b808305aa36ea041c07300e237141348db70f4a0c7c825858b1b790206342863301c9008e3428633000e039400f8023238202042728476810301bc0398e6520360d9c17f8d90803f001c342863300e201d4039801f01ca36fa00fc007003e008e34286530c3204f409f866a803f1a14319807500de01cc0728d94800f008c00f80070102108a00fc01f0046219c00380818a1e3b2a00fc01f000e143c890876f1dde01f400f876f000e143c011807100ea01bc6c28d871b0202043378021104a2054431884b0692388c40287730e5635fc85f82f50ff10206337808310da1424431401f8a1e001c0118081131638e430c807500de01cc6538d95084604bc7d884e3003e185c04c85330d0a099204cc06f00ea01cc6ca809d08c6117c2c98dad1b460c7c2c28daa8103153c299845b2015001e1a2865723ba001c287808120ba45f429840818cae1b34040807500de008c6d48423026a02cc6c54081800e0c2404040078a1e02a48e180a9014e143c011806f00e6262c04c809b1b32109c011806f000e0d14039922b0552365c0ac8d8906fa14fc28180050f9e031c01c409b864e028c0a740998046143c054898b1c4a01bc05380070cae18641a789bb0852109c04d83ad08ba48ac052878b0596053c056832909fa18d418f8e090132248c49280c7001a197a056c06f00e6366c6cc866f1b2502a6011806f014e001c32b8075015a02bc91580a8816701d40378da70a7e20c42dd8868815f008c0378075084601cc6ca83271b42195c28783450a6636a479f8cb3014a04d46ce8d8b06e620742858820815b108c1a2861900ea01bc342866b026a02a66c580ff0f9a16ec3e940a78cae008c05480a7084502a632b850f00460d14051842723820d3c21483ad0f160aa405381552152140c2a140a782761b32051d22b084d027e43b85b91101020e40d88550696202a011c3450c32028c34285370046028c342800d013e169c04680831d0602a405385bf105d029e0388075014e388a054c5bf1059029e05385bf0fe1029e3b9872b217e16fc40440838046028c342800d013e169c03880750106203442d87f3217e1ca474187711c462102041c0230146027c04692990d0a18cc038807500e6470c1328dbe8047027c0518083011a0d14038807500e6008c8e18dbf046629c2051c09f011a028c05380a9106616e441c40a98b7616fc43840a78d1a0234038807500e605e40408dbf046e3cb2052c83d0b762202051c34523c6027c2d3868d1d060234038807501462054431883d1096388c3b985bf0e5621dc85f81790ff1028e1a291e3013e169c3468e83011a028c052882f0b76217a052c68d00e201d477e850b0ee61dc439587c3014a201c85f89150fde3e643fe40a580e201d477e87710f861dcc395850b00e63c6465b8e9f0ff5028e038807500e6208442c8033000a449c78c409f8d1a04fc1a2861900da19aa04dc4991ade11f421440999b1e36bc2c58da480fb2914097406d9da2169a035c4ff0d1e20d2031c7d900b718b490c405390de014a02bc5bd10fd014e7bf806d0faa015c409805306b60e3a029c07500e2016c0298f7f10c2018c4248e230ee21f0c441806d0faa015c409806b10a603b44018791068e05d4145812c80d7014c7bf8063096a212202bc07500e2016c7bf886100c6212471187730e5642fc02b40639efe018c02d80531efe01b43ea83030fee2184038807500d501b6029805b1efe21840388075001a1fdc26188490d16220c035cefd0ee61cac85f811d1025018e345888280b73dfc32a84f910fe16e4114887480af00343fb40539efe21aa026c0151ec600c2020c0990071009632b85d080433a24281857300363b7a00ec021003a009201acf91048500861a2801d064245f401090c3079a0034744801b08f2435c73580c50076294c5b38947156e31740ee8c70804345f46668255003600ea00ece890036180c23c860f0c163b7c52b401b803600740d38034803b3a2400d801d0042009634a8e828043196417b859f2642146200ec02100360294051864508f21874020801d03de009416186590c821c145f940258082006c03581ef009a195c32c8025001e179c2f291b6809b140c32280a3014a006c242861d206a481c6bb401d8082008400d80a50146191423c861d003a3d4c161401d8082140c0108e8900360294051864508f2187458884991f8a48ac0a0848503de007477083a90099007681a83af037a0072026c1f3060a178403140418036)) (q (ReplayFast.packedGroup 6 0x17f42fc802d0006168c1fa817a805b02ac2fc80830c3202cc2a681e90a7207d40f7802d016a029c0338c7d0b12161c0578294814f33542c4858719b6029c67240679e4a1adc3b18066816b33d42c485871a823554053c26108c21782033c06708d900b60538c93005a0a54221810f1aa102ce028805e813b0a4404e803b00c23b1a04ec6190c360a1c60840038bfa17e404e8002815f32242308c96814f338c0f78d2480a30a4c98740458a1602d200dc0450e5a006a022c0a7008a01442dc8bb280a302cc90f801b010e011402880698b72149a028c0b700a202cc00d8087087e01142e285b914fe02bc592405180a22eec0538068816f3a7c00d40b588ea3fca059c01b010e360a057c34d1f5a1efc056c71f1001029e043801a80a33f0c00dc86f0036029c1668050814f06fc053401b814e146c2dc8ba5003613045c3401b837e006c25d812281532da40b3834b0829029e3978bb91ace26b2028c36500a102960518fc31831028e1b281be813f489c13b409590de025204dc3451821025631e805f0c6618f404a8cc70b72004204ac63d0c662554107863b0c7a1d44302857b190e39f2043d14f0d1a3cb40f78e2c80d7012490f8c7b050e06dc0358f6b07b2035201fc08700924a64437803f0a6a027410e8c7a807f00fc0db8049012a487c63d82871ed60f640108450812b06dc1a28049253231ec14389d9012a3f44865408780d60126043809b0c364a641568657042e158c19b90e7050e06dc121804901de127204dcce12532487c873828721c206dc2b183370476090c108804906da46ea043d0e10136158c94c80870f6d026e8a08ce101360cdc330868d132e487c154886f165206dc07482d9041d026e19b86130ac2338419a40998b8e002a045c08b0071010e3148042805f00a401783cb206a10748049176812f195427c8235068a197406640819cd60202047c097174630dc292808f13ad025e5e785bb187d023e2de8c3e810b46340428b4510de2c9c02b90de810b43745a08b43007e2632041c7510d0e023a040c89b01021a1c45b8083217a0f3416c85db1769020e87b8296810318cc345863f007618148c0916480f321bc02f889b0106020403c8625001e3da404b8c61098e021204bc00f1136020404181e100363da41318ada810b252c6058bb68107020400d800f00f218947b48083135e0902041c6ab008902060078f6901da06b2003c007191501f6003919a80eb001c04b4017800e005a039c00703a501c60038f0680df26444ab89de80db3f0c029406b98f609fc0cd406397aa16ec624405b8b7e2cba02bc1b700b9014e02b8c57173e016c0e58c4d0dea014a02dc86f00ae315c6048c4700b624dc28e84b51855016e02b8c57181212e48be8c2a80af015c4f285bd18a9015e1398c4d0a4a09cc1768c4c80a716fc5ed404f98e22b6462e402b809e25342dc85bb0056251a027c225113900ae2928912800f00ac003804f0b7e20e2027c5b90055001e01585b9000d00ae02b802b000f01c4039805b1102014c00383710076013c3d487251e3220443b6807510de00a485b886880af001c0298371007600ac038807300b6220402787a90e4a3c6440882ad0eda21c430d806100ea0d0c43788691dfa217c0958d6b0cba4a746e582dd035d00ae02d800700a60dc401d80570f1a1eac027807910ee189418f802b223e20aa02bc05b00c60c7c03580570057001c02983710076190c030807500de01cc30d856120fa077c0368657055a00ac27e8df51b5608dc71e406d800e0184029837100ea01cc7798df506d60372015c6550ac200ac810907d0c36001c02983710076190c030807500e60ab43648b1f19620d8456b818d1be901ae003805306e200ec02d8063063e191c03585550bde17cc03c87a90e4a1db4090805300e201d4039887718022034014885b1c46137442090ed109901ae003805306e200ec02d8063063e01d403985b70b7a171403588770fc601b43d4804e80db01b4029807100ea01cc392876d1e32203419b802910b6388c77e884106422192035c00700a60dc41ca406380ea01cc87d88770b7a16ec3f485251079016e003805306e200ec360805e80a73abc02940578b7620ca029c86f1042001c02987cb0982017c744881880a7131c00340259d2e3dda011c0291379001e003887f000e009401187e6804b001c02b40238b7221d429285bb1075001e029806b000d007e0638004800f001c096801f00460bfc038807500de34746cf80851b91007e011801f000e01c403a806f004a0da402d8063102a1fec1a68dcd1b4204f409f868d1dba47745f24063803e008c02d8369004a01c403a806f00c620141a48dcd1b4204f409f868d1dba027a031c01f0046016c1b4802500e201d4037834b1b9a02146d0405b80e201d4403882510421ff41a98f4b0e521cac3b887c51dfa3a5448b881d0a0e490440d402380e2008c283807d1d3e016c40387fd1e963dcc48a405b801a3a7c03e80230a0e01c403980630fda016c3f54063800e008c283807d1d3e018c00f8369213601c404080330ff60d348098dc702d20c443e3408180e201cc90c91010c5218b40cf81a1063e41f43ff406380e201cc03187da80fb007c011909b10da3a7c40a88250b4e1864038806f06d220141a48d810d1a34c46da81690fae01c41888dc68047) (ReplayFast.packedGroup 6 0x1644a3402580023174054812d004a0ddc39a873322a61db47078029247219d4009841109a900960368c5d02d2251c179816700020dc48a98025173501b655b808d00da2c3a046c00d00023174529808d0a161e448328ff10f7a1f140cf822d0e4a07ec4f8408d80020dc40098a3b09f2120428384eb004a454a036cab7000231740548e950f7e1c7c006880114a500d60008c5d18763d7c3e28739006a3a4c4a3403598ba000461d8f5f0f8a1ce43de87250e260bcc529837506ee059c01a8b0f135632ac7ad80a70442004c4f8834500d900d662e800118763d7c3e2873906ee059c19c8035002601b661d8e91022e331c2818e8a806b19b4095848d198d00060068c1106e219b40d9834d156e0ab432b9153000248e2012cc5d16ce294c2828117004a2c3c19c812b024e02a400980ab06ea09bc03689f1011a357c2208035255610f2055c7350e661db470784d680db087c608402596ce00942ef85cb045a27c2027cc5d0a06013c23d8f2b188a27ac17580c514a601b43888f63161e0ce40958f111ca2116c3ce83a105660704162832f1cc63eda036c9eb14a63ce40368c3b23f2446428f8b0f022e42cc4d58b6680db383c7958ad90c5601b419c833f027206cc21d40a98a72141c2868cd7196a30ea012c0251355029e58787131ec613e4062811704ee3042050c00d14a502761ea923280fb2f0c043807d013a2e0406a8b4c813b028c5a8407d97862d4402b898f0b7a2d3a03dc647007b020401e402f9f4e023a000c001005d01be00086f680db00041134067800214da031c0010371016e000909680ab00049424053800243fa028c767006500c60008362805b000434b40138036004c8be801300fe004c7bf802d16922d4c01884bd11cd00b6028802d002600340438a4280a30144025801280a300b42e0800d12b500b60168031a0ce004a016c0530b8200c402a853900b6004c0168299069a01f40ee92610a0603142b98050805b00b4031405580aa00b4031806d0a06015402d801305320d34033868f015e0bbc73f80c50fa20142033c067002501b602a802d002601bc043809d00da300a037c02d00b601f4553406d80261a3c27f803100b602bc8894063813a004a02ac5c100a7018c0098e9f00aa014c613805b0cda00c41b88aa707ae0a64318871d0e3e1c4c39b8e7f01fe0dda029c05b00aa0dc4036834500a600c40b4802d00de140c25e8a9d18520a641a681dd0e2a03140cf85bf179202342b78d5e80df016c03e8a93096a2a72036c05500b60dc400989df00de018c36390131d3e25ba031d17d00250156009805500c63ea44e8406380b60154016896f069a0a64009868f09fe0bba02ac0530002004c34784ff00b60ae402a8063207616e403d40638632015602d805500c500c6009806d0142224c0098935014e06849108fcb0061029e0558012814302b44848525126616e449a407d869a01f405380a10e6a1ef41bb853d196d02861a6871322e639fc05480c502ce02841ba822d11263e5448480ad8b7624d2054c34d01420dda053c34d1d260286056873680fb0d3442b8005126212e488980c70e221c4c0508e0f0e6a44dc65b837704ae057c22b807c80cf021c621405b80da004a02ac34500261a3c27f85d500ce2bf2029c087002500b674f8013802602d4051805280273abc05a803b00aa16f402a805b0152029c0098afd0a4a00b2009c0a700b602d403c87a90e2602cc7ad8f63033e031413e8343002502ce053800d00b601545218525234902a6000805b00aa0c5432b82ad250a16e40169239001a00ba053c5b900a9016e000805b253a25f202dceaf132202d40078b6900f21ec439c8f770fbe1e9c707906f02be002c12680550b9201c202ac0a700b602d403c87b10e721e9c70787af0f0a1ea43928713001e0b343118eaf16b22c044f08b691eee002c837815f04e2115c0068055031608847ad40a78002016c94e40899eb60a6c053405b816e312402d8503016e3abc8d9800d00e62d6403dc345160217540c54073800202341bf800d0cae4a14156802f240e02241e080b280b7000402d9327212e02dc05a80790f521d943898783001e01cc624800d01520ab40c5802f180a17ec03d40a9816a00cc2608aea80e702dc888405b816e016c00680b880ab0d2c600831d0be60a8c150811f0dc61b843bc807300ea173c02a858c80b70d1405a80790f521c4c7ad8f63033e031413e8eaf016a02a402d8b54815301e43d487250e26003c311834b015219841df40b9816e02d40078eaf1486282c2f68a22816f006405a4013816a01846248f691c9217c43d480c5033e1c94009919e816b02d45ec85bb18a502d61898c4b0a4a1e5a059c001197e023494286570a0a0f7c8d780e3005e10f2057c34d0e221c4c7078735196e2b7c1bb40ab810e24ca053c7b10e721ea43928f7714be300204ec0871551019e00085d280a3021c614402d8b7626cc56e804917a9000e14c834d0c4e13a429e820880034c5c00d809d0002014400186650cce4b440a940038cca199c30e861f25a20aaa000c5fd0bf2000c14a80010b060fd468b85a30b3a078c0f5845d19b2320c71a8d1a800302ac001809d0c323494030829508861534016800103c607ac66c8c830522060468f853919d23c92016c5890b0e345c2308d28800702741c3854503d2))) (q (q (ReplayFast.packedGroup 6 0xc41a580130a0601b423a84ff00ba01e4029807480af16ec00140498032003c024921c80ab003400040538126005a028c0c5000f001c0288496802713e4009405189ea004a023c08700d501162ee8120807b17742ec4027814a306a000c0030b7a16ec2dc802700ce1494000403b8b7a000a014c5dd01a90096028803880330124005c00b00050046001803d001716e40004003800600f40084003801600940238061000600a402280110a02018c037801900b6038c02c80730316067c7f8805480070114005801900b6009401d834b0005011e2df8000808b004401e800e8023002c00c805b004a00440098045001e005c27b802900760d2c06a81210bb220a42158075088215940cf80470c52304c88785070cea1ef43898f5b0a4d011600880130032016c005802509f20d1404b8071005200ec2ea85268023002c01284d110de01bc029805708ea006402d8045001e01c42618011005648e4208901901da1dc48858054808b0114005886f00a6015c03584c301aa0e4401540798c522f5c66f87bc808b002c012886f00a6015c00c805b002e00340c5812d01aa048401d882900ea0d2c14d85550c520112001c5df0a4d0006001800080ef000c8c1402b800600aa03ac0030a9901c6001915280df000c884406d80062f1a034c0031519019e0018a2880c3000c5f6405f80062ce202ec00317c5016e0018b6c80af000c610405580062aea029c00318c5013e001899a809b000c5f8403b80062c52018c00315c900b60018984804f000c4b14025800631d200cd21f00063044001800b0d2a03546279164802f000c8b2400f80063042005c6870016020404a91910105002e001800b000217044fc8dd922a5002e0378ce1025900268878012800f11ec00940038036000c003801d00bd001e00389750005001e03d8003800600640054003804a000c20591ab0015000e005801900a6006c005921f001646ac0058057004a2d0400180ed09a5000e00280250016015c54b80070146009400580571836000c0e4834d0c46191c94d819f001e34143be8008801f001c05180250016015c60d8003253606140cf81c9069a188c10f86470a7a1c248328c910011002e0df800b01da017a005c0790f521c4c005819f001e001c7ad886f0c8e131409680768017002c02e801a801f028c007918f139d003e03c8007001e16f4757808500624874578400fa39e21bc00580a30c8e272c7578085025a04844bd80991391002e8c3800b0076002c00b8291004e3d5c016400b802e06ac00b804d0016210c027400b809a005c02a8025001626042e1884315c1002e0268007002e028c0058843053d002e03c87a90e263d6c3d88739001e3ddc00585b11cdd013601280a300aa001c02680c700f21ec439c87a90e26225c4a488d9123e3d6c1168f7680ab015400b404d898a01e43d48713002e003402980550099014e3fa8017804a005c25b84c5098230b40768938802f009402984c1155a005c5ae4053804a131426091e91271013e01288fe80631ea43898088800f21bc006800723d2106a003c00d0072131c00a84bb098200340038a2a804b16fc02d802500a6013c01883450042034c90f806116762cb459a8f690f4e383c0338321166214343388b3680cf195459b80130a2219c202dc0311cd6014a012c053006239ac0278a4706e200ec02d80611ed21ec439c87a71c1e013c02980310042087c2dc883717a22b8c8378f7700161454289802480b7014c0188657066e0c8402980310042013c2dc8bd109762f82029c1bf001a014c02d819f0b72062c00780790f5241ac24785a480b716e4027914280a7006c01880532356013c2df820c80b335ec1098cbf07820272029c2870401013e03481bf00f21ea43c1800f0062013c13e819f197e0ecc2bb404f806201a40df80790f52031412785a480633abc0184035a13e004a018d21d0ada00c438981bf00f2028c2e0800d0b2e16e44af89fb0112260a018c7a900f206fa012c24d00e1008e1668205038d005e1668371007500261b882cd1836002413783d8800f03b401d400180023abc5b340018142008c00b8c710002015401240019822008c32b801718e2001c02d8000800f005c6388c3b0c56001c08886750f7a1f14389876d0e720ddc1ba816704de0afc1784023802e001c1b88c71161e06cc14d80231876044431586a10cea09bc3de87130e4a3d6c600819f0406088452089f08047005c4378c7100b2477a00bd15300a631b46ec8a50800f3044003803116ce19541a280670d0e31c402d8058800f001c63886870136019a003cc3b006a001c0118b0e800f18ac0188b67001a294c18a834b0536001c33a87bd0f8a1c9439c831b06ee059c0534007801a294c14d803116ce0d2c31584f909a221cc2838515000e1c4c39282bd0576300418d80b1006e061c08b811f09d61b7c23880170f42157c63640078a2a144c0188b67069614e4315800d14a621cc39a87bd06ee0dd4339824d000e01d407d86e100da1d9c063804f183101b60b38507221e0034529803116ce0d2c18a84f909a2045c948909f05f6267c1a28192806b30ec0188b67001a294c62e8001006a3d7c2868ab70f7a0a6480987130e4a059c73f80c520be2c3c053831a809f14e4027402389e6018c0114059a2a600840128b0f00da00042ef8a5305e6) (ReplayFast.packedGroup 5 0x12d400f8003004a1c4401f9175235600f200fc03100021774014801f1281001600380310002008c2ee8029002a009c490801f0009009e0038021008d0096015878f23fd005e01880010bba00a4497804900560b940d0805a8013008c018800b002e00a400a8001000e0a642ee800912322524021805f124e12d41fb89390e660192004c0070012008401384b91879008e0088007002e002c54b8029118a00c400084b9154100860158d64802b006c00c801d000e00a400a80390042130c51540218052005425e8038803b0134000801e801f39fc3888e0f005644da004c007008e12e40244007800e00c406140078bba005c00e800f001214e401083d1198a001a010c009008a374c00d82fd00450026004805d003a351a004c01d001e00246a3800b21e5002600e8d470122351c019804509160ae4802802d006a009402781190236008428880091baa38043de87130116010401b80ff250e113a027cdcf244a144425287271cd22aca012c5031a8e00c408b8025018a015c24b40359a8e00d40038117018a0092016c00f07a2141c15c80210c5619d43de871300a20102011ca5d004616fc02c40259ba60092015c5c500a9007600e8503092e181c029401d803a140c0a1802a803b1964301804e802300b400e80110ada25c202dc03122822242011c02300b62a3a011ceaf0045017e75781d680bb3abc170405b9d5e0812000c64b00010166757896680af35140004055a2da0002029ce9d0001013e7368000809b1a3c000404b9d5e2d7a024ceaf00f9011e7578084808b3abc1b440439d5e23aa01fceaf11d100f67578888805f00047d4802e80771cb400040318d1a0002016cac5000100ae79f80008053419c00040218002021c62f85c1009627b200fc07f0001007617f8000803345f400040179d3e0002009c01f0071001625e84b90009004602580008017021c000c0110001002631586750a0e144401a400388e618ac2fb40018006005c001800100e200fc0048b290051000690f80030032000402b80308003000c2ee800100ae0132000c00300160004166804700e1002e001805700d90006001800100ae21bc02e40018016000402b806905e6130c015400b801601c4009834b00ae017a009c4c3005611d403c807520fa158481081df033e0ecc00980290b96124437e8117018a027a005c05700d1000e0058003007a11ac2bd400380aa008400e80030a4a177403b40218a4a00ec027401d8a4a012401d802c800700f402280030b0201d40cf8042801f45f400e8021001d007600e917d005100768be82fd003a005a009c5dd00ae141402f804d001a000403880490a0a)) (q (ReplayFast.packedGroup 2 0xec0024009857200042dc803b0011001e005804b18b20054003800e802300a449d400f801e0042009c00d0001001e00380128013001c60e4005800e3052001c007183d000600d80070012008c2ee8031002a00040018049002e00845ff84c3186a46ac16340038012155c00a8023053200a400284b908e6) (q (ReplayFast.packedGroup 1 0x3400d801d0002177400180070021000e000800318c200bc25c87f51295000600084b500760064009808e8003000400680148003002c15c80010012) (ReplayFast.packedGroup 0 0x3b0026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29444 : (runProg 6 (evenMask 217) (s29444,get4 s29444 0) p29444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h36 h44 h46 h54 h64 h69 h75 h78 h79 h84 h104 h108 h116 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s29444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5327,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1817 u67 67),Z5761,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u121 Z2953 121),(R Z7788 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4719 u117 117),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u120 Z1217 120),(R Z5452 u36 36),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2121 121),Z5984,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3261⟩,⟨⟨(R u44 Z561 44),(R (R Z4845 u36 36) u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u84 Z1431 84),(R Z5562 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2391 126),Z6460,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3519⟩,⟨⟨(R Z809 u79 79),Z5229,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1640,(R Z5665 u36 36),Z1640,Z1640⟩,⟨(R (R Z2612 u116 116) u118 118),Z6923,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1077,Z5364,Z1077,Z1077⟩,⟨Z1902,(R Z5784 u117 117),Z1902,Z1902⟩,Z3018⟩,⟨⟨(R u71 Z361 71),Z4786,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1253 57),Z5475,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u44 Z2191 44),Z6052,(R u44 Z2191 44),(R u44 Z2191 44)⟩,Z3322⟩,⟨⟨(R Z623 u14 14),Z4867,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1475,(R Z5591 u36 36),Z1475,Z1475⟩,⟨Z2429,(R (R Z6552 u28 28) u104 104),Z2429,Z2429⟩,Z3579⟩,⟨⟨Z882,(R Z5248 u36 36),Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z5687 u36 36),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z7003,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4567,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u118 118),Z5390,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5812 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u65 Z430 65),Z4804,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1328,Z5510,Z1328,Z1328⟩,⟨(R u44 Z2254 44),Z6272,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3378⟩,⟨⟨(R u78 Z689 78),Z4888,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u126 Z1544 126),Z5611,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2472 44),(R Z6634 u104 104),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3635⟩,⟨⟨Z908,Z5268,Z908,Z908⟩,⟨Z1743,Z5710,Z1743,Z1743⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7338 u104 104),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3884⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4643,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1165 71),Z5424,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),Z5846,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u78 Z484 78),(R Z4826 u36 36),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u75 Z1377 75),Z5536,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2332,Z6392,Z2332,Z2332⟩,Z3446⟩,⟨⟨(R u7 Z719 7),(R Z5204 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1592,(R Z5634 u117 117),Z1592,Z1592⟩,⟨(R u121 Z2535 121),Z6886,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3694⟩,⟨⟨(R Z969 u67 67),(R Z5288 u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1763,(R Z5734 u117 117),Z1763,Z1763⟩,⟨(R Z2877 u117 117),(R Z7588 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4379,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,Z5343,Z1044,Z1044⟩,⟨(R (R Z1867 u104 104) u116 116),Z5767,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u78 Z291 78),Z4771,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1222,Z5458,Z1222,Z1222⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u75 Z575 75),Z4851,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨Z1436,Z5570,Z1436,Z1436⟩,⟨Z2402,Z6484,Z2402,Z2402⟩,Z3546⟩,⟨⟨(R u1 Z823 1),(R Z5235 u36 36),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1652,(R Z5670 u36 36),Z1652,Z1652⟩,⟨Z2623,Z6934,Z2623,Z2623⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4495 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 Z1083 54),Z5371,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5790,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z366 71),Z4790,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5482,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,(R Z6084 u104 104),Z2226,Z2226⟩,Z3339⟩,⟨⟨(R u78 Z632 78),Z4871,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1490,(R Z5597 u36 36),Z1490,Z1490⟩,⟨Z2435,(R Z6566 u28 28),Z2435,Z2435⟩,Z3595⟩,⟨⟨(R u84 Z892 84),(R Z5253 u36 36),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),(R Z5692 u36 36),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z7024,Z2668,Z2668⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4583,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5397,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),(R Z5824 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R Z462 u14 14),Z4811,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1339,Z5515,Z1339,Z1339⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6292,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,Z3385⟩,⟨⟨(R u78 Z693 78),Z4893,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1554,Z5617,Z1554,Z1554⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6656 u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3644⟩,⟨⟨Z917,Z5272,Z917,Z917⟩,⟨Z1750,Z5717,Z1750,Z1750⟩,⟨Z2839,(R Z7356 u28 28),Z2839,Z2839⟩,Z3997⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4659 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u71 Z1172 71),Z5432,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z5855,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u75 Z522 75),Z4831,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u75 Z1386 75),Z5542,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2342,Z6404,Z2342,Z2342⟩,Z3471⟩,⟨⟨Z777,(R Z5210 u36 36),Z777,Z777⟩,⟨(R Z1602 u79 79),Z5642,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R u84 Z1001 84),(R Z5294 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1789 u36 36),Z5742,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R (R Z7592 u28 28) u104 104),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4407 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,(R Z5352 u36 36),Z1051,Z1051⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z314 7),Z4775,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5464,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6020,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3303 126)⟩,⟨⟨Z583,(R Z4855 u117 117),Z583,Z583⟩,⟨(R u84 Z1440 84),Z5576,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2413,Z6524,Z2413,Z2413⟩,Z3563⟩,⟨⟨(R u65 Z847 65),Z5239,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,(R Z5674 u36 36),Z1656,Z1656⟩,⟨Z2652,(R Z6972 u28 28),Z2652,Z2652⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4527,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1103,(R Z5378 u117 117),Z1103,Z1103⟩,⟨Z1928,(R Z5798 u117 117),Z1928,Z1928⟩,(R u57 Z3034 57)⟩,⟨⟨(R u1 Z392 1),(R Z4795 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u75 Z2234 75),(R Z6152 u104 104),(R u75 Z2234 75),(R u75 Z2234 75)⟩,Z3353⟩,⟨⟨(R u78 Z679 78),Z4876,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1499,Z5601,Z1499,Z1499⟩,⟨(R Z2450 u79 79),Z6592,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3613⟩,⟨⟨Z899,Z5258,Z899,Z899⟩,⟨Z1706,(R Z5697 u36 36),Z1706,Z1706⟩,⟨(R u54 Z2723 54),(R Z7097 u28 28),(R u54 Z2723 54),(R u54 Z2723 54)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4607 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5404 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5831,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u78 Z473 78),Z4815,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1364 u11 11) u28 28),(R Z5524 u36 36),(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2295,Z6324,Z2295,Z2295⟩,Z3412⟩,⟨⟨(R u78 Z700 78),Z4903,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1563,Z5623,Z1563,Z1563⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R Z6682 u104 104) u116 116),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3651⟩,⟨⟨(R Z942 u20 20),Z5277,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1754,(R Z5721 u117 117),Z1754,Z1754⟩,⟨(R Z2849 u56 56),(R Z7413 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z4031⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4679 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1184,Z5437,Z1184,Z1184⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),Z4836,(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R u84 Z1422 84),(R Z5547 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2347,Z6424,Z2347,Z2347⟩,Z3491⟩,⟨⟨(R Z783 u8 8),Z5216,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨Z1606,(R Z5653 u36 36),Z1606,Z1606⟩,⟨(R u54 Z2572 54),Z6894,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3739⟩,⟨⟨(R u84 Z1008 84),Z5301,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1794,Z5752,Z1794,Z1794⟩,⟨(R u57 Z2940 57),(R Z7633 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4431,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5357 u36 36),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1894,Z5777,Z1894,Z1894⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z321 71),Z4779,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1239 57),(R Z5469 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2186 u108 108),Z6030,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3317⟩,⟨⟨Z615,Z4862,Z615,Z615⟩,⟨(R (R Z1469 u30 30) u61 61),Z5586,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2425,(R Z6544 u28 28),Z2425,Z2425⟩,Z3570⟩,⟨⟨(R u65 Z854 65),(R Z5243 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R Z5679 u36 36),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6979,Z2658,Z2658⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4539 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,Z5384,Z1119,Z1119⟩,⟨Z1957,(R Z5803 u117 117),Z1957,Z1957⟩,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z422 65),Z4800,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5498,Z1288,Z1288⟩,⟨(R u44 Z2246 44),(R Z6256 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3372⟩,⟨⟨(R u78 Z684 78),Z4883,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5606,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2454,(R Z6612 u104 104),Z2454,Z2454⟩,Z3619⟩,⟨⟨(R u84 Z904 84),Z5263,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1738 u36 36),(R (R Z5703 u36 36) u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7322 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4623,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u7 Z1149 7),(R Z5419 u36 36),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z5838,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u78 Z479 78),Z4820,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1372,(R Z5531 u36 36),Z1372,Z1372⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6362 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3420⟩,⟨⟨(R u78 Z704 78),Z5198,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1580,(R Z5628 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2512 57),Z6708,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u84 Z948 84),(R Z5281 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1758,Z5730,Z1758,Z1758⟩,⟨(R u120 Z2858 120),(R Z7502 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4195⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4695 u117 117),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R (R Z1208 u8 8) u20 20) u56 56),(R Z5445 u36 36),(R (R (R Z1208 u8 8) u20 20) u56 56),(R (R (R Z1208 u8 8) u20 20) u56 56)⟩,⟨(R u121 Z2112 121),Z5968,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3257⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z4840 u36 36),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1426,Z5553,Z1426,Z1426⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6440,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3503⟩,⟨⟨(R u78 Z798 78),Z5222,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5661 u36 36),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R Z6899 u116 116),Z2596,Z2596⟩,Z3754⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5308 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1805,Z5756,Z1805,Z1805⟩,⟨(R u121 Z2949 121),(R Z7738 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4363,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5328 u36 36),Z1023,Z1023⟩,⟨Z1848,Z5762,Z1848,Z1848⟩,⟨(R u121 Z2954 121),Z7795,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u78 Z287 78),Z4731,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1219 84),(R Z5453 u36 36),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2123 121),(R Z5990 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3263⟩,⟨⟨(R u44 Z564 44),(R Z4847 u36 36),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1432,Z5565,Z1432,Z1432⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6468,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3521⟩,⟨⟨Z811,(R Z5231 u117 117),Z811,Z811⟩,⟨Z1642,(R Z5666 u36 36),Z1642,Z1642⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4451,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1079,Z5365,Z1079,Z1079⟩,⟨(R Z1919 u69 69),(R Z5785 u117 117),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z362 71),(R Z4787 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1254 57),(R Z5477 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u44 Z2194 44),Z6068,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3326⟩,⟨⟨(R Z624 u14 14),Z4868,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1484,(R Z5592 u36 36),Z1484,Z1484⟩,⟨Z2430,(R Z6560 u28 28),Z2430,Z2430⟩,Z3589⟩,⟨⟨(R Z887 u20 20),(R Z5249 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5688 u36 36),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z7016,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4571,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u118 118),Z5391,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z431 65),Z4806,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1336,Z5511,Z1336,Z1336⟩,⟨(R u44 Z2255 44),(R Z6276 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3380⟩,⟨⟨(R u78 Z690 78),Z4889,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5613 u117 117),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6636 u104 104),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3637⟩,⟨⟨Z909,Z5269,Z909,Z909⟩,⟨Z1744,Z5711,Z1744,Z1744⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7340,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3885⟩⟩,⟨⟨⟨Z182,Z4647,Z182,Z182⟩,⟨(R u71 Z1167 71),Z5425,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R Z5848 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u78 Z485 78),Z4828,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u75 Z1379 75),(R Z5538 u117 117),(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨Z2334,(R Z6394 u116 116),Z2334,Z2334⟩,Z3447⟩,⟨⟨(R u7 Z720 7),Z5206,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1594,Z5637,Z1594,Z1594⟩,⟨(R u121 Z2541 121),Z6887,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3696⟩,⟨⟨(R u84 Z997 84),Z5290,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R u120 Z2913 120),(R Z7589 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4387,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1046,Z5344,Z1046,Z1046⟩,⟨(R (R Z1868 u108 108) u116 116),Z5768,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u121 Z2958 121)⟩,⟨⟨Z292,(R Z4772 u36 36),Z292,Z292⟩,⟨(R u120 Z1223 120),(R Z5460 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2136,Z6004,Z2136,Z2136⟩,(R u126 Z3294 126)⟩,⟨⟨(R u75 Z577 75),Z4852,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u84 Z1437 84),Z5571,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2404,Z6492,Z2404,Z2404⟩,Z3547⟩,⟨⟨(R u65 Z840 65),Z5236,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1653,(R Z5671 u36 36),Z1653,Z1653⟩,⟨Z2632,Z6940,Z2632,Z2632⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4511 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z5373,Z1088,Z1088⟩,⟨(R (R Z1923 u69 69) u117 117),Z5795,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z368 71),Z4792,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1271 121),Z5487,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u75 Z2228 75),Z6092,(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3341⟩,⟨⟨(R u78 Z635 78),(R Z4872 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1495,Z5598,Z1495,Z1495⟩,⟨Z2439,Z6576,Z2439,Z2439⟩,Z3596⟩,⟨⟨(R u84 Z894 84),(R (R Z5254 u36 36) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R Z5693 u36 36),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z7025 u116 116),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4587,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),(R Z5399 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5826,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u78 Z467 78),Z4812,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1340,Z5519,Z1340,Z1340⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6300,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3386⟩,⟨⟨(R u78 Z695 78),Z4897,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1557,Z5618,Z1557,Z1557⟩,⟨(R (R Z2502 u104 104) u108 108),Z6664,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3645⟩,⟨⟨(R Z938 u20 20),(R Z5273 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1751,Z5718,Z1751,Z1751⟩,⟨Z2842,(R (R Z7360 u28 28) u116 116),Z2842,Z2842⟩,Z3999⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4667,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1174 71),Z5433,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5856,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨(R u75 Z523 75),Z4832,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u75 Z1387 75),Z5543,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨Z2344,(R Z6410 u28 28),Z2344,Z2344⟩,Z3472⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z5211,(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨(R Z1603 u79 79),(R Z5643 u117 117),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R Z2556 u117 117),(R Z6891 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3729⟩,⟨⟨(R u84 Z1002 84),Z5296,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1790 u36 36),Z5745,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z7594 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,(R Z5353 u36 36),Z1054,Z1054⟩,⟨Z1879,Z5773,Z1879,Z1879⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z315 7),Z4776,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5465,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z2171,(R Z6022 u116 116),Z2171,Z2171⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨Z589,Z4857,Z589,Z589⟩,⟨Z1443,Z5580,Z1443,Z1443⟩,⟨Z2418,(R Z6534 u28 28),Z2418,Z2418⟩,Z3564⟩,⟨⟨(R u65 Z849 65),Z5240,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1657,(R Z5675 u36 36),Z1657,Z1657⟩,⟨Z2655,Z6973,Z2655,Z2655⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4531,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨Z1931,Z5800,Z1931,Z1931⟩,(R u121 Z3045 121)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4797,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u121 Z1279 121),Z5493,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2236 u108 108),Z6168,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3355⟩,⟨⟨(R u78 Z680 78),Z4877,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 Z1530 126),Z5602,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2451 u79 79),(R Z6596 u116 116),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3614⟩,⟨⟨(R u84 Z901 84),Z5260,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R (R Z5698 u36 36) u117 117),Z1712,Z1712⟩,⟨(R u54 Z2729 54),Z7295,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4615,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),Z5406,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),(R Z5833 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z476,Z4816,Z476,Z476⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5525 u36 36),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨Z2310,Z6340,Z2310,Z2310⟩,Z3413⟩,⟨⟨(R u78 Z701 78),Z5193,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1566,Z5625,Z1566,Z1566⟩,⟨(R (R Z2506 u104 104) u108 108),(R (R Z6684 u104 104) u116 116),(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3663⟩,⟨⟨Z943,Z5278,Z943,Z943⟩,⟨Z1755,Z5725,Z1755,Z1755⟩,⟨(R Z2850 u56 56),(R Z7456 u104 104),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4685,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5441,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R u57 Z2086 57),(R Z5864 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z4837,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨Z1423,Z5550,Z1423,Z1423⟩,⟨(R u126 Z2377 126),Z6428,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3498⟩,⟨⟨(R u78 Z795 78),Z5217,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1614,(R Z5654 u36 36),Z1614,Z1614⟩,⟨(R u54 Z2573 54),Z6895,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3741⟩,⟨⟨(R u84 Z1010 84),Z5302,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1796,Z5753,Z1796,Z1796⟩,⟨(R u57 Z2946 57),(R Z7643 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4435,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5361 u36 36),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1897,Z5778,Z1897,Z1897⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z322 71),(R Z4780 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),Z5471,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2187,Z6032,Z2187,Z2187⟩,Z3318⟩,⟨⟨Z618,Z4863,Z618,Z618⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5588 u36 36),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2426,(R Z6546 u28 28),Z2426,Z2426⟩,Z3572⟩,⟨⟨(R u65 Z856 65),Z5245,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5680 u36 36),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6981,Z2659,Z2659⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),(R Z5386 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5805,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4801 u36 36),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5504 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2248 44),Z6260,(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3373⟩,⟨⟨(R u78 Z685 78),Z4884,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u126 Z1539 126),Z5607,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2459 44),Z6620,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3620⟩,⟨⟨(R u84 Z905 84),(R Z5264 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1739,(R (R Z5704 u36 36) u117 117),Z1739,Z1739⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7333 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4627,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u71 Z1158 71),Z5420,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z5839 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3198 126)⟩,⟨⟨Z480,(R Z4822 u117 117),Z480,Z480⟩,⟨(R u75 Z1373 75),Z5532,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6374,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3441⟩,⟨⟨(R u7 Z707 7),Z5200,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1583,Z5631,Z1583,Z1583⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨(R u84 Z950 84),Z5283,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1760,Z5731,Z1760,Z1760⟩,⟨(R u120 Z2859 120),(R Z7522 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4199⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4703,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u84 Z1209 84),(R Z5447 u36 36),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),Z5976,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3258⟩,⟨⟨Z546,(R Z4842 u36 36),Z546,Z546⟩,⟨Z1427,Z5559,Z1427,Z1427⟩,⟨(R u126 Z2386 126),Z6448,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3505⟩,⟨⟨(R u78 Z799 78),Z5225,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1635,(R Z5662 u36 36),Z1635,Z1635⟩,⟨(R (R Z2607 u116 116) u118 118),Z6900,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3756⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z5309 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1808,(R Z5757 u117 117),Z1808,Z1808⟩,⟨(R u121 Z2950 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4367,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,Z5330,Z1032,Z1032⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5764 u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u78 Z288 78),Z4768,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1220 84),Z5454,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2125 121),(R Z5992 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u75 Z573 75),(R Z4848 u36 36),(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u84 Z1434 84),Z5566,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6472,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3524⟩,⟨⟨(R u1 Z814 1),Z5233,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1646,(R Z5667 u36 36),Z1646,Z1646⟩,⟨Z2619,Z6929,Z2619,Z2619⟩,Z3789⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4467,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u54 Z1080 54),Z5366,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5788,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z363 71),Z4788,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z5479,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 Z2195 44),Z6076,(R u44 Z2195 44),(R u44 Z2195 44)⟩,Z3328⟩,⟨⟨Z625,Z4869,Z625,Z625⟩,⟨Z1485,(R (R Z5594 u36 36) u117 117),Z1485,Z1485⟩,⟨Z2432,(R (R Z6562 u28 28) u116 116),Z2432,Z2432⟩,Z3591⟩,⟨⟨(R Z888 u20 20),(R Z5251 u36 36),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1695 65),(R (R Z5689 u36 36) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z7019,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4573 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,(R Z5393 u117 117),Z1129,Z1129⟩,⟨(R u7 Z1981 7),(R Z5819 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3060 121)⟩,⟨⟨Z440,Z4807,Z440,Z440⟩,⟨Z1337,Z5513,Z1337,Z1337⟩,⟨(R u44 Z2258 44),Z6284,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3382⟩,⟨⟨(R u78 Z691 78),(R Z4890 u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5615,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2484,Z6644,Z2484,Z2484⟩,Z3641⟩,⟨⟨Z910,Z5270,Z910,Z910⟩,⟨Z1746,(R Z5713 u117 117),Z1746,Z1746⟩,⟨Z2825,Z7342,Z2825,Z2825⟩,Z3886⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4651,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1169 71),Z5429,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2024 u104 104),(R Z5849 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 Z3205 126)⟩,⟨⟨Z486,Z4829,Z486,Z486⟩,⟨(R u75 Z1381 75),Z5540,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨Z2336,Z6398,Z2336,Z2336⟩,Z3469⟩,⟨⟨(R u7 Z725 7),Z5208,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1597,(R Z5639 u117 117),Z1597,Z1597⟩,⟨(R u121 Z2542 121),Z6888,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u84 Z998 84),Z5291,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1787 u36 36),(R Z5739 u117 117),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R Z7590 u28 28),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4399,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1047,Z5345,Z1047,Z1047⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z5769,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u78 Z293 78),Z4773,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u120 Z1224 120),Z5462,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u44 Z2140 44),Z6008,(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u75 Z578 75),Z4853,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u84 Z1438 84),(R Z5573 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2407,Z6508,Z2407,Z2407⟩,Z3550⟩,⟨⟨(R u65 Z843 65),Z5237,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,(R Z5672 u36 36),Z1654,Z1654⟩,⟨Z2637,(R Z6961 u28 28),Z2637,Z2637⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4515,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u54 Z1089 54),Z5375,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1924,Z5796,Z1924,Z1924⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z386 u104 104),Z4793,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1274 121),Z5488,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u75 Z2230 75),Z6100,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3351⟩,⟨⟨Z644,Z4874,Z644,Z644⟩,⟨Z1496,Z5599,Z1496,Z1496⟩,⟨Z2444,Z6580,Z2444,Z2444⟩,Z3609⟩,⟨⟨Z895,(R Z5256 u36 36),Z895,Z895⟩,⟨(R u65 Z1703 65),(R (R Z5694 u36 36) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z7026,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4599,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5401,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5827,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3119 u116 116)⟩,⟨⟨Z469,Z4813,Z469,Z469⟩,⟨Z1341,(R Z5522 u36 36),Z1341,Z1341⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6304,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,Z3388⟩,⟨⟨(R u78 Z696 78),(R Z4899 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1560,Z5619,Z1560,Z1560⟩,⟨(R Z2503 u108 108),Z6672,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3647⟩,⟨⟨(R Z940 u20 20),Z5275,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1752,Z5719,Z1752,Z1752⟩,⟨Z2843,Z7364,Z2843,Z2843⟩,Z4007⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4671,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u71 Z1175 71),Z5435,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u56 56),(R Z5858 u117 117),(R (R (R Z2055 u8 8) u36 36) u56 56),(R (R (R Z2055 u8 8) u36 36) u56 56)⟩,Z3211⟩,⟨⟨(R u75 Z529 75),Z4833,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1389,Z5544,Z1389,Z1389⟩,⟨Z2345,(R Z6412 u28 28),Z2345,Z2345⟩,Z3475⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z5212,(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨(R Z1604 u79 79),(R Z5648 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2560,Z6892,Z2560,Z2560⟩,Z3735⟩,⟨⟨(R u84 Z1004 84),Z5297,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1791,(R Z5748 u117 117),Z1791,Z1791⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R (R Z7595 u28 28) u116 116),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4419,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1070 u69 69),(R Z5354 u36 36),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1888,Z5774,Z1888,Z1888⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),Z4777,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1228 120),Z5466,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2183 u108 108),(R Z6024 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R Z598 u108 108),Z4859,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1447,(R Z5582 u117 117),Z1447,Z1447⟩,⟨Z2420,(R Z6536 u28 28),Z2420,Z2420⟩,Z3566⟩,⟨⟨(R u65 Z851 65),Z5241,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1658,(R (R Z5676 u36 36) u117 117),Z1658,Z1658⟩,⟨Z2656,Z6976,Z2656,Z2656⟩,Z3821⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4535,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,Z5382,Z1107,Z1107⟩,⟨Z1937,Z5801,Z1937,Z1937⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z418 65),Z4798,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5495 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2243 44),Z6244,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3357⟩,⟨⟨(R u78 Z682 78),(R Z4879 u117 117),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u126 Z1533 126),Z5603,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2452 u79 79),Z6600,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3615⟩,⟨⟨(R u84 Z902 84),Z5261,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1734 u36 36),(R Z5700 u36 36),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2735,Z7298,Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4619,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),Z5407,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),(R Z5834 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u78 Z477 78),Z4817,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1368,(R Z5526 u36 36),Z1368,Z1368⟩,⟨(R (R Z2316 u46 46) u61 61),Z6350,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3415⟩,⟨⟨(R u78 Z702 78),(R Z5196 u36 36),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1568,Z5626,Z1568,Z1568⟩,⟨Z2507,(R Z6686 u104 104),Z2507,Z2507⟩,Z3665⟩,⟨⟨(R u84 Z945 84),Z5279,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1756,Z5726,Z1756,Z1756⟩,⟨(R u120 Z2856 120),Z7458,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4043⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4687,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R Z5443 u36 36),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R u57 Z2089 57),(R Z5871 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R Z4838 u36 36),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨Z1424,Z5551,Z1424,Z1424⟩,⟨(R u126 Z2380 126),(R Z6430 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3500⟩,⟨⟨(R u78 Z796 78),(R Z5218 u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5657 u36 36),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z6896 u104 104),Z2576,Z2576⟩,Z3750⟩,⟨⟨(R u84 Z1013 84),(R Z5303 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1797,Z5754,Z1797,Z1797⟩,⟨(R u57 Z2947 57),(R Z7676 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4439,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5362 u36 36),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1898,(R Z5779 u117 117),Z1898,Z1898⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z332 71),Z4782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),Z5473,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2188 u108 108),Z6040,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3319⟩,⟨⟨(R Z620 u14 14),(R Z4864 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5589 u36 36),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2427,(R Z6548 u28 28),Z2427,Z2427⟩,Z3574⟩,⟨⟨Z859,Z5246,Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5681 u36 36),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),Z6986,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4551,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1125 u118 118),Z5388,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5806,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u121 Z3056 121)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z4802,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5508,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2249 44),Z6264,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3375⟩,⟨⟨(R u78 Z686 78),(R Z4885 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u126 Z1541 126),Z5608,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2461 44),Z6628,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3632⟩,⟨⟨(R u84 Z906 84),Z5266,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1740,(R Z5707 u36 36),Z1740,Z1740⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7336,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3882⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z4631,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u71 Z1161 71),Z5421,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z5841,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3199 126)⟩,⟨⟨Z482,Z4824,Z482,Z482⟩,⟨Z1374,Z5534,Z1374,Z1374⟩,⟨(R Z2321 u61 61),Z6376,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3443⟩,⟨⟨(R u7 Z713 7),Z5201,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,Z5632,Z1584,Z1584⟩,⟨(R u57 Z2522 57),(R Z6808 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3691⟩,⟨⟨(R u84 Z952 84),Z5284,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1761,Z5732,Z1761,Z1761⟩,⟨(R u120 Z2860 120),(R Z7568 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z4219⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4707,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u120 Z1212 120),(R Z5448 u36 36),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2117 121),Z5978,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3259⟩,⟨⟨Z557,(R Z4843 u36 36),Z557,Z557⟩,⟨(R u84 Z1428 84),Z5560,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2388 126),Z6452,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3506⟩,⟨⟨(R u78 Z800 78),Z5227,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1637,(R Z5663 u36 36),Z1637,Z1637⟩,⟨(R (R Z2608 u116 116) u118 118),Z6920,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3757⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5312,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1813 u67 67),Z5759,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u121 Z2951 121),(R Z7753 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4371,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,Z5342,Z1038,Z1038⟩,⟨(R (R Z1866 u104 104) u108 108),Z5766,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u78 Z290 78),Z4770,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5457,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u121 Z2126 121),Z5996,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u75 Z574 75),Z4849,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u84 Z1435 84),(R Z5568 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,(R Z6476 u104 104),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R u1 Z817 1),Z5234,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,(R (R Z5668 u36 36) u117 117),Z1649,Z1649⟩,⟨Z2620,Z6931,Z2620,Z2620⟩,Z3795⟩⟩,⟨⟨⟨Z35,(R Z4485 u36 36),Z35,Z35⟩,⟨Z1082,(R Z5369 u117 117),Z1082,Z1082⟩,⟨(R (R Z1921 u69 69) u117 117),Z5789,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z365 71),Z4789,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z5481,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2197 44),Z6080,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3333⟩,⟨⟨(R u78 Z631 78),Z4870,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1487,(R Z5596 u36 36),Z1487,Z1487⟩,⟨Z2433,(R (R Z6564 u28 28) u116 116),Z2433,Z2433⟩,Z3593⟩,⟨⟨(R u84 Z891 84),(R Z5252 u36 36),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z5691 u36 36),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z7022 u104 104),Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4575 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5396,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5822,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071⟩,⟨⟨Z456,(R Z4809 u117 117),Z456,Z456⟩,⟨Z1338,Z5514,Z1338,Z1338⟩,⟨(R u44 Z2261 44),(R Z6288 u116 116),(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3384⟩,⟨⟨(R u78 Z692 78),Z4892,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1553,Z5616,Z1553,Z1553⟩,⟨Z2490,Z6652,Z2490,Z2490⟩,Z3642⟩,⟨⟨Z915,Z5271,Z915,Z915⟩,⟨Z1749,Z5715,Z1749,Z1749⟩,⟨Z2836,(R Z7353 u28 28),Z2836,Z2836⟩,Z3995⟩⟩,⟨⟨⟨Z185,Z4655,Z185,Z185⟩,⟨(R u71 Z1171 71),(R Z5431 u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2052 u8 8) u36 36),Z5852,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,(R u126 Z3206 126)⟩,⟨⟨Z490,Z4830,Z490,Z490⟩,⟨(R u75 Z1384 75),Z5541,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨Z2339,Z6400,Z2339,Z2339⟩,Z3470⟩,⟨⟨Z758,Z5209,Z758,Z758⟩,⟨(R Z1600 u79 79),Z5641,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3710⟩,⟨⟨(R u84 Z999 84),Z5292,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1788 u36 36),Z5741,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7591 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4403,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,Z5346,Z1049,Z1049⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R Z5770 u117 117),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,(R u121 Z2960 121)⟩,⟨⟨(R Z296 u69 69),Z4774,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1225 84),Z5463,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2151 44),(R Z6012 u104 104),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u75 Z580 75),Z4854,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1439,Z5575,Z1439,Z1439⟩,⟨Z2411,Z6512,Z2411,Z2411⟩,Z3551⟩,⟨⟨(R u65 Z845 65),Z5238,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,(R Z5673 u36 36),Z1655,Z1655⟩,⟨Z2651,Z6968,Z2651,Z2651⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4523,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u54 Z1095 54),Z5376,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1925,Z5797,Z1925,Z1925⟩,(R u57 Z3033 57)⟩,⟨⟨Z387,Z4794,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5490 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u75 Z2233 75),Z6120,(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3352⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4875,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1498,Z5600,Z1498,Z1498⟩,⟨(R Z2449 u79 79),(R Z6584 u104 104),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3610⟩,⟨⟨Z897,(R Z5257 u36 36),Z897,Z897⟩,⟨(R u65 Z1704 65),(R Z5696 u36 36),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2722 54),Z7035,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4603,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5402,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),(R Z5828 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u78 Z472 78),(R Z4814 u36 36),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1363 u28 28),(R Z5523 u36 36),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6316,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,Z3390⟩,⟨⟨(R u78 Z699 78),(R Z4900 u117 117),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1562,(R Z5621 u117 117),Z1562,Z1562⟩,⟨(R Z2504 u104 104),(R Z6680 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3649⟩,⟨⟨(R Z941 u20 20),Z5276,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1753,Z5720,Z1753,Z1753⟩,⟨(R Z2848 u56 56),Z7367,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4023⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4675,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,Z5436,Z1182,Z1182⟩,⟨(R (R (R Z2056 u8 8) u36 36) u56 56),(R Z5859 u117 117),(R (R (R Z2056 u8 8) u36 36) u56 56),(R (R (R Z2056 u8 8) u36 36) u56 56)⟩,Z3231⟩,⟨⟨(R u75 Z535 75),(R Z4834 u117 117),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1421,Z5545,Z1421,Z1421⟩,⟨Z2346,Z6416,Z2346,Z2346⟩,Z3489⟩,⟨⟨(R (R Z782 u8 8) u14 14),Z5214,(R (R Z782 u8 8) u14 14),(R (R Z782 u8 8) u14 14)⟩,⟨(R Z1605 u79 79),Z5652,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2564,Z6893,Z2564,Z2564⟩,Z3737⟩,⟨⟨(R u84 Z1007 84),(R Z5299 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1793,(R Z5749 u117 117),Z1793,Z1793⟩,⟨(R u57 Z2939 57),(R Z7596 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4421 u36 36),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5356 u36 36),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1893,(R Z5775 u117 117),Z1893,Z1893⟩,(R u121 Z2964 121)⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4778,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1235,Z5467,Z1235,Z1235⟩,⟨(R Z2185 u108 108),Z6026,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3306 126)⟩,⟨⟨Z599,Z4861,Z599,Z599⟩,⟨Z1461,(R Z5583 u117 117),Z1461,Z1461⟩,⟨Z2423,(R Z6542 u28 28),Z2423,Z2423⟩,Z3569⟩,⟨⟨(R u65 Z853 65),Z5242,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,(R Z5678 u36 36),Z1659,Z1659⟩,⟨Z2657,(R Z6977 u104 104),Z2657,Z2657⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4537 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z5383,Z1108,Z1108⟩,⟨(R u54 Z1940 54),Z5802,(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u65 Z421 65),Z4799,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,Z5497,Z1282,Z1282⟩,⟨(R u44 Z2245 44),Z6248,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3359⟩,⟨⟨(R u78 Z683 78),Z4882,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u126 Z1535 126),(R Z5604 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2453 u79 79),Z6604,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3616⟩,⟨⟨(R u84 Z903 84),Z5262,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1735 u36 36),(R Z5701 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2745 u61 61),Z7320,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3875⟩⟩,⟨⟨⟨Z141,Z4621,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5413 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5837,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u78 Z478 78),Z4819,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u75 Z1370 75),(R (R Z5528 u36 36) u117 117),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6352,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3417⟩,⟨⟨(R u78 Z703 78),Z5197,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1579,Z5627,Z1579,Z1579⟩,⟨(R u57 Z2509 57),(R Z6688 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨(R u84 Z947 84),Z5280,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1757,(R Z5728 u117 117),Z1757,Z1757⟩,⟨(R u120 Z2857 120),(R Z7491 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4047⟩⟩,⟨⟨⟨Z247,Z4691,Z247,Z247⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R Z5444 u36 36),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨(R u57 Z2095 57),Z5956,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3246⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),(R Z4839 u36 36),(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R u84 Z1425 84),Z5552,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u126 Z2382 126),(R Z6432 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3501⟩,⟨⟨(R u78 Z797 78),Z5221,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5659 u36 36) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),Z6898,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3752⟩,⟨⟨(R u84 Z1017 84),Z5305,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1799,Z5755,Z1799,Z1799⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7688 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4307⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4441,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1076,Z5363,Z1076,Z1076⟩,⟨Z1899,Z5782,Z1899,Z1899⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4783,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u57 Z1248 57),Z5474,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z6048,Z2189,Z2189⟩,Z3321⟩,⟨⟨(R Z621 u14 14),Z4866,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5590 u36 36),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,(R (R Z6550 u28 28) u104 104),Z2428,Z2428⟩,Z3575⟩,⟨⟨Z864,(R Z5247 u36 36),Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z5686 u36 36),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z6995 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4561,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1126 u118 118),Z5389,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1975 u118 118),(R Z5807 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4803,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5509 u36 36),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2252 44),Z6268,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3376⟩,⟨⟨(R u78 Z687 78),Z4887,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5610,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2463,Z6632,Z2463,Z2463⟩,Z3633⟩,⟨⟨Z907,Z5267,Z907,Z907⟩,⟨Z1741,Z5708,Z1741,Z1741⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7337,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3883⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R Z4635 u117 117),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R u71 Z1163 71),Z5423,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z5842,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u78 Z483 78),Z4825,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u75 Z1375 75),Z5535,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2323,Z6380,Z2323,Z2323⟩,Z3445⟩,⟨⟨(R u7 Z714 7),Z5202,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,Z5633,Z1586,Z1586⟩,⟨(R u57 Z2524 57),Z6885,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3692⟩,⟨⟨Z961,Z5285,Z961,Z961⟩,⟨Z1762,Z5733,Z1762,Z1762⟩,⟨Z2868,(R Z7578 u28 28),Z2868,Z2868⟩,Z4221⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u14 14),(R Z4715 u117 117),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5450 u36 36) u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2119 121),Z5980,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3260⟩,⟨⟨(R u44 Z559 44),(R Z4844 u36 36),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u84 Z1429 84),Z5561,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6456 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3517⟩,⟨⟨Z802,Z5228,Z802,Z802⟩,⟨Z1638,(R Z5664 u36 36),Z1638,Z1638⟩,⟨(R Z2611 u118 118),(R Z6922 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3762⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5320,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1814 u67 67),Z5760,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u121 Z2952 121),Z7779,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4347⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29444 ok29444)
