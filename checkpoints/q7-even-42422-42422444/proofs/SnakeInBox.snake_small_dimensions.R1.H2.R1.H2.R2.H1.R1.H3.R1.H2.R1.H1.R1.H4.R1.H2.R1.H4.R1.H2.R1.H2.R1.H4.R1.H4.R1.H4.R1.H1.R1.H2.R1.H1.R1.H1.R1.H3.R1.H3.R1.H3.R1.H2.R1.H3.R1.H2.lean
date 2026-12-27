import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s23039 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918839886428602432) (lf 90117) (lf 90117)) (node (lf 1008911880453062800) (lf 954863184077553718) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 927853687049044106) (lf 7674701306558673305632) (lf 927853687049044106) (lf 927853687049044106)) (lf 3318163)) (node (node (lf 1400971) (lf 774702706844860440) (lf 1400971) (lf 1400971)) (node (lf 90673421238059478307602444) (lf 117654858547286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14430150867) (lf 3227975)) (node (node (lf 14161207443) (lf 85769423634460) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 7674611221371986198536) (lf 1499191) (lf 1499191)) (lf 14832804045) (lf 3441021)) (node (node (lf 119307817394325) (lf 7527091336166825705524) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362592289) (lf 7010456383720266088468) (lf 4362592289) (lf 4362592289)) (lf 7584211023) (lf 1008900883591462956))) (node (node (node (lf 1138823) (lf 954875280248963148) (lf 1138823) (lf 1138823)) (node (lf 29140078338053) (lf 105561169854522) (lf 29140078338053) (lf 29140078338053)) (node (lf 130305886822541) (lf 7305766428382346068006) (lf 130305886822541) (lf 130305886822541)) (lf 3211543)) (node (node (lf 7527046286980775231620) (lf 864774695634288664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 666609718516678668) (lf 7449468971) (lf 7449468971)) (lf 990910679573217476) (lf 3424597)) (node (node (lf 99516339658901) (lf 7084360466799689891884) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362526773) (lf 5903624713299868942348) (lf 4362526773) (lf 4362526773)) (lf 53332689952801) (lf 810731505138958360)) (node (node (lf 18143888187405) (lf 7822284277342989189172) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 7453340371076686266388) (lf 13624713411) (lf 13624713411)) (lf 13577312605488510795824) (lf 918833289358835764))) (node (node (node (lf 2483134469) (lf 117656804704342) (lf 2483134469) (lf 2483134469)) (node (lf 1368103) (lf 918839884214009920) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 8781532989073698357310) (lf 7449731143) (lf 7449731143)) (lf 3162407)) (node (node (lf 1695919) (lf 1008889887468552216) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681342992) (lf 7231754255613330292744) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 135804250415255) (lf 3359079)) (node (node (lf 30238650343447) (lf 954857684640153644) (lf 30238650343447) (lf 30238650343447)) (node (lf 11584834534455804051498) (lf 7305586270103599759372) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 7181492323) (lf 774704907143184412)) (node (node (lf 2214846491) (lf 963869283149594676) (lf 2214846491) (lf 2214846491)) (node (lf 13758931139) (lf 7305658333195195957270) (lf 13758931139) (lf 13758931139)) (lf 1728691) (lf 98965375615028))) (node (node (node (lf 581639) (lf 9060679782) (lf 581639) (lf 581639)) (node (lf 1450121) (lf 105561170165824) (lf 1450121) (lf 1450121)) (lf 6510223437) (lf 3424565)) (node (node (lf 10805715081) (lf 7084360458003596869660) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 972859992011096072) (lf 12148170899) (lf 12148170899)) (lf 119311374647448) (lf 3391859)) (node (node (lf 963870385950048390) (lf 954857686519414828) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592315) (lf 7674611223571009454092) (lf 4362592315) (lf 4362592315)) (lf 13355929156955920744490) (lf 85771236016156)) (node (node (lf 53330676293657) (lf 100062672142390) (lf 53330676293657) (lf 53330676293657)) (node (lf 117661570228358) (lf 999917874599149590) (lf 117661570228358) (lf 117661570228358)) (lf 16577642678) (lf 100063074762763)))) (node (node (node (node (lf 155659) (lf 963875882433953856) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 1008906379203444790) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 972891879459389472) (lf 44535388921869) (lf 44535388921869)) (lf 3227913)) (node (node (lf 80999653353768227677749252) (lf 7527082313574408159256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 792728653582860428) (lf 117655798104150) (lf 792728653582860428) (lf 792728653582860428)) (lf 1761491) (lf 3408201)) (node (node (lf 46732801122323) (lf 8265006121918684200988) (lf 46732801122323) (lf 46732801122323)) (node (lf 34638307581975) (lf 972881982243979272) (lf 34638307581975) (lf 34638307581975)) (lf 6510338135) (lf 3359103)) (node (node (lf 972861642219094152) (lf 819754095073476660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362477601) (lf 972865490374623252) (lf 4362477601) (lf 4362477601)) (lf 7449960527) (lf 94567060668460))) (node (node (node (lf 1335435) (lf 112159515033676) (lf 1335435) (lf 1335435)) (node (lf 11611185315) (lf 112158239719482) (lf 11611185315) (lf 11611185315)) (node (lf 8707854109071898132620) (lf 7674728331454972461094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3195163)) (node (node (lf 385055) (lf 7896071238244798824472) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 936825696159399948) (lf 11879702695) (lf 11879702695)) (lf 990910679573102740) (lf 3359063)) (node (node (lf 117110136316053) (lf 810742498040643628) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120705079) (lf 6493920523659648335884) (lf 8120705079) (lf 8120705079)) (lf 193520556703776) (lf 864774700667502616)) (node (node (lf 10478020865789331144716) (lf 864790091615698996) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14161600707) (lf 972886381095862292) (lf 14161600707) (lf 14161600707)) (lf 958563) (lf 963869285632622644))) (node (node (node (lf 11074084997) (lf 117657073287254) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 954868680964603968) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14966989007) (lf 972888582937722942) (lf 14966989007) (lf 14966989007)) (lf 3309863)) (node (node (lf 2214731789) (lf 6641602571436743295004) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 5903624711100845686792) (lf 106114751783085) (lf 106114751783085)) (lf 9076798002144061571270) (lf 3391851)) (node (node (lf 84023517438318590189256710) (lf 94565114003500) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575931) (lf 972862191302819852) (lf 4362575931) (lf 4362575931)) (lf 1941701) (lf 819740903416971292)) (node (node (lf 2080595991) (lf 1008905279423381556) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 7305703369191469744150) (lf 13758931077) (lf 13758931077)) (lf 958517) (lf 864791193073483830))) (node (node (node (lf 1630343) (lf 8053932043) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 1008918474770874444) (lf 58827831877675) (lf 58827831877675)) (lf 6510223377) (lf 3227961)) (node (node (lf 14027071633) (lf 810733701947621404) (lf 14027071633) (lf 14027071633)) (node (lf 1482805) (lf 7231844327605877866504) (lf 1482805) (lf 1482805)) (lf 122060556353738) (lf 3375481)) (node (node (lf 2214797335) (lf 963864886311043116) (lf 2214797335) (lf 2214797335)) (node (lf 4228309023) (lf 972881982512414732) (lf 4228309023) (lf 4228309023)) (lf 7315742765) (lf 810742494416699403)) (node (node (lf 87046201075363972919787536) (lf 7822284278442500816950) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5436399625) (lf 972865490777276442) (lf 5436399625) (lf 5436399625)) (lf 1941725) (lf 105562176487482)))) (node (node (node (node (lf 548883) (lf 1008911876090232843) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 100063612026934) (lf 11476983971) (lf 11476983971)) (node (lf 12248998395249496195084) (lf 972881984123027492) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3195149)) (node (node (lf 95118293049477) (lf 810731502655930392) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693858444) (lf 123153356210272) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1728659) (lf 3244363)) (node (node (lf 46732801187861) (lf 954848890963263516) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642742935) (lf 972886380290555912) (lf 105015642742935) (lf 105015642742935)) (lf 6376054815) (lf 3473791)) (node (node (lf 85231410240267290920763402) (lf 864790088797077556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953567392) (lf 7674593213570546450452) (lf 12953567392) (lf 12953567392)) (lf 16040706222) (lf 819754097556504628))) (node (node (node (lf 1597603) (lf 112159515148364) (lf 1597603) (lf 1597603)) (node (lf 1417381) (lf 123153356161082) (lf 1417381) (lf 1417381)) (node (lf 5436465227) (lf 999917875672891430) (lf 5436465227) (lf 5436465227)) (lf 3522845)) (node (node (lf 1187979) (lf 864774698855563288) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 118760007442494) (lf 12819226795) (lf 12819226795)) (lf 12618104419007622332438) (lf 3277151)) (node (node (lf 117110136283269) (lf 7084369473998944649260) (lf 117110136283269) (lf 117110136283269)) (node (lf 8120606745) (lf 7453151215494289850380) (lf 8120606745) (lf 8120606745)) (lf 123709890961569) (lf 1008889888475185176)) (node (node (lf 121506572230797) (lf 918833287546896436) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 7305604289999667413014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 811091) (lf 98965375467572))) (node (node (node (lf 13221601413) (lf 123154362925152) (lf 13221601413) (lf 13221601413)) (node (lf 819750800901554310) (lf 8265105220901695832128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 972891881875308612) (lf 16040714443) (lf 16040714443)) (lf 3309867)) (node (node (lf 5435957257) (lf 7527046286976412385308) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 972858892499451912) (lf 12953460881) (lf 12953460881)) (lf 9076798002144061472918) (lf 3285391)) (node (node (lf 100615582834835) (lf 864785693300752428) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 7010483400919983849484) (lf 4362575925) (lf 4362575925)) (lf 61029808136231) (lf 954848891969896476)) (node (node (lf 6375596055) (lf 98963160875060) (lf 6375596055) (lf 6375596055)) (node (lf 6912794691) (lf 8781505945485701529622) (lf 6912794691) (lf 6912794691)) (lf 8121147479) (lf 963870384875814966))) (node (node (node (lf 10268844169) (lf 8053981195) (lf 10268844169) (lf 10268844169)) (node (lf 783720904639398026) (lf 112158240014412) (lf 783720904639398026) (lf 783720904639398026)) (lf 1008921229322190992) (lf 3473723)) (node (node (lf 1543675923) (lf 7084369465202851627036) (lf 1543675923) (lf 1543675923)) (node (lf 4094074901) (lf 7231862342004387381256) (lf 4094074901) (lf 4094074901)) (lf 122059885199514) (lf 3473785)) (node (node (lf 2214797321) (lf 94565114363948) (lf 2214797321) (lf 2214797321)) (node (lf 12886466742) (lf 8781541968785162420236) (lf 12886466742) (lf 12886466742)) (lf 1941709) (lf 819749699509993516)) (node (node (lf 106113677893777) (lf 864791191127326774) (lf 106113677893777) (lf 106113677893777)) (node (lf 180325276237832) (lf 972881983451938842) (lf 180325276237832) (lf 180325276237832)) (lf 210014640652350) (lf 6845579275)))) (node (node (node (node (lf 1138821) (lf 105561169854471) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 954868679756480570) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082885) (lf 972891879727824932) (lf 114912724082885) (lf 114912724082885)) (lf 3260687)) (node (node (lf 6346382602072256233604) (lf 819738698957897752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 7517061222) (lf 4228259887) (lf 4228259887)) (lf 1531287650685190164) (lf 3457357)) (node (node (lf 99516339626131) (lf 85769960898588) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220161190) (lf 999917873659625480) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025162959) (lf 702645114081869848)) (node (node (lf 1286173) (lf 98963160514612) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 972870987932844052) (lf 4765294659) (lf 4765294659)) (lf 62129856946257) (lf 864790088797028363))) (node (node (node (lf 1409359877) (lf 116557293224020) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8053932090) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214727) (lf 8781587024572645507120) (lf 5302214727) (lf 5302214727)) (lf 3277089)) (node (node (lf 1433739) (lf 918817894920978456) (lf 1433739) (lf 1433739)) (node (lf 16040583343) (lf 5460866824533992112136) (lf 16040583343) (lf 16040583343)) (lf 135804653084887) (lf 3440993)) (node (node (lf 7822230218758660702340) (lf 819749697698054188) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1405189058732671000) (lf 8781316788803793485836) (lf 1405189058732671000) (lf 1405189058732671000)) (lf 1013431976714698912) (lf 83571944325144)) (node (node (lf 990879889489084564) (lf 954862084163272756) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5167947781) (lf 7674566193072293806102) (lf 5167947781) (lf 5167947781)) (lf 2023635) (lf 98963563118603))) (node (node (node (lf 1105927) (lf 123154631426144) (lf 1105927) (lf 1105927)) (node (lf 1368201) (lf 963875881427320896) (lf 1368201) (lf 1368201)) (node (lf 1712209) (lf 1071975472529522768) (lf 1712209) (lf 1712209)) (lf 3244337)) (node (node (lf 9731940489) (lf 774704905331245084) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 7010438362724686807048) (lf 3959857203) (lf 3959857203)) (lf 123709622509721) (lf 3457393)) (node (node (lf 819738705199775878) (lf 918828889097732140) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074909) (lf 6125057699778824273932) (lf 4094074909) (lf 4094074909)) (lf 61030076604459) (lf 85768752300043)) (node (node (lf 35736342732825) (lf 98964100431924) (lf 35736342732825) (lf 35736342732825)) (node (lf 118211393151171) (lf 972886381230080022) (lf 118211393151171) (lf 118211393151171)) (lf 974903) (lf 100062403674123))) (node (node (node (lf 352267) (lf 7084252369413516525592) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 116555749605460) (lf 26941055131685) (lf 26941055131685)) (lf 123159329734800) (lf 3350935)) (node (node (lf 10403094675) (lf 864776894657544220) (lf 10403094675) (lf 10403094675)) (node (lf 12148162724) (lf 7010510420318724866056) (lf 12148162724) (lf 12148162724)) (lf 1810589) (lf 3219847)) (node (node (lf 88520954929289) (lf 94566053920812) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581121) (lf 7305586274501646270484) (lf 1581121) (lf 1581121)) (lf 62129856929895) (lf 954857688062918700)) (node (node (lf 123708011454609) (lf 918834386655871030) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175328513094792527882) (lf 999917874867585050) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3187075) (lf 8053538823))))) (node (node (node (node (node (lf 155653) (lf 954868679756480519) (lf 155653) (lf 155653)) (node (lf 1008911880453030032) (lf 954863184614424630) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1679437) (lf 972881983854592032) (lf 1679437) (lf 1679437)) (lf 3326211)) (node (node (lf 1663115) (lf 6715425574329711493144) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 117655261200470) (lf 97318390292645) (lf 97318390292645)) (lf 1745107) (lf 3260743)) (node (node (lf 12013756563) (lf 85769960505372) (lf 12013756563) (lf 12013756563)) (node (lf 4228309031) (lf 7231979435594699227144) (lf 4228309031) (lf 4228309031)) (lf 14832803997) (lf 3473789)) (node (node (lf 119307817394313) (lf 7822239241346715402292) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356162593) (lf 972862191839690772) (lf 35738356162593) (lf 35738356162593)) (lf 7584210991) (lf 94564845453323))) (node (node (node (lf 1204359) (lf 112159246565452) (lf 1204359) (lf 1204359)) (node (lf 1315079681447600162) (lf 112157031759930) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 8707854109071898132676) (lf 972881984257245222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3227927)) (node (node (lf 253969) (lf 83570937249816) (lf 253969) (lf 253969)) (node (lf 4228243495) (lf 792710508083281932) (lf 4228243495) (lf 4228243495)) (lf 990910679573217428) (lf 3473749)) (node (node (lf 117108525703317) (lf 7527082324569524437036) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691421721) (lf 6051198665889813790732) (lf 3691421721) (lf 3691421721)) (lf 193520556818512) (lf 819738704125280280)) (node (node (lf 33537319477269) (lf 7896071253637961613364) (lf 33537319477269) (lf 33537319477269)) (node (lf 14161584323) (lf 7305793440084505690132) (lf 14161584323) (lf 14161584323)) (lf 1657386792661942320) (lf 954862086109429812))) (node (node (node (lf 4630618117) (lf 117654589980683) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 918839884616663104) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 7674737351848366751806) (lf 7449862223) (lf 7449862223)) (lf 3211559)) (node (node (lf 927837190414745734) (lf 83570937610264) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 11216124835161333678124) (lf 7305541231908302716936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 122609976631495) (lf 3424615)) (node (node (lf 47830836387863) (lf 963864884029112364) (lf 47830836387863) (lf 47830836387863)) (node (lf 11584834534455804051482) (lf 6051225687487578062860) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6913024067) (lf 810733703893778460)) (node (node (lf 2214846487) (lf 963869283418030132) (lf 2214846487) (lf 2214846487)) (node (lf 14295802051) (lf 972868789043773462) (lf 14295802051) (lf 14295802051)) (lf 135255098540210) (lf 100059450884107))) (node (node (node (lf 1122439) (lf 8053899275) (lf 1122439) (lf 1122439)) (node (lf 96768164659336) (lf 105560633327680) (lf 96768164659336) (lf 96768164659336)) (lf 7583965261) (lf 3522869)) (node (node (lf 11879456905) (lf 7527082315773431414812) (lf 11879456905) (lf 11879456905)) (node (lf 12282388643) (lf 5903651732698609958920) (lf 12282388643) (lf 12282388643)) (lf 123159866687640) (lf 3473779)) (node (node (lf 1253401) (lf 954857687056285740) (lf 1253401) (lf 1253401)) (node (lf 4362592311) (lf 972870987395973132) (lf 4362592311) (lf 4362592311)) (lf 1941613) (lf 85770967646236)) (node (node (lf 87045020344130017658339344) (lf 100063074795574) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 963883583311200390) (lf 1071975468637208598) (lf 963883583311200390) (lf 963883583311200390)) (lf 206716307161204) (lf 100064618807350)))) (node (node (node (node (lf 286731) (lf 963875882702389312) (lf 286731) (lf 286731)) (node (lf 6644129827) (lf 1008906380142968886) (lf 6644129827) (lf 6644129827)) (node (lf 59928551710733) (lf 999917875270238240) (lf 59928551710733) (lf 59928551710733)) (lf 3260681)) (node (node (lf 81000833945388945089052676) (lf 7822230218754297856024) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693907620) (lf 117655798153302) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14430134467) (lf 3424585)) (node (node (lf 29139004497941) (lf 864776897476165660) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 8781505937789120135176) (lf 105015642841255) (lf 105015642841255)) (lf 6510338127) (lf 3383707)) (node (node (lf 972865490711134344) (lf 819754095341912116) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115691323553) (lf 7231862348601457147924) (lf 106115691323553) (lf 106115691323553)) (lf 7449927727) (lf 94567329103916))) (node (node (node (lf 1597579) (lf 112159246647372) (lf 1597579) (lf 1597579)) (node (lf 1351843) (lf 117655261069370) (lf 1351843) (lf 1351843)) (node (lf 8707854107422429315212) (lf 7674737338654227218470) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3244315)) (node (node (lf 647199) (lf 8265006119719660945432) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 855765300913094676) (lf 12819243183) (lf 12819243183)) (lf 1761367) (lf 3408215)) (node (node (lf 99516339626117) (lf 810742498443296812) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120623129) (lf 7010429357724455305228) (lf 8120623129) (lf 8120623129)) (lf 123710025179345) (lf 954846692946640920)) (node (node (lf 10478020867438799912972) (lf 864790092018352180) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 15235342531) (lf 972891878654083092) (lf 15235342531) (lf 15235342531)) (lf 974947) (lf 1008905281637974068))) (node (node (node (lf 13221568645) (lf 123152148201479) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 954868681233039424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040730831) (lf 8781587032269226901566) (lf 16040730831) (lf 16040730831)) (lf 3326247)) (node (node (lf 5435957261) (lf 6715389547731715719196) (lf 5435957261) (lf 5435957261)) (node (lf 12953460911) (lf 7231790284410349322248) (lf 12953460911) (lf 12953460911)) (lf 8191327264458147414166) (lf 3441003)) (node (node (lf 84023517546404981246148614) (lf 94565516656684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124085) (lf 6051252709085342334988) (lf 4094124085) (lf 4094124085)) (lf 1941669) (lf 85771235573788)) (node (node (lf 4228112411) (lf 1008905279691817012) (lf 4228112411) (lf 4228112411)) (node (lf 14295801989) (lf 7231979443291280621590) (lf 14295801989) (lf 14295801989)) (lf 2023543) (lf 864791188308672523))) (node (node (node (lf 9739988966106397196292) (lf 9329115242) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 112158239932492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7583965201) (lf 3277113)) (node (node (lf 14027202705) (lf 810733702350274588) (lf 14027202705) (lf 14027202705)) (node (lf 3557187621) (lf 7305631303900850290696) (lf 3557187621) (lf 3557187621)) (lf 122060556353690) (lf 3408249)) (node (node (lf 1677910025) (lf 1008900881645305900) (lf 1677910025) (lf 1677910025)) (node (lf 96111964126363120197550110) (lf 8781505939988143390732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7584194637) (lf 810742500255236140)) (node (node (lf 87046201075363972785569808) (lf 7896071254737473241142) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5436383241) (lf 8781370839695903424538) (lf 5436383241) (lf 5436383241)) (lf 1933532) (lf 105562444922938)))) (node (node (node (node (lf 548899) (lf 105562445234240) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 100063075188790) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386380) (lf 8781505953182282924068) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3162383)) (node (node (lf 112710479093893) (lf 810731502924365848) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 123152819372128) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 3342667)) (node (node (lf 86321931657363) (lf 963856089681149980) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322663) (lf 8191246156226359771144) (lf 135802505322663) (lf 135802505322663)) (lf 12913153249393488019486) (lf 3506559)) (node (node (lf 10404224882845061103626) (lf 918833285130829876) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115624206496) (lf 8781397857995132813332) (lf 106115624206496) (lf 106115624206496)) (lf 16040706222) (lf 98959939239947))) (node (node (node (lf 7158066364012550996100) (lf 1008922873824018516) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 7517028410) (lf 12148056197) (lf 12148056197)) (node (lf 5436465223) (lf 8781505956480817807402) (lf 5436465223) (lf 5436465223)) (lf 3178785)) (node (node (lf 1187975) (lf 864774699392434200) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1071961172771455038) (lf 16040452267) (lf 16040452267)) (lf 119311441748167) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 7527091331768779194412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8120705049) (lf 7674512144379207122956) (lf 8120705049) (lf 8120705049)) (lf 123709622460577) (lf 83571944243224)) (node (node (lf 88521223348365) (lf 918833288083767348) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 8781343815899115896854) (lf 1613893) (lf 1613893)) (lf 679987) (lf 98963160465415))) (node (node (node (lf 11074183301) (lf 123153356161031) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 963875880219361344) (lf 11879637157) (lf 11879637157)) (node (lf 14966972615) (lf 972891882009526342) (lf 14966972615) (lf 14966972615)) (lf 3457325)) (node (node (lf 3288604689) (lf 7822194192156302082076) (lf 3288604689) (lf 3288604689)) (node (lf 864788446912544912) (lf 5682272789415183171592) (lf 864788446912544912) (lf 864788446912544912)) (lf 9076798001593970114710) (lf 3375473)) (node (node (lf 118207768879251) (lf 864785693569187884) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 7305631306099873546252) (lf 4362575917) (lf 4362575917)) (lf 13208400242012121219142) (lf 954848892238331932)) (node (node (lf 6375858207) (lf 98963563528244) (lf 6375858207) (lf 6375858207)) (node (lf 6912860231) (lf 7305793441184017317910) (lf 6912860231) (lf 6912860231)) (lf 8121147447) (lf 1008906381149601846))) (node (node (node (lf 684626317392527492) (lf 9329115248) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 94569476931722) (lf 963886876006727764) (lf 94569476931722) (lf 94569476931722)) (lf 114912791199888) (lf 3522875)) (node (node (lf 1812127763) (lf 819740901202378780) (lf 1812127763) (lf 1812127763)) (node (lf 3557072917) (lf 7305649318299359805448) (lf 3557072917) (lf 3557072917)) (lf 1843421) (lf 3506553)) (node (node (lf 88520954929301) (lf 94565517017132) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466734) (lf 8781587004781436207116) (lf 12886466734) (lf 12886466734)) (lf 1941677) (lf 94567328596012)) (node (node (lf 123708011454621) (lf 864791191529979958) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 8781505947684724785178) (lf 1663051) (lf 1663051)) (lf 210014640521278) (lf 9329000506)))) (node (node (node (node (lf 1204357) (lf 105562176946240) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 105559961894970) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082829) (lf 1071975469576732708) (lf 114912724082829) (lf 114912724082829)) (lf 3293455)) (node (node (lf 7526974222789667537028) (lf 7084369463003828371480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 8053932134) (lf 7449485359) (lf 7449485359)) (lf 121510599237781) (lf 3490125)) (node (node (lf 117108525670547) (lf 85769960947740) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974220161174) (lf 1071975467697684488) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 14967038159) (lf 774702707851493400)) (node (node (lf 18143888236565) (lf 98963563167796) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 7231916391796985692180) (lf 5033730115) (lf 5033730115)) (lf 62129856716849) (lf 864790093830291508))) (node (node (node (lf 2483101701) (lf 116557561659476) (lf 2483101701) (lf 2483101701)) (node (lf 12148121765) (lf 8053981242) (lf 12148121765) (lf 12148121765)) (node (lf 6375989323) (lf 1071975470382039088) (lf 6375989323) (lf 6375989323)) (lf 3195173)) (node (node (lf 1695883) (lf 954846691940007960) (lf 1695883) (lf 1695883)) (node (lf 1450033) (lf 5534653800828964536328) (lf 1450033) (lf 1450033)) (lf 122610110881943) (lf 3490145)) (node (node (lf 7822230220957683957892) (lf 819749698234925100) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058732654616) (lf 5903633720499123699724) (lf 1405189058732654616) (lf 1405189058732654616)) (lf 1013431976446263456) (lf 83572212760600)) (node (node (lf 990879889489084556) (lf 954862084565925940) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5704818693) (lf 972865490508840982) (lf 5704818693) (lf 5704818693)) (lf 2023603) (lf 98965375549492))) (node (node (node (lf 73735) (lf 7114375179) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 1008911876493148224) (lf 11879620745) (lf 11879620745)) (lf 6510223439) (lf 3309873)) (node (node (lf 10805715085) (lf 774704905868115996) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 7231799291609604079624) (lf 3959873587) (lf 3959873587)) (lf 123709622493337) (lf 3482023)) (node (node (lf 963853893275631750) (lf 918828889500385324) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009373) (lf 6272631652368769122316) (lf 4094009373) (lf 4094009373)) (lf 13355938164705535475786) (lf 85771235934236)) (node (node (lf 53328528777241) (lf 98964100481076) (lf 53328528777241) (lf 53328528777241)) (node (lf 963883583311200390) (lf 8191246163922941165590) (lf 963883583311200390) (lf 963883583311200390)) (lf 7986798679) (lf 100064887095350))) (node (node (node (lf 614411) (lf 702645112806801432) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 116556286476372) (lf 26941055131661) (lf 26941055131661)) (lf 1728595) (lf 3547567)) (node (node (lf 12013707411) (lf 954848888547131420) (lf 12013707411) (lf 12013707411)) (node (lf 12148162708) (lf 7231871349203642138632) (lf 12148162708) (lf 12148162708)) (lf 15101305045) (lf 3375485)) (node (node (lf 119307817394327) (lf 94566053969964) (lf 119307817394327) (lf 119307817394327)) (node (lf 4362592317) (lf 7674521155976508391444) (lf 4362592317) (lf 4362592317)) (lf 7584211051) (lf 954857688331354156)) (node (node (lf 864779649611399312) (lf 918834387058524214) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13893214411) (lf 1071975468905644058) (lf 13893214411) (lf 13893214411)) (lf 3227907) (lf 9060679738))))) (node (node (node (node (node (lf 286725) (lf 954868679756480523) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 963870382661222454) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921925) (lf 8781505950983259668512) (lf 44535388921925) (lf 44535388921925)) (lf 3482023)) (node (node (lf 1155085) (lf 810731499703140376) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 117655798071382) (lf 97318390243469) (lf 97318390243469)) (lf 14295916739) (lf 3293511)) (node (node (lf 7748434236364146507923) (lf 7527136358968959959068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309015) (lf 7305766411889671651336) (lf 4228309015) (lf 4228309015)) (lf 14832738461) (lf 3506557)) (node (node (lf 720660063086346376) (lf 7896026217641687826484) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575921) (lf 6272613642368306118676) (lf 4362575921) (lf 4362575921)) (lf 7449960551) (lf 94567328989228))) (node (node (node (lf 1597575) (lf 112157031759883) (lf 1597575) (lf 1597575)) (node (lf 1315079680977813508) (lf 112157300195386) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 8117504253868195217548) (lf 8781505954281794551846) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3277079)) (node (node (lf 385041) (lf 7527136356769936703512) (lf 385041) (lf 385041)) (node (lf 7449468967) (lf 855760902866583564) (lf 7449468967) (lf 7449468967)) (lf 972894631594852500) (lf 3490133)) (node (node (lf 99516071190661) (lf 8264952087519248678956) (lf 99516071190661) (lf 99516071190661)) (node (lf 8120623157) (lf 6124985642184786214924) (lf 8120623157) (lf 8120623157)) (lf 193520556818464) (lf 83572212318232)) (node (node (lf 10477894764999764770828) (lf 8265006135112823734324) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 7674728321559367811092) (lf 15235326147) (lf 15235326147)) (lf 1657386792527724592) (lf 954862086377865268))) (node (node (node (lf 9463472261) (lf 117656804786262) (lf 9463472261) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 918839885153534016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027448523) (lf 972886383914434622) (lf 14027448523) (lf 14027448523)) (lf 3227943)) (node (node (lf 1187857) (lf 83570937643032) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678096) (lf 7674476113383164837896) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 135804653068487) (lf 3457383)) (node (node (lf 47832447000599) (lf 1008900880973905964) (lf 47832447000599) (lf 47832447000599)) (node (lf 11584834534455803985946) (lf 6272586616372495335436) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1859779) (lf 810733704162213916)) (node (node (lf 4228128799) (lf 963869283820683316) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 8191102048734865047574) (lf 14295867589) (lf 14295867589)) (lf 991349) (lf 100064886734902))) (node (node (node (lf 1237127) (lf 9329115238) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 105561170198592) (lf 1400875) (lf 1400875)) (lf 62128917192781) (lf 3178809)) (node (node (lf 14026940553) (lf 7822230220953321111580) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 7674539163777948139528) (lf 12282388627) (lf 12282388627)) (lf 123159866671256) (lf 3506547)) (node (node (lf 1677910037) (lf 963864885371519020) (lf 1677910037) (lf 1677910037)) (node (lf 4362592303) (lf 7010555458514021908492) (lf 4362592303) (lf 4362592303)) (lf 7584194667) (lf 85771236081692)) (node (node (lf 87046200935750735069642768) (lf 100063611666486) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436399685) (lf 6272613645666841002010) (lf 5436399685) (lf 5436399685)) (lf 892989) (lf 100063611633675)))) (node (node (node (node (lf 548875) (lf 1008911876090232839) (lf 548875) (lf 548875)) (node (lf 11208532131) (lf 100062672502838) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 1071975469308297248) (lf 44535388872717) (lf 44535388872717)) (lf 3293449)) (node (node (lf 95118293082253) (lf 7896017195049270280216) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 123152416686176) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14430134419) (lf 3457353)) (node (node (lf 46731190542357) (lf 864776898415689756) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 972885280778911752) (lf 105015642841239) (lf 105015642841239)) (lf 6510338079) (lf 3408255)) (node (node (lf 972865490711117960) (lf 819754095744565300) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624206496) (lf 7674584206371291693076) (lf 106115624206496) (lf 106115624206496)) (lf 1958094) (lf 819754097288069172))) (node (node (node (lf 1335443) (lf 112159515082828) (lf 1335443) (lf 1335443)) (node (lf 12148056227) (lf 117655797940282) (lf 12148056227) (lf 12148056227)) (node (lf 8707854109071898083468) (lf 8191246172719034187814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3277083)) (node (node (lf 647215) (lf 864774698184474648) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 855768599447978010) (lf 16040468655) (lf 16040468655)) (lf 52232641372183) (lf 3424599)) (node (node (lf 117108525670533) (lf 810742498980167724) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362510361) (lf 7231790286609372577804) (lf 4362510361) (lf 4362510361)) (lf 123710025179297) (lf 954846693215076376)) (node (node (lf 88521223397525) (lf 864790092555223092) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161633475) (lf 999917874464931860) (lf 14161633475) (lf 14161633475)) (lf 974931) (lf 98965107032116))) (node (node (node (lf 10000375941) (lf 123154362843232) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 954868681635692608) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 1071975471321563198) (lf 13893198023) (lf 13893198023)) (lf 3162411)) (node (node (lf 2214731785) (lf 774704901707366428) (lf 2214731785) (lf 2214731785)) (node (lf 12953460909) (lf 7305577260705321746440) (lf 12953460909) (lf 12953460909)) (lf 9076798002144061571222) (lf 3457387)) (node (node (lf 84023517546408279848181766) (lf 94566053527596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124077) (lf 6125039685380314759180) (lf 4094124077) (lf 4094124077)) (lf 1613989) (lf 864776899422322716)) (node (node (lf 6375596059) (lf 1008905280094470196) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 7305766419586253045782) (lf 954875284410613892) (lf 954875284410613892)) (lf 991351) (lf 864791193341919286))) (node (node (node (lf 9731907717) (lf 8053981191) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 112157703094348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 123709085556881) (lf 3359035)) (node (node (lf 7674638256168252833928) (lf 810733702887145500) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557187605) (lf 7674566185375712411656) (lf 3557187605) (lf 3557187605)) (lf 122060556288154) (lf 3424633)) (node (node (lf 2214797333) (lf 1008900882047959084) (lf 2214797333) (lf 2214797333)) (node (lf 106115691372719) (lf 7674728317161321299980) (lf 106115691372719) (lf 106115691372719)) (lf 7584194605) (lf 819749699241558060)) (node (node (lf 106113677893785) (lf 8265006136212335362102) (lf 106113677893785) (lf 106113677893785)) (node (lf 180325276237892) (lf 972870988335497242) (lf 180325276237892) (lf 180325276237892)) (lf 7449862207) (lf 116557292929082)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176831552) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 100063612059702) (lf 15235080355) (lf 15235080355)) (node (lf 12249124496039062568972) (lf 972886382169604132) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3211535)) (node (node (lf 112711552835717) (lf 810731503327019032) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 123153356243040) (lf 3288719403) (lf 3288719403)) (lf 1531287650685304900) (lf 3375437)) (node (node (lf 99516071190675) (lf 85769960865820) (lf 99516071190675) (lf 99516071190675)) (node (lf 135801968320663) (lf 972891877848776712) (lf 135801968320663) (lf 135801968320663)) (lf 15101321431) (lf 123154362793995)) (node (node (lf 10537361555) (lf 1008905279020417076) (lf 10537361555) (lf 10537361555)) (node (lf 12953452704) (lf 7231889370199221420052) (lf 12953452704) (lf 12953452704)) (lf 16040706222) (lf 98965375107124))) (node (node (node (lf 1089541) (lf 116555078336523) (lf 1089541) (lf 1089541)) (node (lf 1482917) (lf 8053899322) (lf 1482917) (lf 1482917)) (node (lf 6376005711) (lf 8781541985277836836906) (lf 6376005711) (lf 6376005711)) (lf 3211553)) (node (node (lf 1433745) (lf 8265060162915189489688) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1071965570817966150) (lf 12819226791) (lf 12819226791)) (lf 119311441748119) (lf 3375457)) (node (node (lf 7822122132367603810436) (lf 7822239236948668891180) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1405158271735988248) (lf 972858892767887372) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 1013431976714764496) (lf 83569729011723)) (node (node (lf 121506840682645) (lf 8265096207105371308084) (lf 121506840682645) (lf 121506840682645)) (node (lf 5704818755) (lf 7231844335302459260950) (lf 5704818755) (lf 5704818755)) (lf 13651122103079349665842) (lf 98963160465419))) (node (node (node (lf 13221666949) (lf 123154362990688) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 963875880487796800) (lf 1368229) (lf 1368229)) (node (lf 16040714439) (lf 999917877820375110) (lf 16040714439) (lf 16040714439)) (lf 3178801)) (node (node (lf 5436088337) (lf 774704904660156444) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 5903633718300100444168) (lf 1466419) (lf 1466419)) (lf 123709622509781) (lf 3408241)) (node (node (lf 118209782161559) (lf 864785693971841068) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575901) (lf 7674566187574735667212) (lf 4362575901) (lf 4362575901)) (lf 13208400242012121219110) (lf 963856091224653852)) (node (node (lf 1318945) (lf 98964100399156) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 7674728322658879438870) (lf 6912925767) (lf 6912925767)) (lf 974951) (lf 1008906381418037302))) (node (node (node (lf 106507) (lf 6346382606463792283672) (lf 106507) (lf 106507)) (node (lf 95668988559498) (lf 1008922872280514644) (lf 95668988559498) (lf 95668988559498)) (lf 1008921229322190992) (lf 3244351)) (node (node (lf 5570224147) (lf 819740901605031964) (lf 5570224147) (lf 5570224147)) (node (lf 93091568025196665124454420) (lf 7674584199774221926408) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1810645) (lf 3539321)) (node (node (lf 84122774184073) (lf 94566053888044) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935550638) (lf 999917873928060940) (lf 105565935550638) (lf 105565935550638)) (lf 15906480301) (lf 864785695783780396)) (node (node (lf 106113677861009) (lf 864791192066850870) (lf 106113677861009) (lf 106113677861009)) (node (lf 12175202411205714526218) (lf 972888580521803802) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 210014103650366) (lf 9060614202)))) (node (node (node (node (lf 1335429) (lf 105561169854475) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 105560230330426) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 972870989140803622) (lf 112713566560397) (lf 112713566560397)) (lf 3326223)) (node (node (lf 7527046280383705464964) (lf 819738702179123224) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 8053981286) (lf 3154468903) (lf 3154468903)) (lf 119311307415701) (lf 3375445)) (node (node (lf 117110136283283) (lf 6715425585324827770924) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107986125593821334) (lf 5534689831825006821388) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123160269340878) (lf 774702708119928856)) (node (node (lf 18143888236557) (lf 98964100038708) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 7674638249566820237332) (lf 5033746499) (lf 5033746499)) (lf 1657386792662171728) (lf 918833289090400308))) (node (node (node (lf 4630585349) (lf 1008923973335646294) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 7822338327135587500096) (lf 11611185285) (lf 11611185285)) (node (lf 7449731147) (lf 7305793463174249873470) (lf 7449731147) (lf 7449731147)) (lf 3260709)) (node (node (lf 1433735) (lf 963853891194765336) (lf 1433735) (lf 1433735)) (node (lf 62125695688749) (lf 5682227753418909384712) (lf 62125695688749) (lf 62125695688749)) (lf 135804250415303) (lf 3514795)) (node (node (lf 7822230220957885309060) (lf 864785690750566444) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638710399019) (lf 6051207673089068548108) (lf 34638710399019) (lf 34638710399019)) (lf 1013430876934635680) (lf 83571944390680)) (node (node (lf 990878240020267148) (lf 954862085102796852) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 8781370837496880168982) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1859795) (lf 98965107179572))) (node (node (node (lf 188423) (lf 7517028363) (lf 188423) (lf 188423)) (node (lf 1450149) (lf 1008911877164236864) (lf 1450149) (lf 1450149)) (lf 7583965263) (lf 3375413)) (node (node (lf 11879456909) (lf 6715425576528734748700) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 7305586267904576503816) (lf 12282405043) (lf 12282405043)) (lf 123159866687700) (lf 3506545)) (node (node (lf 7896026202252887867526) (lf 918828890037256236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 7010501415318493364236) (lf 1564735) (lf 1564735)) (lf 13355938164705535475754) (lf 85771235967004)) (node (node (lf 53330676293661) (lf 864791188308705334) (lf 53330676293661) (lf 53330676293661)) (node (lf 113263053914246) (lf 972891878788300822) (lf 113263053914246) (lf 113263053914246)) (lf 7986798647) (lf 100064887128118))) (node (node (node (lf 1155211) (lf 6641602569237720039448) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 116556286525524) (lf 24741897609229) (lf 24741897609229)) (lf 5839167571) (lf 3342661)) (node (node (lf 10403111059) (lf 85768752545820) (lf 10403111059) (lf 10403111059)) (node (lf 99517749035156) (lf 7305658325498614562824) (lf 99517749035156) (lf 99517749035156)) (lf 15101305037) (lf 3391869)) (node (node (lf 119307280507017) (lf 819754092120686644) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356260897) (lf 972859992816402452) (lf 35738356260897) (lf 35738356260897)) (lf 62129856929871) (lf 963864887317676076)) (node (node (lf 1008894837687255184) (lf 918834387595395126) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 13758980291) (lf 7305703374689027883040) (lf 13758980291) (lf 13758980291)) (lf 3252619) (lf 8053538827))))) (node (node (node (node (node (lf 548869) (lf 954868683447631936) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 963870383869182006) (lf 2885984291) (lf 2885984291)) (node (lf 59928820162635) (lf 8781541979780278698016) (lf 59928820162635) (lf 59928820162635)) (lf 3178761)) (node (node (lf 42334217805837) (lf 7084360455804573614104) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739076749) (lf 117655261233238) (lf 130303739076749) (lf 130303739076749)) (lf 14295916691) (lf 3342663)) (node (node (lf 1220629) (lf 7822284264148849655836) (lf 1220629) (lf 1220629)) (node (lf 3691307031) (lf 7674701293364533772296) (lf 3691307031) (lf 3691307031)) (lf 1826911) (lf 3539325)) (node (node (lf 972865490711134356) (lf 8264961099116549947444) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362575905) (lf 7010483405318030360596) (lf 4362575905) (lf 4362575905)) (lf 61030076833839) (lf 94567329038380))) (node (node (node (lf 1204363) (lf 112159246598220) (lf 1204363) (lf 1204363)) (node (lf 1315079681447600132) (lf 112157702848570) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8707800064226900869260) (lf 7305793449980110340134) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3293463)) (node (node (lf 647185) (lf 7822284261949826400280) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 891789699885613068) (lf 11879702699) (lf 11879702699)) (lf 990909030104334484) (lf 3539285)) (node (node (lf 117108257235077) (lf 810742497772208172) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362526745) (lf 6272559594774731063308) (lf 4362526745) (lf 4362526745)) (lf 1585320401457250336) (lf 864774700399067160)) (node (node (lf 10478020867438799962132) (lf 864790091347263540) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13624729795) (lf 7674737328758622568468) (lf 13624729795) (lf 13624729795)) (lf 974965) (lf 963869285364187188))) (node (node (node (lf 10000343173) (lf 117656804851798) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8265096213702441074752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027448519) (lf 8781541996272953114686) (lf 14027448519) (lf 14027448519)) (lf 3260711)) (node (node (lf 1140957193) (lf 83570937692184) (lf 1140957193) (lf 1140957193)) (node (lf 11879702701) (lf 5534689829625983565832) (lf 11879702701) (lf 11879702701)) (lf 122609976533143) (lf 3359083)) (node (node (lf 84022336846697872777953286) (lf 94564845568044) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584825526706189451290) (lf 7010456379322219577356) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1859747) (lf 819740903148535836)) (node (node (lf 6375612447) (lf 963869284357554228) (lf 6375612447) (lf 6375612447)) (node (lf 117111747289221) (lf 7305676347593705472022) (lf 117111747289221) (lf 117111747289221)) (lf 958549) (lf 864791188308672519))) (node (node (node (lf 1368199) (lf 9329049706) (lf 1368199) (lf 1368199)) (node (lf 58827026571307) (lf 105561170247744) (lf 58827026571307) (lf 58827026571307)) (lf 7584096337) (lf 3211577)) (node (node (lf 11879587985) (lf 8264952078723155656732) (lf 11879587985) (lf 11879587985)) (node (lf 819754100241744018) (lf 6125039683181291503624) (lf 819754100241744018) (lf 819754100241744018)) (lf 14966939803) (lf 3252619)) (node (node (lf 18143619768329) (lf 963864885774172204) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341815) (lf 7453340366678639755276) (lf 4228341815) (lf 4228341815)) (lf 7315742797) (lf 810742494416699399)) (node (node (lf 87046201075363972919820312) (lf 7527136373262611120182) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4765294601) (lf 7010483408616565243930) (lf 4765294601) (lf 4765294601)) (lf 208914994790460) (lf 100064887242806)))) (node (node (node (node (lf 286739) (lf 1008911878707740736) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 100063075156022) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386436) (lf 7010555471708161441828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 3178765)) (node (node (lf 112711552868493) (lf 8264952076524132401176) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 123152819339360) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1728707) (lf 3195211)) (node (node (lf 46732801155093) (lf 918820093944234012) (lf 46732801155093) (lf 46732801155093)) (node (lf 100617327796375) (lf 8191237149027105013768) (lf 100617327796375) (lf 100617327796375)) (lf 6376054863) (lf 3441023)) (node (node (lf 1269787) (lf 819754096281436212) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 8781388850795878055956) (lf 12953567408) (lf 12953567408)) (lf 1958062) (lf 819754091852234763))) (node (node (node (lf 1597587) (lf 112159246712908) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 123152819290170) (lf 12148121765) (lf 12148121765)) (node (lf 1695823) (lf 8781587019075087368230) (lf 1695823) (lf 1695823)) (lf 3391773)) (node (node (lf 81605370723245044590002182) (lf 864774698452910104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1071950177655177258) (lf 11745452199) (lf 11745452199)) (lf 12618104422856248672326) (lf 3490135)) (node (node (lf 117110136348821) (lf 819749694074175532) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120705077) (lf 7305577262904345001996) (lf 8120705077) (lf 8120705077)) (lf 123710025113761) (lf 963853892201398296)) (node (node (lf 86322065875085) (lf 918833287144243252) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1071975468502990868) (lf 15235375299) (lf 15235375299)) (lf 974899) (lf 98962892029963))) (node (node (node (lf 11074117765) (lf 123152148201483) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 954868682172563520) (lf 12282355879) (lf 12282355879)) (node (lf 14966972619) (lf 972886384317087812) (lf 14966972619) (lf 14966972619)) (lf 3195179)) (node (node (lf 3288473609) (lf 7084324429206577840156) (lf 3288473609) (lf 3288473609)) (node (lf 11879686289) (lf 7674512142180183867400) (lf 11879686289) (lf 11879686289)) (lf 9076770979996205891734) (lf 3506539)) (node (node (lf 84023517546408279781031942) (lf 7527136367765052981292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124061) (lf 6272613637970259607564) (lf 4094124061) (lf 4094124061)) (lf 129757540286628) (lf 864776899690758172)) (node (node (lf 4228112407) (lf 1008905280631341108) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 972881983183503382) (lf 1630279) (lf 1630279)) (lf 8121147495) (lf 954863185621057590))) (node (node (node (lf 10268778629) (lf 9060679792) (lf 10268778629) (lf 10268778629)) (node (lf 90068884532267569981440010) (lf 112158239965260) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 123159329751244) (lf 3391803)) (node (node (lf 1204243) (lf 819740897981153308) (lf 1204243) (lf 1204243)) (node (lf 4094074917) (lf 972865489569316872) (lf 4094074917) (lf 4094074917)) (lf 120960373571738) (lf 3449251)) (node (node (lf 1677893641) (lf 1008900882584829996) (lf 1677893641) (lf 1677893641)) (node (lf 105565935550638) (lf 7674737324360576057356) (lf 105565935550638) (lf 105565935550638)) (lf 7315497005) (lf 819749693805658123)) (node (node (lf 123705863938201) (lf 864791190858891318) (lf 123705863938201) (lf 123705863938201)) (node (lf 180324605132808) (lf 7453340374375221149722) (lf 180324605132808) (lf 180324605132808)) (lf 210014640652382) (lf 123154362794042)))) (node (node (node (node (lf 1106053) (lf 105562176880704) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 100063612108854) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531337228) (lf 8781541981979301953572) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3244303)) (node (node (lf 112711552966797) (lf 810731503863889944) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288719399) (lf 123153356292192) (lf 3288719399) (lf 3288719399)) (lf 1531287650685304852) (lf 3391821)) (node (node (lf 117108257235091) (lf 85769424027676) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 8781587002582412951560) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101321423) (lf 702645113813434392)) (node (node (lf 85772310036618) (lf 98962892079156) (lf 85772310036618) (lf 85772310036618)) (node (lf 1597507) (lf 7674611227969055965204) (lf 1597507) (lf 1597507)) (lf 16040706222) (lf 864790093561856052))) (node (node (node (lf 872488965) (lf 116557293158484) (lf 872488965) (lf 872488965)) (node (lf 1351813) (lf 7517061178) (lf 1351813) (lf 1351813)) (node (lf 7449747535) (lf 8781541988576371720240) (lf 7449747535) (lf 7449747535)) (lf 3244321)) (node (node (lf 1695889) (lf 918817894384107544) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1071971068376105040) (lf 16040452263) (lf 16040452263)) (lf 122610110881991) (lf 3408225)) (node (node (lf 7822230220957885309074) (lf 819749697295401004) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1405189058732671028) (lf 8191020978444014092300) (lf 1405189058732671028) (lf 1405189058732671028)) (lf 1013431976714764448) (lf 83572212678680)) (node (node (lf 720662262378037388) (lf 954862083894837300) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5704884293) (lf 7305631311597431685142) (lf 5704884293) (lf 5704884293)) (lf 2023651) (lf 98965107114036))) (node (node (node (lf 13221798021) (lf 123153356161035) (lf 13221798021) (lf 13221798021)) (node (lf 1450151) (lf 963875880890449984) (lf 1450151) (lf 1450151)) (node (lf 16040845519) (lf 1071975471858434118) (lf 16040845519) (lf 16040845519)) (lf 3211569)) (node (node (lf 5436219409) (lf 774704904928591900) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 6124994647185017716744) (lf 3691421747) (lf 3691421747)) (lf 119311441764505) (lf 3441009)) (node (node (lf 118209782145171) (lf 864785694508711980) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 972865489837752332) (lf 4094074925) (lf 4094074925)) (lf 13208400242012120989734) (lf 1008892087498440732)) (node (node (lf 53328528793629) (lf 98963563561012) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768159698950) (lf 7674737329858134196246) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 974935) (lf 100064618659894))) (node (node (node (lf 221195) (lf 6641530511643681980440) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 116556286443604) (lf 1417261) (lf 1417261)) (lf 123159329751184) (lf 3309887)) (node (node (lf 10134659219) (lf 819740902141902876) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 972867688592605192) (lf 99517816152213) (lf 99517816152213)) (lf 1810637) (lf 3187075)) (node (node (lf 119307280507029) (lf 94565517049900) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819284142) (lf 5903633724897170210836) (lf 12819284142) (lf 12819284142)) (lf 1957999) (lf 918828891312324652)) (node (node (lf 123708011454617) (lf 918834386387435574) (lf 123708011454617) (lf 123708011454617)) (node (lf 99740291179273090748661770) (lf 972891879056736282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3162371) (lf 9329049658)))) (node (node (node (node (lf 1597573) (lf 105562445381696) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 105560632983610) (lf 29140078338083) (lf 29140078338083)) (node (lf 130306155323589) (lf 7231979452087373643814) (lf 130306155323589) (lf 130306155323589)) (lf 3162391)) (node (node (lf 7527046286980976582794) (lf 819738703118647320) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8053981290) (lf 4228243499) (lf 4228243499)) (lf 121510330671253) (lf 3391829)) (node (node (lf 86321931657349) (lf 810742494819418156) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107989974220062870) (lf 5682263784414951669772) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1843297) (lf 810731504870522904)) (node (node (lf 15944730714125) (lf 7527136372163099492404) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 972874286467776532) (lf 13356277955) (lf 13356277955)) (lf 1657386792662171696) (lf 918833285130780683))) (node (node (node (lf 1409392645) (lf 117654589980679) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 918839883945574464) (lf 12148056197) (lf 12148056197)) (node (lf 6375989319) (lf 7674728344649111994430) (lf 6375989319) (lf 6375989319)) (lf 3326245)) (node (node (lf 1695879) (lf 1008889886931681304) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 6124949611188743929864) (lf 62126769446957) (lf 62126769446957)) (lf 119311441649815) (lf 3539297)) (node (node (lf 1237015) (lf 918828887084318764) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 7231799293808627335180) (lf 34638576050203) (lf 34638576050203)) (lf 1859683) (lf 83572212826136)) (node (node (lf 990879889489035404) (lf 8265105214304626065460) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 7305649325995941199894) (lf 117111747289283) (lf 117111747289283)) (lf 1859763) (lf 98964099989515))) (node (node (node (lf 319495) (lf 8053899271) (lf 319495) (lf 319495)) (node (lf 1351817) (lf 1008911877701107776) (lf 1351817) (lf 1351817)) (lf 62128917192783) (lf 3391797)) (node (node (lf 14026940557) (lf 810733698726395932) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 7674521149379438624776) (lf 12148170915) (lf 12148170915)) (lf 1008925627905638552) (lf 3359091)) (node (node (lf 963870386017198214) (lf 954857686116761644) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35738356244535) (lf 7231889365801174908940) (lf 35738356244535) (lf 35738356244535)) (lf 13355938164705535279146) (lf 85770967580700)) (node (node (lf 53328528744465) (lf 1008906378532044854) (lf 53328528744465) (lf 53328528744465)) (node (lf 117661100425350) (lf 8781587010278994346006) (lf 117661100425350) (lf 117661100425350)) (lf 16577650871) (lf 100064618741814))) (node (node (node (lf 1269899) (lf 7084324427007554584600) (lf 1269899) (lf 1269899)) (node (lf 90673421238059478307651620) (lf 1008923972329013334) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5704933395) (lf 3211591)) (node (node (lf 12013723795) (lf 85769020981276) (lf 12013723795) (lf 12013723795)) (node (lf 12148048020) (lf 7674593206973476683784) (lf 12148048020) (lf 12148048020)) (lf 15101304989) (lf 3416479)) (node (node (lf 88520954912905) (lf 7084369478396991160372) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362592305) (lf 6272586620770541846548) (lf 4362592305) (lf 4362592305)) (lf 7584211047) (lf 963864887586111532)) (node (node (lf 1008911880453062808) (lf 954863183406465078) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13893198019) (lf 7453340377673756033056) (lf 13893198019) (lf 13893198019)) (lf 3293443) (lf 9329115194))))))
set_option maxRecDepth 524288 in
private def p23039 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2e377868a8d2f1bfc372467b8dfe1a5a317c6ff0c5d17ee37385fa8cd31b9c33446138dee184a2fbc6f70bed19ce33d86728cc719ec33146318cf618c235dc6bd0d751abe35e86ae8d4b1af4352469b8d7a1a6a363c6db0d991b1636d86c48d331b6c34c468d8db61a32360c70b0d8d19f638586c08cf319e433e46b18da21ac2335c6d10cd518e636886388c771be431d45e78e0e179a37ec7050bcd1b9637e85e68dc71c0c2f345b58dca16d2301c6e30b69005630180148bf717ec00a45f78bee0052679c0cd00b633ca6bac33f03960a7c1b54ce380be338a67ec0f300ba33f2657c081195d328e0408ca298f301a463c4c8581d23212050c07d0141027603e809c8803020c200425180ce094213ac08104e909c6040827084e70204139415980ca05620afc06502bd05860328160813701f404d409980fa026204fc07d013d0576032815c82b701940ad419780fe065a1efc06907bd0f8603483e087b70e9c1ed4d738096323a62fc06718bd35c602280d900e535be15c8d288c9b19341364d3d8ae217aa679cd3d00d505ce032817319e5194e36d865298df033c6374d2f80ca05e40ac4657860634ba327c6570c9d0f76011802f07b935b629984769ad714b40fe4d698a5a07fa1f1c06907c5352e28e86b3891213ba33bc6b30ced35260678d4a9a5f0a8c02f81cb1a5e352233ac30719e1191632286e70ce91a4e33c86928c930d8449745ff802a17fc3244d6780fe357a6b2c1510209358e0258c7a9a07017c681461981c201ca057c619015d358607584470185357e0758d5d8892030a697cd2f0ce9356e02d8cec9ab30e0c0f14d578a5a133a6a6c39d1a99340668080ae99c70a74671467f8cfe1a3e37c868e9aab020415380c29a070c0c1254149815e340c0a44a23944a16145114d5380ce0aa40614d518612347a6a7c30106ed187630e80ae9a9b15641fc4d1582ce3452309c613015d339667282469a9705ac67846e18dfe1b842da4d4580b635126a4c33f06d5351e30486589a8b00ec0354d4382ce033414b8cf180b634243598649048a003c0028cf09a13016c30686271a11340668082489a830aac1bb46518d661942141c20f050534fe03284bb02b51a1e33c86868c2b18540574d37810234da141c081050609ca69ecd2303c534ee155837284d701e41354d398e1a19be37f866e9a2b016c06681c303c6051c6828636850b01f406e82851a2934de10882af04e917fe35985fe9a6b179c37586ff0df934ce1ae83909a6311e429246ed8dde1bb230dc61b015d1a7e37f869e993f048417d464d8c9a327c1604d2f8dce19146714d2d8bae14242f94d2b85b60d9c1a14cdb81b6336a37dc6fb0bcd1c263858709198934a622580c29a4f08242a8824a9a4b1b9c3224d238c6e1826373860898df017c6374d2182ce078a68fc05d015e340c0a7466d8e1619b268ec0e90a66080a637c03900d5184637c86108dbf16d42f38c6f0dbd346e68b85f29a3317146628d178bce31bc38447018e02179a68ac04f0131344e37c864e9a0334043224d1183e60e5264cc57b1931343e118828a8c2f185c05746818dce1a02686c6490d661a12685c39d095a0f5a64cc9730b0a25da311c16b19d917f60238c988bf30174067816b015e184c30b85f90bfa181c3118d0980d6000c0a346578df2195a683c083088a030a32dc65b015d341637386229a07188c680c6e70c2d196e30c8c97028d1806300865a99b701f40d98cda8c3f1bdc30f4cff80ba00ec066816719db01ac66ec0af19ba181a316c6d10c591906676864099fb07240a3407380c601ca67dc389058133e637b86408c531be43144ceb815e33ac30d4cf783c633d60578cdd0c6533ce07b81588c4b1894368864699e3051c0358cef8c3e33b637b860699d70914674c6010c91339e15a831c8d931bfc3644ce58c9202bc300861a99c708241224ce18582337e057865519bb1bdc3094cdb809a026266cc7110db3167c302c6050db1335e283853899ab17342f88c6998d2178a669c4590845334611a82f89953119c6544ccf8a021282666c213042a170a038c0710315332e0ed85249993055418e4cc78b9e178a662c5cd0be5330e2b185ea8cbf1bfc32f4cc18bb60f542574cbf85ba0bea65ec5d90be532ee09784a29973120426b8cb78a06048c2514cb589ee17aa350c6ef0d4132ce2578cb18d3a1aa638586a88cc31bbc3304caf855e09c2656c5ef0b3a32ae384870b0da532a62f1852308f31bb437786b888df11bc05b8478994f171c23e8494994b006c01783cc99470ac41384ca1898e130c0824c9f8dee195264ec0b703f9326e03483dc9933018c070817f00e51a0e3418c978da2189264ac0bb017e00ca1edc069089a0f6a649c4fd085132462db85bd0999323e0708063030601ca646c18109c9322e27e842c991302cc1004c878aea17aa642c52f1907112423b4c8181ce0b4a268c2ad0b29132e26885b9099531fe2238c7d80d20e7c1ee4c7b80c603940394c79888e0f6a63bc48b091a170463ac2f918e708fc116803298e314142f54c6f8e161bea636c57518d713f42f54c698dd2319e385870898cb1214243803298c715b415f85a498c30b6c1af83490681317e10882af04a131762308c5a881f15ac207427f857e15b413f45e38b8a178a534c46308ce29a262dc3d507d9) (q (ReplayFast.packedGroup 6 0x15a41348d84842f085c10c85c29c6701e414a861a8cff10e41ce83d70cfe0fe2718c52d0a3911d607584749c5f10f41ce855107ad38b603d843b0c2538ae15181d30c2d38a609282fe9c4f17542f84e2588aa0f82711c44708e51c2638486e89c3b019470e4cbb89fe13542408cba9c43167c70fc6050de1005634980149c3b01a42654e1b81d2036c5994b93852e0a6c5c94e1980a604e270bc6bb0df9385604082b10185384e07880f3163d052602e81489c23015c019464f852a0b04327826a84db0a54103827904d9383e2cd82c49c1b03f40b04e0b896e382622983e09b9b11346e64e0784d215ec6194e05836a17aa701c505012e06fa700ce01072937ee1c38dfa999707dc27d8cca9c03363c29e4dff83ee37ca50cc8fb06aa28626fec47d092d37de23e8df69bf7142469685251bf31aec3894df79a5a125c350870e9beb07b46f9c2cd072937c627d84a09bdf1224275413d81f2065a09bc13d003604da6f5c57b0be1374e284847d194e374c2914de18c5e1ada6edc23b05f1374e2eb83e5095d374624184a09b9b0e9c64d4ccb8a7a14dc1ca8d8f0721218e2b985ea90b7171c37148358b8e1e0c24c48258dc618142d247f181be027220ec051083a0e841e647af8b7e153a3c1c6a50df9104620888628eb313d424184a28abf15942af47358906129a208cddf0dd61b24208807b00f2158c665441188221fc22d8c23b05f910466ef86eb0cf616c46f5883508221cd41db88248e6b10441d98ddf0b621cd437986bb09ee1d646e687831bb6025c6e847599bbe1bac2e286970eb21e0c2b4885a8eb3377c37580770b6219ec6f5883509ee1cd437986bb0d3e19bc31780790f5e1d6404b8de11ba51ebe03b8075035204443d78ded84760bfa208c735082232d441244119bbe1bac33d807b00ea10426f5c07b00ea120c27a84a707660f14412841188c210426f4c3c5094d378e0aa8dc18bbe134a42ec5df06351cd603d80790ac615c4412885d10b6370439a855e894b12042524dd9846a0bfa2b0c6e30d8e15826e5c4810945213e1e2854e9087177c0aa831a8b6316c442e88430b8a01ec03c8dcb0df61b044274dcb8ae637343c14ccb90ba213e42d855f8af6157a421c5630b6316c43f8c84f0fb313cc2f546bf83e60e422d8c1070d7e20d403d80791bbe1bac337869f0d92125c2d885b31bc601dc03c87f08e6b1b0434a46bf8906332c083807700ea37646e5875903b61cd409487af06b206a431886bf0a460c9428385090fb2210c6f3c5df02aa135c2664dd99996041c03b80751bd218c435f85289997376441a85cd0bc61bac379862f0d7637ac6658de69bd7376441a862f020e01dc03a85211bd306946f3c7591b9704bc09187af06621cd2665c10700ee01d40d48ccb06b2372a6f2c6a1092d378e2f2856110b53766083807700f237646ef86eb0cde1a7c24b8de18b661fc61a387f09bbf17342f14ddd85620dca6eccdd91bb71d641a787f09bb31fc41a6834b0f061ebc090873506561f641178d989baf11942b584129b53151c6d44dd58d821bea6e9c497092a041c1d98dd1837e10b40ea84590a51373e24184e89b9b0d343f84dcb8e6a04a43d74dc79b8e1bea6e4c6fb05b2371e33683469a6b34d42f14dc585b20d1a6e0c07b00ea37026e1c6ed0d95370623284129b7f07541c94dbd85620dda6ddc05f0d0a1a0467486170016091a6dcc07b087a184a6dbc4f709dd18d6362860283c7078c31a80889b6b03a46ae468380ba12b43688683029d2fbe14c83830c3619dc1b54ba189fe06fa5b3cbef1742067c5b34db3808a026a6d8c51b091213a26d7c0fd032d36b605b80b50b2536ae18281468207040c0cb4da98a8a00ca6d3c48909e614542744da581f206b40cb4da3818211ca675c07700be0a8c0e58cea9b43140c2f543ab87560ea42e14d9f888e326a6cec4810941366e22a8c9a9b330b7417c4d978a0a34f26a1c29d041201e402f86171a4a350a6cac30319c5364e03280c29b23031c01b806a83230cfc0e581909b1f0aac6af40fb826a04f407d82f89b1b03dc0b04d6f80ca35ba6c5c15b1b1300bc1f146358c2218d26c3c01b00e536166bd83409b07115c6b04d23860e33f4312824883cb348c0f24d0b9a16338a6c0c30719f935fe16c8340811710340454c938ae2324a6bec4c707c535ee33686fa9af30e7c25b83e29aef12b40a74d61857216526a6c39f07c5350e122830106dd349e07b81589a17191c33583349a030c1c67fcce30c4a33f2672c37906dd193603c8279040e193230cc16f00d510860248618874b0cc438e43a3874a0e8c2e14287809e0a1c210809c8e1701ac6778cfc8e0f345c2f747058dfa1c0e35d85228dff012403946f99a4a338a18fc16719f90c5e18b85bb063d193614a864c8def017c67246ef80be3402373c1c319fd1b9603d8d4c8db7018469346d18876342a366c0691ac11b0e0e18d4280d7016c035419180ee0642122c05f048909b603c826c832701dc0c9408980ea02221fbc07b07ed0f5e03083d68497017c125424780be091a124c05f0491053e02e814e829701740a5414d80ba05320a3c05d028d0fd603d83f4811701d4045440f88ca103a17ac5c905e912662e38498892f171c24b426f80f209ba1fcc07b07f112562e3849484ff0d4c13f46bd8dde1b0a356c6ef0d59) (ReplayFast.packedGroup 6 0x36162ef8d849d1313f41e6401180220f5a743c025002e15c41e641e583ca3512742c69f09313a0e2de85b7099d3a06011801718e204d273fc76303ba206a73ec68f0c8539ee2808dca9cf3187c0a3482b8bd615c44154e77890237a62808de89ceb17342f74e738aea025c2164e71873a0fd2737ce6f0fa52b360348acd17470fa41f58ba2959b01a40318acb959a0f945654e6580ca018c7324e6f88ce1f7a589c06900ca018c589816b17b539b639884670e7139ae0c5818902423222734c06900ca12042674e6780c62c62732cb771cca05b4563c169158d39960328b7700c62b2656a816515912dde0b8816f02d62dda731c24b0c4a053a730c06900ce01945ed83071859397e2f98c938e061c4a395cc930e55397639983d50e5d396e2b9823b1cb31ebc17c4e5780ce019416e831c977301940318bb915be05a45764bb982e205ac5dc4e5588fa330429186a90d69394e14b86f68ceb05ac33a4e5189f206fa727c2051c9b0a941234e4b992a326a724c87b10f20cbc43b4e43816e05ec1014cf7838a0e0467b4e3d86fe0b12079c1c901e6053a71bc05d03a2186a1d7c3af0b85375614e824a9a33073c0a74cc589ee0fec6d8446d83f211b429c4cb1865e2712395c7170e56044438f4c9399261d0c08787509927043408587a2989301940ad80270185303e2408bff8bbe170a5fdc1550bbe2fd25fbc4ff0a712fd624484e91b9a134a5f6c35b0ade021c5f2c6e30d32105a5c2c5df09912dfe170811d05f92da62bc85410ab52d9e0b8852896cb136c3ac405180a202825b1c10705fd1fae1c787c58576167a3a5c71d0e4b01f404085730e9d1c7638e87c50ee61ffc2e9832506561e5439285c50fd63764090874b06b634d25aec1f707212d46041807d19251c761a3871c8f0b140469e471d8e3a1e1441d878b10d62d3e2e38b4585b616d2556c4630b391fce23287048fcf118429147db8a3a13c23c2c71d0fcd1e0e70b85248ef71e0c6fe477783ee0e523b8cc670be116d61b38be6892b16d435284948853141421447418252376238ec71d069a17143a085d30bc61bac3ea86968e83171472486970fb61bac663471d8ee2174c1a3877b0e3a1d041a783250ed61e143bb87f31bb22aae0838aa5892e20c635288298de6178a3c2c5c50f0a34d23f9c08300fe11ec6db471d80fa01fc19583250e3a1dac0f68121036d1e162b387848e8b01f403f87448fd715a43f947dd89f613546e547cd8bce18c40d4479184fa09e45b2475396ba09ec607474981021f343a4819d033e2e123a4c7cd00fa0204593819b169d1d1627f81f303751cb6134855c868f020c03f84f5068d149e29387450e4204443964745821a042c3d245278e321d140878752880f32c424b4347890613ba146c79101721fac721828d068e0ddc3b2840716d201fc013815916a205ec5f84407804e05643a4834f0fce0584041807d00fe12246d38db709e221645b488310a0e2d9c71b85d91a3632f420387130d76149a3c8c347051a390c3f5802702b2058405c836f0fce1d943a4881f0eca0d3c058808300fe12246d38db70f2213c4100885910621c34389850703ba1a5c35d8527080e2ffa3c8c08300fe1224278850719791d2603e807f0b8e17245528aad10761f040cf812915550d1e3f5828d068d11d637186050b39102e363867088131b64371434786ce1f9a146ce430fd6102c3a4828d068e0d742048b690fb90d1e3a4834f06ba17142048b690faa11d43c885e70ce60d1c13483670ee11f760138161010601fc5b147cd80fa020403f8b4517ca06845bf46b38d8e1572204c36706c21f32146c07d0d6617a4040828d1892102223ac3670fb910260408083017602e42c9802702c201f403f84891b4e13dc278847509762fd45a48bed17f62fdc2ac84091051312601381610fd6390c205874906ba020c03f8c4916d22d8e5b18489097613c2624c6b30bd2020403e828f045e38f23a4c3670e911eee6ea855c88171acc72187eb08161eec2f485c500fa02046248741059a0a32624c74905b62f9c3ae4c039a2e17c25f3c34d04311eee20587eb01720ddc3dd4b878dc618142d04b818aca15ac41447d58faa219c2b687848fab15942b487868f772e043ea838f059a1eec1928e490ee11eee3dd856d0ed52da60b983908fab0d3c2e2802702c2020c03f86970e1a1224278850719891d3e117828e881702e41b7840b1c861d2401381610162020c3a78b511b4e08023a7c0b906de102c72187490f9a009c0ac8161010605cc0bb8da70faa0774601440b9c861d3c05c836f0d661fac0138161010601f403f834f091213c427b850709760ca44008b691892102c68c4b5180fa01fc5a3cb51168d1e4616a82db05b20bec3c846b3804e1acc0b04b6380fa020419f8b63033e2e625a8ce37170e067c5a84b47968e2f9a724c5690fb9391e23b84288e9f0ca43a746b3810601fc3594e439c863902722c1ed0721390e03e807f0bd206ec0b981bc9c8313e42f54e3f80fa01fc27f81ef037538f671e87cd065e1e4271ec329064a1e6a3f5c0b906ee1faa71dc2bb0b4137966f287009c731e0c24a47eb8f8a1fac3ff83250f2a2e061c881731bb12d1e5c081a1168d38de0cd819d16552d5e0cf8b568fd71ffc3f583290f8938d6028809c9b0b055424084a1099a133c2298c7c8433))) (q (ReplayFast.packedGroup 6 0xf8a7cec1b90376013409c4b6987e62da2669c3f319a53e6e70f85a4970f0afc1a98b869f33387c6ef4f978916170a7cac3811a35102615f84089f2714247754f918d761b727c7c3b71c713e3615f859e8cfb19f436945ef8af617642f74f8b8af61c1a7c4c44f080120c62e88831194d3e1e1db8ca69ea33d447c2ce1f198d3e0e1908a589ed33da42b78567126d3da64fc856912653ca67948f6912513e062bd859c9eff007401883cc9efb16b471c4f438782153a4b0cf43135a0d4c496495f92be15942b489609ef715b469a49ff8ba6173c4ff4f798a8e08ac2a74f778bb217c275ccf611d71391e03e8083016202ec7234f75864a1c8a706c1b91c1a061a7b9c06500c606227b8c3250fa53dbe2e286969edb15042bc855c9ed7225c4c7832713593d162508f45094d3da62b789ae9c6b02dc71a4f6780fe01f40de4f619ec23d961bc8f3b06420cb444f4f619e763d844fa4f6388ce318a7b0c32311653d7e3f18f5d86461cf27adc3c51ceb0e84200495b8af639d24acc9590ace15a42b2895a8e071bf428487029d2b3a546ef497792ee15a42b2897a9eb33d642b3856912b93d664bc856f14dd3d5e28485d70e0d24e62b4856512713d562e6857f19593d4e2b2856912d93d462bf859c94db3c9c192832f13d916ae2bd855b0b5617c24bbca9f0ada25e24acc95914da15bc4bb49598ad615b44ac4f4f8b9e34d27a6c04d01313d2e19888ae9e930d5c46b4f4786ae25427a2c12309c53d0e1a8835712ad3c9e7938a5e9e83013406e80989e7f0ccc4484f3d934e0d4c4934f3b865e0c94198889a9a6b171469a4ccb89b6332a79cc32112753cde195897e8d970c0c36586bd0aa93b7e76f89b893d327a4464835311c13cd61a8835906ae233a52dc32f14b51b7e17686de9e6714242f74f31865e23da797c6f10d8a154a796c5cf13113cae2a085851db5374e35d86af0d4a374a5c2c489170938e62e38e388b6716cc17a41dd83ba0764447404f809e02821d7c1f70a6d0eb61d683ae9e5315a42b389229e2f021c20a49e986b60d544904983930626f478b8a4e930727a44c14f278642282a792c32113f93c8e6e08b8502aa1392790c18f1bdd3c7e22284009e3b14243c14f1b874e11342004f198b0a389a78bc32114053c5622284769e27077460548ab866222aa788cee719a93c165b48dc3198d11e629284790bc53b267828a649d8f3b247634edd88ce14a2739ce731dba3c3e40d83250f913c362e285c90f79287e1a58a1e9e170d441a58a209e130cbc19888a693d30cbc19289e89e0f0b341484f05865a2312781c2310a9d3c0619489a69dff1b043694efd8bb20d8c2f8498393420ca44c14ef39de62692766c7130bdd38ae7668e2a9df715fc66a4ef9865e292277bc21d0a9d16ce2d984969deb03a423b4ef38652261a778c35906a22432777c8ed06aa26b2776c4671c2d3bae2ea857f0bdd3ba62bd8585151d3b9e2bd858513a53b9624685c29dc712340ab8dc09dc3044408788789dbf0cbc5254d8d9b1a062a6e2c34b1b893b7619783210fc53b6e1ea85529db31a943798dde90531a942e888289daf15ec66a4eb3865e3aca52ac32f14a908f61e4823d0a9d34e669c8ed09dab246c0888a7c9da717142e389bc9da315fc713490986b20d444844ecf83ba385a766c34b06b223fa765c6970dd6377a764c35906a2242a71ece3d13220d3c47048e591ca0d641a8890691cb23941aa89a09d8f23a41aa89a89d8b078443b4ec3822207745c44ec181f204ea75fc9ab131a0ca44ed4ebd82223aee41c83250f9d3ae644b88870652220a6e4c34b1b913ade1a5835906a223e275ac5c706b204443e64eb3864a27c2739c7970f7a0ca43c64e3d86aa0d2446f4e2b93320d3c47444078ba2101a3c8c2991c791d4e3c887529c1f035c7074d8580be38aa6a4c4d71b0933ee0698cfa8d07074434140cb852e3522045c0cb0115388e0758e229b57073c6d546e588721b9236dc2a10db51b4603086d0873710c41cd4d798a0a39ca5b4c56516d11ee61a5807700f237123cfc4531af11a562e4834b0dc5190615d83928c4f07cc5fb441385760e5203ac0750ae21e7a03ac07b00ea158c3dc846308261a5436087b50f7201ec03c855e8c330c1c75640f1862e1f8a01cc30702d603c401c8619028e02a405182490c8201aa30cc0390c4e325c674860b0492029430c4eb18b820c726c6c15f1b1a0632757c0df013d3ab610282449bab08246ea4b5780a604ea203c47d080d286650c8349069e241a203c40716ad2fa6199832f1109257e4af856d14f12d5e23e84b08337066c5ab8be89d5713ec2514ea9840a0a8c1224db381b236ca634c48309d50fd62e68c690bdd0e6e1cd840507e932be1088cae9d4f0a8c18186ee96fb05c4066806a8b1f0834128458d8b1a03042c74ad195a205ac5be4ea5809601ca726c5511c993a8e28281be9d33019474c83e707d22f52750c501094d3a7e23d84d29ca708147294e179c2e14a274ec199032d2d260e180d30291078e06481e2833706840cd8b489d13009400b84fb1d113a6e2de84a695db2ba457683e515d53a66032806315b63a5e1f28ade9d2b387c2ce4e938046005c09d84db02653a4618486c29d1f1704746c5bb09a5000e06782970c260524303800300d53a2e10486f6883f02fc059841f08e5) (q (ReplayFast.packedGroup 6 0x2f40348065060e0c0c25c8377179912e641c87bd017a019403185510be21c34389869f0d7612e40c2810709320f9c1bb8ad8897307540f685290ec60f940cfc111093103d625c85df01ea1e3402c87ad00ca018c011801706561c7c66386f30d76067c09d818503aa3f343ce84f7032e37ba0cfc0590f5a331c3748c6706561c7c05f80bd016601940f687b70b2a11dc2bf8efb1dd60c145ef40f580b2177c1bc80bf017a02cc0328063064a0cc43eb87cf0e46331c37586e90de61a7c63386bb033e06640f681850fbe16547378477020e15fc7758bdf162e14a424b80f51a29067e3e7806500c6008c00b813b0e8e061408881d5093214a41d98acc80b3215402c883d033e1eac41985df1ee120ce42a8833033e1eac2e0806700ca0c747b84851831621360c481ed027520ce42a8851109a016441e806900ca134c2838833198d067e4288855109a173c02c883d00d201944078cd10b82134c283819f10671ba46338eea901f16ec66847d38bbe395a3c0c5070e111d5e11a826280b30164426473180ce019437ac5bf0b6e0c7202cc0590fa6019c032831706ba215477d885080b31bd402c81450e6221542e8806700c6098c19283290f56203c7e382cd0eae21443c0871586b63dea37ac855064a08d43d5405990aa0164398832b06621f4c3d5840785ba334202cc85500ce019402c84070f560c943e9831706ba3cd442a8cd50aa22132203c6f5080e06046ec44078dea12ac03280630507061409484dc833f178c42a40598dea2154032806300b20c9419487ab101e067c0c28107080d067e059806900ca008c00b818103da2de417f8757032e08bc5d88099033e2d0202cc06900ca018c56e81631e6a12ac42a8715017e019c02c87d3062e0a0c0c28b79197e1eac197880f071614745e48bdb019e0a5c637850f0a223372141c06502c61bd442a8069020e06045db8283065e1eac203c129080e20ca141c06900ca018c56e80cd1e6a12ac38a80bf00b214745ed81c70a1e07a431b86330c1234943098d4519c60a5c5df8bc705062f2237ac4ab10aa02fc059806500c61bd43988ad115c20cac0b883310fa62eec3d58e5703fa14746d285b9036a13aa37ac8550ba201940318189020e1bd441987ef88fa2a9237ac06500c60624083818b10aa04a409187ab19121d5c1ac8f7110aa019c0328063062e0e2c3f7826305b2087417a86630dea377a79ac06500d2019c5e083d510993bc62b98e9b0a9d3aa610b82748bff08142ff8ea89ddf3bc47774e0f8536383a065c307019527a679a89e8847b15d411e484f8ae2213a6e8c4f31ff1065627c819497df13d46e8465b80ba196a213c1c517dd079606681e4884b109c2f48424a02b0c0c75450138aa238bc6868248a02308ec148500f998634d2694c2e105f503a60748d28913b27c4199889ca01b136c755500b869e1a5a804c4db075d401e8038a9f0ad629ba803c5650ace29c2384c7091bbd0b26148828f059209d2802c07d010610aa801cdcd1b3e108a800c157099e3f942664ef382ae0c72772cfd51dc91c8639f881f065a1f0206cc333065e1c8204ec0d9013939ce7da8e7294db29b47794db189f236c2792ceb91e49086e2a3822b049a086a7d6c5cd1f59009600b802507993ffe1b088989b6336c40614ffd83e20e527e8c3cb1fa138660df81bb01f238627f9c05502710ec624583b09f2f177c7cb4d65822635927e7c56f08c21c0a11fc23f1f9d335e22c8cd68e5b15043964dc984d2372208cc1bf037604647f94ffb8692247a7fcc5151bdd3fde1e18485094d3fd62b7856914813fce03f80329fdb020c7f6464986c619227f8c36106853ece224851c832b06547d94d4b9a9613b2045c04301152b46568816f02ca2b827f7c0fd02b13fb61d08032928b0d5c1a5894497bf2f7c2908bbc9aff0d2c6bf4feb856209d27eecfdd12593fa62e082fa9fcf16f42a74ed38b923b4a7d6c5d71f593f962298c9a928714244a14bff85ba2ffa7edc34d1a55325627c8491032a32547c484ee992b13e47dc84eb0802065464a4fcf98e63f647ed4fbd9f7a3f3a7f1ca310a1228b27f0c39f1fb13f7e05a83729fbb267413489d89fb7046417d4ee58bbe3b927ecc2df05c200ca7e8c3c31fa13f561718fd49f6b019c05e8fb49faf12247dc4fd585ca00ca7e9c44908e1000e02f80029fa304bc7e541e183c23f327e7ca2106ce27d27e6c4610a513f2e5bf82fd05be00ca7e4c155062d3f1e09082fe9f8b13946f184dc9f8717246e44fc183de14ea7dfc055079a04e416e83a29f7b0d8c1b089e49f7702dc1014fb989f213a27dbc3611da12f562308bd49f6b01941b983169f6712442754fb18ad634d25eac3b718a126ee4dd8a4c97a72f5456d83e917a53cee0ac84ce9e6f0ccc4d44eb99e763ae41998f369f5f13fc2f54fad8baa2a127d5c0b506e93ea61cf83de9d673acc194832f13153ace75989a893770cbc4dd4e218af638846ef4edb8af23b6a7d3c32d1379104e209859e8947140c2514fa5865a23027d1c333111d3dae1df84a69ec307543c14f39866621f209fc13f062d3c9e14c80d719c13c967b08f6a9d473ce44ab47718ee22912664c5df1991291e79389ce936b174c3c647719e4a26ca369ca47065e26d2358c7710da5144e05786b10a25024e0498ea29f43119470b4f9f8756) (ReplayFast.packedGroup 6 0x1e923b9c1f707191d3e097874e8e6f1cdc3ca834d0ed51d3e2818f668e930cbc403473b8ae21cea0dbc07d00fe06dc3b087870e91067603e80810e9d066e0cd819c8e7714041e290048e6f0d2c1ab87728e53035c32740d981b21ca4198879a82331cdc77d873a80430d1c010807d0056009c00c8029026a04e427c81189a9702ec041807f1a9533861668ce09ebb15944354f55810e105a723c5711c8d3cd605c871d06dd3c9e27984ee8fef120426a84ce8f0f1e1c43382690fed2bae0b48aea85cf00c401782e69e2708bc7e34e9b8a020f1474d884e9dcb159c34b4ed9805e123c0cb8db69ceb15d463843fb87f6145c2744e67851e398606e809a9caf0d6c34b4df78a42071c0f44de79182119445c4de1812e22e26dfc1f30a6d35de130839494a3181c03549bf937e0cbc52847a9865e1ea2488c911021e23b26aec1ed03192f2606b8bc89a8f17641b3834f18050b3e16782909a63118c4124d17896e0f6a67ec04d0141338611885730521337e28083c5094133767728032997f07240e08ad49817302c6a24cb3890212a62ef8155099d027626d84a8808b011404e4c898902379a637c7dd09f6135402a84a098d3329c23e8cb298630d9c16d8340985f05540c44c2d8a06129a2d4c081056603a22d3c2b304e9156e2b285a70d8e156c2d585a91a2d169e38886e30b4e17c25c1c44707c11d962e386968eb71d943b08f550eb5067659a8b83033a2e22570c16902e22b821e9c06107a6184a610c21704e12f7e20c8bde9817351c1604bf986ba36fa5f0c4db03192f7e2228e74958f021c440434385b60d0a0b6c16d03aa2ddc5634bdb86220e325e4c29b19be383a327c20704f2193a5e3cb29164619345934bc580f20a5413c8ce0907b0c1c41e4bbf81fa056a006c00d00261bda1d0c3a11f112eb66b8826293cf03dc0ae4981975a279c1978980975b0ca4192899e96f30aec2d24b7582aa062a589c12905fd2c3e7ec8033022a0bea42aced9092d21460978cbe909b17042dd84cc8fd70d7436a87ea8c6b18d42a94841886a074c79348098d8a1c423d6c1ed07191eae06b843519c1104e2bd85cd07220d746f587110c0a104a3d3c0571fd91ad65088a6106422752344cc6b03f9172e07280631ab912e60e88d76863b13d463440c78d3e1a2201cc039018e02fc28e8059063a142425c85090e1112e6033806510a10c7602c83250ba2142418e8ca90fbd0c762848b128073031c01c80f50f4e02fc28e806700ca1374271832f064a20243e8831d178a17045bc40c7818e211a0d3c4671771031e01c80c702c6138a078c3230fc5031e01c80bf0a3a03d402c80bd00ce019439e80c7020e215407887e3062e0c741ae85c11bee0dcc41c8bc5093613aa078c5d7020e018c73080f1107212742e58e5f07d20f9458740f18b9637da063c73d017e147402c806700ca018c0c281d50f5a149435a8c671a5a0d742e580f0807302fc28e805900ca018c063818900722b4439e403980ca018c0c4806900ce2b444198e6718aa30c45f08bad109a00e2063c0bf0a3a01640118017034e04ec09c84b90a12399c0328be100ce30c40b1806303160c1c0d681b317f22dd406380370e1512e60118017034e04e409d87a700ca018c423832f097220220d3c059017e14740118017090613d427587ab1cce069c42081330e862f146448f130f2d21060328be1196e06b45df871e834f399c24184f509d6016403281a710821d8c65b81ad17c21cf45dfc167181521060118017033204cc059806500c6062c5e28200834f399c24184f509d6063c083806500c6008c00b884103320d64099818b03aa069c6f085249083120c27a84eb0046210465b8196908301945f08023002e04cc0d681af18162dd40b381c3006e0cbc67947ab890602fc28e84f509d6016401180170a121e9c3d581990266211c1978bc510111eae24185090eaa32dc41983310f5903d607a8e728487090c2aa40f581ea21043d585e116272c4c5df4bc580ca018c011819703da048c0c24bbf80ce019418b4bb7864a0cc43914bb185b20d2c1a1484181ea210442ac50900b1210642a87ab064a21043e84b7989ea13aa420c06700ca0c5c1ae80f510821eac77d884496831e3458bc31716270d74384485580b203d43d38509017e14743d5806700ca1c24428c35d0b960c5c3c6484d8aa20fd23d5c7ab0f7920f61828c209067142439747ab81ea1eaa3d6c509108d1eae05f851d00b2211c3d583d510c11eae2848b130a120de4034806700ca39845ed8c2d0fc60c5c19c835d0cca34b43fd861f19f21c3467e8ce30cde37123c1c4f50bd5172e0338065060a0c0c5e240f580b2019403185df1e1a03d42e587bd0fc60c8c39e84d71972062c70e876303aa141c1ac84f519861e0a2e5c0f50bbe172c02c806500c60c9419887d70f561c8a2e5c05900ca018c3d685cb0f57135c70e8507031607546988cc68b971e34195871e81eb01940318023002e03d42e587ab0e3e04e456847ab80ca018c3cec023002e21422e5c0f50b961e742ef806500c61eac0c58f748f57177c03280630046005c4268f748f3b0cc42e5c0f50bbe1f8c2e58f731eb9172e03280630046005c09d8139097307b40c540f58bbe172c02c80bf017a02cc03380f510c212e4437859508ee15fc2338c2e89731ef43f183230e7a)))) (q (q (ReplayFast.packedGroup 6 0x33aa68bc43f165e344e221843b16722cc41d38d9a9a13034c0678ceb9642004455c4caf84e22c9a647c0cf1a8931ee067837f0532355c60543e187c22cba3bfc16b157116a60b48b208b0313ec253452f82e22c82296c441088610f45978b371a2e2cc21cdc30516550cf622a83e2829b0a540a68b28858703440b88df684db0fa45974183860a081415182450c8e349464b86170012051a079c3051639035e297851c802303cc597801101ae2caa079cff901e62ce46cd801f191e2cd2079c26d16560984594830301e62c740c18b3481e7097c591826d16564054692865904c22ca41bf8e0f1666111c0bc8b8b1b15035e12c80d7164900460088b3904b22c941308b2901e6112c63d8b3284db0e6c0794183839e0a641bf81831572033c33a816b164a342430082c1058a09dc6578b2700f217e42178581167209ae15b8594830703840c1852d00e62cdc00f85ed1b362ce206bc25f1646405469286590c86344c1308b2906fe0a8c10280111672035c59382b30102038403185a9166631ec06140d78022097c5918aa104f209b413582c305820cf42b280d708e903ce070825f1646081412080631c2a2c9c14e826116520a246978279048a191c64b8d87165e004459c82b90296030c675807f00323cd43bf8b1f00e605540794d8780c6038470a8b2704be2c8c1308b29053a08141208d2f048a190c689826d1b0e2ce42ac8dcd16610e6e7fc844d088e114c217806301c2361c59c9005054a097c591820504822cc403d8b371666035c71b8b2d1a5e0914321868f073538de59182050482038475281791a5e2c741228ce91c6d361e15c8d9b08aa00ac0614d2f860203845928307163a34bc0bc8d8690032ce42f686e68497073c02e83090016185c68f8d25001e092a005c0090016398a373cb37096e2cd2261cb1d06222caa218c207053a091a0a6c0e3157200ec0738b2101d62ccc06280b50386059c8168b25029a10c421984c316622cbc12883db060212ac0358cef1001053606280e31572039c590902d164a059c0e1803b00f202dc05a9033165e40bc128830100d61b9c303829f0c3e2cac0a6830b062612ac7cf503381c62ae4075903187d22cca817c031016e326a261c431086610d45988b2f166e130c1ed502d83860a7433a502b82c6059c814c1591639339614a827919ca302a2bbc4ab095a15da708c2b51c21409e30f8c5f06020c4458e816b029903ce0798b1ca04b19d4592502380c6038c061502187d22ccc2958b34a03f03ac6418b32a03b058c0628d45202d406e0cb8b1ea0330adc708c21104e935ce03c829f0c2d2ed659a8ccd157210bc0aa8bb5166610cc5978d4b9a9a320e1f58b2c976b10bc0aa8b83165e10fc5da8b3687470e8c708403580ce35140358b23006a083401e803307462cb2296cd73165a14b47058b2f01c2320c1f28b32977f0184218807b01aa2e4c59a8b3704c22ca47ff8bbf0c2e34946a550178a9a2c8a5dfc1c303822c7458f817d09762efa6c1cb3502fa34fa6b0c3111649352e7058b2f04be2c8c12c8d4b164a2ce480a8d8316552e4e03d83e5165a09845948fff1f122c8406a843300c2071c290861b0c2633a43198d61172602dc7524fff852e3fe26b0c2611652097c12c8d4b16462c9459c90151a1b35845954c7b852e10cc03080d7016e115c2288b37166201ec7c48b21038e1484309863307ca2cb47528b9382c61a161c481e88b973e2470d457782c22c720a5c43f0b962cda024cf89166500462bb8fff17262c741308b290092058c7fc829b0882154418382490c8e192c64b86870022052a024c04918f6352c599404981c23a945968fff00922c8c7fc8399873215443428ce91c9d2e4e59c8fff01c205e47528b2d1f122ccc12f8c7b1646006c13082591a5e2ca45928b9306020e646868eac9fff12ac7ff8b1d02f2056c00d8c7b1666352c802c26116513fe612c8b2499d712ac7fc8fff19d62c727ffc4ab01c212b459a8b37030635cc2968d6b09be140c39a4ceb81c205e40ad8bbf02be312400d8b1f06020ab415c82b3056e31ec5948b2b164e2c9459980d7041233aa7fcc4ab08ae2cdc2568b35163a060c0ad801b191d0dd61c583749f130fa41f28ab9166a35cc5964d4b9a963b3a745c0791d152eee0e381c3166e2eec58e4f7580f201ec5938b31088a3852528c2490dde33e40008a508b9710e42198b311666020c2e54f7188322cb27b3c4e71661032e0658b1c9d9f0fa455c4d5784ee09e46578b269a970a6c2cd80d704b2097c5928b230aa2393c1f28d25165a2cd432c8d73058a0e245904c5198a2057c690c4bb166931466288ab9199b05f459a4c5187d22cd45998bbb897611245dac52b0a392e6e2f68b2a972b12fc59a43998aa20e6422083d69717131c586c5ed166d26466ab84d2811b02340df4807900e2c341f48c50900f0f941f38b148c93201c3248331065a2912324c99f066626ca10cc34d05b608622e1cac9069a0d4c4c844bd97162e5413c8b9a896712f425985c2898b192449883671279130e26184c519992bbe577816b17752dde0668d2090bb3f5442e4ac986a20d5c1a5893c914b1414211489b82e205ac5da48079172222419788a49003059c0a647a580aa04ea3d0c3551d9d1e6e7ff889a8f2b352c061416d96ee05b456447878f420cbc40047498e92) (q (ReplayFast.packedGroup 6 0x414592801303962cbc58e833f0866052c70d8ab91642353c361433f83222cac07e8d4f02a62ca468484268323054c5948105164a004c58e83090321054e0a98b39020a2c940098b1d03920a7401382ad0b12064c81186751571064e0a98b3903962cbc228845708962cc459b8b931665064607e8d09020a2c94016819303223a920c9c1cb165e004c58e8023004e10bc21980c31666039470d8ab91d222c8207ec153167204145928013163a072414e80ef05720acc5958b27067e03f40c94153820a2c940098b1d0392072c597829d0aa211043128153165234242d3830907ba2caa0a9c62503962cbc0828b2500262c740e480ef054e0aac5938b2b067e0c240a986da8c4b072c5978105164a15440098b1d0c4a0c1c259462580262c740828b25060e169e0e58b2f0882004c58e81c9053a01dc0828b250aa21bba259c1cb165e004c58e80ef0046009c06280d501862ccc2248445166e1a0c5984105820a10de6848e0e820b063c21b8013163a041415782b505522c9c5958b29060a0642082c013031e00b4082443783962cbc009802d08822ce415b810584a20b942488104884f004c58e81c900ee0a74077865b0bf205a4675419183962cbc0098b1d00ee0724077829d1a3e2cd42568b370cb6058c02e861b0cee18543148191067e35d40cc842706f235a4590440180260c1c58e43dd85560ac45948b271a123a2a19ecb2b1c2a2c9a122c013163a008c0138244839700bc0e58c9a848b363c0758b2b1aa60c2459241cb83960c040098b1d005a030412881cd860e2c920e5c3dd08a62cdc0098b1d085e07442238b3301aa03bc14e844d166201ec32d8163016e006c039877e820318946ea40f3802603ca07ec62b1a4a0824074c3090489004e074801316720adc59282b916560acc5938d9501d2004c59c80fd163e0ae459582b3164e0cfc08080ef02a7072c3214013839a190c074801316520aa459282ab16560a9c5938153165e0c0c36d41cd81fa2c7c074801316520aac59582a7164e0cfc08080ef039718a40c9401380262c9407e8b1f01d20ad459582af164e0cfc1bf8d090c9e398a009cd09020203a406080fd163e01dc01781cb166e110c0098ab9039a326c59741cd9a121544729825f1645004e080805f01fa2c7c03b829d0c2e1a0430d8ce902a62cbc2a88e4d0dde004c002830107ae33b4255816302bd054e07480c102a62e546c54153805e054c1f141cb805e073421b84411666072c59741cd80be342408080e901fa2c7c03b829d005e186c67481cd1656040407e8b1f00ee03a4060802f1afa169a0e6c0c105622c9c1048e4d1afa2cba080c0e9018202d407e8b1f020200bc0e681c1166e2c840088ab91afa2cbc1f483e720422ccc5968fd3083236da0e5c4c718f103a619e80e907ba2cba074c1cb1662278459c802700460cf406180c501d22c9407e8b1f02020a7401785510882172c59081c10c5a10020e5c1cb165612cc0ab8376896712cc597833d1b1112ce4f08b3901d22c942a884b293c30cf40e58d0c8967009c011833d018603140e58b2b01d22c9407e8b1f053a10e42598b370c5a0704454c5cb164118b603b86ef06023142259c077039a353c377433d81fa040419e8b2f08a61134278433d89662ccc00d833c896718b42598b27085e02dc0e58b2b01d22c9407e8b1f053a009c2238d6f08922cbc59c8b370aa20734745462d81fa040406a8b3308921114278433d816e0fa455c8ccd00e5072e19e862d01fa2c7c0168ea5039603bc19f81928803100427b84ea867b0cf407e8b1f039601dc14e80e9164a017c2c480af0b2b10bc2ca45898046009c06280d50186112c599433d8046009c59c833d018a035481780c2867b2ce407e8b1f039603a4592805f00ee0a742c4861b0c2e33a4340833d09562e2c597855107ae004c681433d81fa2c7c03b829d039603a4592805f0b12186c674802f067a15441ef8b2e867b03a4592802d04ea2c9c6ea83010679169e59785511d4d0cf607e8b1f01d22c9414e802d04ea2c9c181833c8b1303fc07e802f088610dc2208b3716662cbc6508c78867b072c02f8077067e37544f08d250b12185a074cf3506222cac011802701d2031406a80c31666112c2248b0d167103a619e8b2f00c203f458f8f3506222cac0e5830100ee0a746578b3901d22ccc219861b0cee169c1c08f891641169e0168d7502a3169c59340e981fa2c7c79a830106222cac19e8b2f195e2ce40a881570046009c074844b1642030c1c080eb01ca2f6c55c8171115a0f544544caf80c2072c03b829d0046009c01684410c3619dc300902d166640bc0618e1b01d62c845948cfb070209dc6ba8caea05f2ccc2248b0ca05b0964767433d9e6a0c445958157005e0cf41f18b3908a62c3279ac02d04a13a9613a8b269cc70954591429d853a398c59c82a11a6e2c9a731ce630896115422b845116662cbc59b8b3117270fa45c98ab89cc70a4c2c8429d964a0a745938293096700b413a421582c6056a109ce63042608542598b349cc700c41ef4d6180ba017c6b08b1c9c6f2c840e18dab028e2cac1808faa8547073c02e80d50c0e002430982a305322c94707c257165137de01d8cf584a62c8a161c37901aa0e2c59081c719ea0b0a6c3c2571649355e22480e5166a14ac23b4d2f9c162cd206ac0d101aa) (ReplayFast.packedGroup 6 0x85619f8b2e81e72cbc08280c1017e02ec0088ab904ba095c5918b250076085459c8e4f0c9633e4343860716fa2c841f48b331abe111459b8b310da238bc0798b1c842b004410a8ab8820b004455c8257164a0414597829f8aa22ce410ac0fd2061041610a81051666388c63f8dcd053d04160088ab904ae2c9406a826b08a6115459b8b39054a0fac596839f07be2cd425f8105163909ae00883991571085612e8b2304ae2c9410a82cb04d62ccc1538b2f049603540088ab900b610bc229844d08aa2cdc5988b3900f60a941618b2b1b0a349480a42a784ae2c94165826b067d08560088ab904ba2c8c12b8b2506ea03041358b3304da2ccc06a8011157200ec2298455166e2ce41528b35054e085433a8b1c842b1134598807b08a62cdc21780111572016c00582a7097e085467643dd82c6012e0258b1c86eb0524599801115720dd4597839998fa320a1bac149067f2ccc15cc0111d9d0aa68158b20854f071c0e88b21163a14c4721429f8ae210aa125c0690496030a135c0fd1672154459784470d9a092e0158c9a8307058c0ac417d8536185a02ecb1f1ca2065a025c4bf02b500460088b2100962c7402e81c302fa2ccc06a826104b2097c5948b25164605a47ff8389060e3ab43238d2519d2325c31c8659028e09ac162800908be186a0bed00501fa2ce40258b1d00222c8407281691aae2cdc221825f1646070c02e80631a123ffc12c8b25060e3ab40c18d2516563dd430b404b849612ac0258b3304be03f45918b39166a05f425f8d63165e09645968399164909ae68486848097092c0088b210096071c0e08b37163e131c5978bbf1ecd092e0058ccd02b5012e802824b1ffe0aec0088b2101aa1164005804b165e0e24135816302fa34bc0f48b370a7618cc21a829f07b605845988e2d1ac20e34406429f80222c841c4816303d218cc7ff82bb02aa0a7c309805f1ff10a7e03c8811164e0a766de838c84d7002c5ca815a809700445908bbf1662002c1f28b2d00c6012c7f6843300c203541c48b3502fa097c0ad8b23098212d45e28217164d092e0088b21001614846c18b36848b071c59041cb83a2074c261419196ee3a7458f414b99ca2c9a07ec0fd0295053e2a68262829736b459a844b08ee2ca4684852b0a662cdc5908d17038e09ac592805f0b220ae41598b2b164e0c0c37c8d728197032c55c414988e613f423b40fd88961342079c00b0956029e0ad817b1669012602d8c5f0b1e2c9c5918079053e00ec67640139572029c05580ad009203cc00982ad1abd03ce0058029003200ac0418b310872392c597404980ce4092009cb2115722ca42ca82b705722c947488b2a8017072c59780fd163e002c21f84391ece2cda005c0fd163e004c58e829d01de008c013800b166e052c0a780491672064422b80c301e62ccc70d8d6701ca2c845948ab902ce2d22079c14f00162cdc0c880f30296004c58e829d01de091459081c3029109160e58f89165d01260e58b2f05522c942a8800b166e053c079814b00262c7414e8023004e00340e180491641053e0a582a9164a002c59b80fd163e004c58e829d01de139c598807b029e091459c82b91656073c6a84245829e03f458f800b166e139c598814b05522c940e58b2f00262c7414e8551049619fc595855905622c9a0a7c0c10296002c59b8013163a03bc05180d51a122ccc5948245055a0a9c0a78b39164e188434783dc82970aa4592800b166e072c597814b01aa34240798b331652030412282ad054e2ce459385511baa39f41ee414b83962cbc0098b1d166a12ac0058b370046009c0a581c316420cfc024cdb500910cfe0608e308297004c58e82a9164a0c1c0098b1d166a12ac0058b37053a03bc19f814b167206441ba85a90cb5052e1548b2503962cbc14e85510dde002c59b80fd02962c7a19fc00b166e03f458f814b05522c940098b1d00ba0a7430b8d25067e2ce41598ce3164d0cfe0e58b2f053a154412442a980162cdc19f82af164e0adc59c8079053a0aa45948d0900262c7402e82b51656073c30e869307bb03f458f81cb165e139c3728b30867f0cfc12c8ab8867f072c59783e9067d0dd622b8e30867f002c59b80f301fa2c7c0098b1d053a008c0138b331b6a112459080c30386039455c816709ce2cc403d8d5b032700f401d90171659052e03d8f6681e7008c01380c501aa030c2248b32801703cc0a58301005a002c5928151856a09420a5c00b164a03cc0098b1d03a2072c59784ad053a03bc21b8d1f020301e47088b2681e7002c59284371656072c59780ef00262c7407984b91a0a002c59281d1095a017414e8d1f1ae62c9c1578190801710040a58b2903962cbc0a88b390aa204040098b1d03a212b414e80ef0966002c68f410183962cbc0098b1d01de0a9c1558b2716560c2408084b882a3052c5948013163a07440e58b2f095a0a7407782ad0b12064468f815106020c2459083751655064601680791d4905460a58b29055a16240098b1d03a2072c59784ad053a03bc0a4414b80262c740e881cb165e12b414e80ef1a12052c55c80111642064459c8151029305a40a44151805a01e40a841919a12004c58e81d103962cbc256829d02a71544006414b9a12004c58e829d020b074433a400d9b7600341eb40fd83222cac0138153165203f401181930186))) (q (ReplayFast.packedGroup 6 0x73c00380c5060a032a024c00d163a2cac0e78007018a02cc0088ab900160c040248b25014e01e403d8009164e2cc410880ab165a1e9c591804b1c362c840b380ca8097001c008845904ae03b400380b70b96012a065c14719de3512055c00700222ae40558b2901d60fac59940ab814e01dc58f80090602003458e800700222ae400580ab1c362c841c18e9d1a2903060068b1d039e001c0088ab900162ccc70d80eb16422ca418f83830321029e0068b1d039e004455c830104ae17e4594404b98fa2cba024c00d04820c5a006c007001a03ac599804b00222ae459a84bf04d9003602580c116520124592804b095600346908b36801b0a5c003843f001a071c454400d800e03140088ab9053e0032024c0a7165e2ca402480111572002c0ac831116560dfc00380c500b609545918b351a7e2cdc21f81cb178a2c9c2f690191671029e005804902b20c3c02585df000e02dc1d58c9a8093012c060804b02aa058c6288b3700222ae45948007018a02d40248b2b04aa317c0a58b22809310fc00380c5016a004455c81d30091012e00380b30162004455c800b02c2056c0258b2f014e2ca40658b2506220c541878b2b019a2c8c10683a3067d03360b1801118f62ae2065c04b165e004455c829f014e2ca414b80111572012c597800b02c2056c180800707ce09245968cf90c0e4072053c04b165e40cc003404b8016001c05b801115722cd41508d4d1706407c07640078016001c597804b019a114c59b81c703a22c8458e80cb014d033606580d51666001c59780111a962ae2065c04b000e2cbc0658b1d03a21b9a065c00701832e54597404b81aa2ccc0088ab91906001c597839f01822c9c0408007165e01a40258e1501860f8c59582b31001012e0088ab900b6012c68480cd164a0a5c0038b2f089a2cc42298b371c5a195406a8b3308aa2ce42cd82c506f2030459380cb1bba2caa065c04b019a2c9414b8d0900222ae402d8007165e11345988453166e38b432a80d51666115459c859b0f21030606a8b330196001c597804b019a2c9414b80111572342402d8079041238cc32883eb165a0e7c6e68d9b19362cc459c80c10ab22f24137837906c2350c59540d581fa001c597844700d2004455c804b019a2c9468480d501ae38545938c7f165a00f40a186910c12349403580f319c5050e0038b2f088e326c1cb814316622ce403480d501ae3854593855901960fdc201847281ab050c598807b000e2cbc22380cb00d2012c0668b25052e342406a8e8b02a60cf206ac04b019a2c9414b8d0902862cc403d80111572016c065861d0d262ce46dc8655000e2cbc2238c7f19362e0c5968397166a00f425f8ced163a058c0b380d51641054e065804b019a2c9414b80111572342402d800b0dee1bbc0028301061233b40c18b1c81af2cac22381cf03a6071458e8b371642131c06b4143800e05066e68b2e81972cd40038b2f0196344c59b40cb8a5a2ce40038b2f096e3892055c01107d62ae2003c00b000e02ac06581530956056c5da8160800f002c59a826b000e0c040a08b1d02c2056425d817b048a2cda0a0c007019a0732079c3010016058c0a09028800f09ac15c8b3300222ae402580cd164a0a5c07e8b3907ce2cb400380f32026084a079c163001612ac0a180f2800f033459282b9166608540088ab900960a5c1248cf90c0e192c343826b1a122cd4005806b000e2eec1eb8b2109560a8458e81d1166e112471842a182f6056a135c0cd164a0ae4599821500960a5c0088ab91a12002c0658153095605840ad830102c6294210ac5510495054e0a98439087e2cc410a8b3682a70ae4599804b019a2c9414b8d0902a6092e07e8b38842b0ae4599844900222ae41f390211ee211c2065c04b019a2c9400880ca81e7056c58e40cd80222ae40798b3304da03cc59980cd018209aa082cd2f166d03ce06682af164e0ad459582b71672012c0798b2f1b9a2cc42ac8255164e3424591837f0c9903ce079810504272f7c5984105819a0abc59382b71672156407982b5165603040258d09057615345e38383058503ce008833f1571033603380cd1666341c598810501e62cba082c0cd1666019c22380c30056367a079c0cd166603cc59b844900222ae4810847681e70334599804b001603f459a8b3901e6072c0e381d116422c740bd815881e70a6c1ce843900f634240088ab900b6002c30b868101e61b441eb8b1d0aee0c445cd40f38536342403d80111572016c30e86931b7219543038255164635140b1852f01ab0a6c2998d1d06f20b142bc846f08060fda066c0cd05722cba066c04b1a12004455c805b001609546978b23166e00ec21a80cd1672084c14d82510602072c59a8dcd166201ec2fc83dd19d9033622a824a809703cc5998b29019a01a4082825d04ae2c8c592804b0c0e33e42188e4f164e2ce422a8d548097004455c80d5001635140b1816b00962cd2079cb29019a01a40828011157203f42238b391aaa11dc59382a104ae2c94104825d048e2c8c67c803b0c0e2df41538b20819b361c10a80f3165e004455c80cd16620a9419fc3e716590a9620c8472819b0854079801115720a9406682c3964211dc153c53316690a9603d821501fa2ce41528b2f088203cc08280111572002c23b8b35204214cc59b8b21038e1bbc00683010aed) (q (ReplayFast.packedGroup 6 0x171476542b98036325215bc3491fe1036606c8720856705ac183870b014a348a157c5b91d6102a640380a9189d050e2db85bf02850aa67be8d34854315cc6d041a58a12397a044c9d713b206944e58089138614242eb8ca8853f0ecc5f6423985a23ff2044c29f11d2365c4d789d9034a272c4eb84650ad60a7c47487b30f6a17146ef86eb0de21bcc376867b0c0a1aec29185290a0e071c11c850b04ee04042d28fd70b06034c1f98615081e375c30883b901110a7e4eb829f13ae0abc4ec85c5054226bc2b582a91d950a862e682a10bc61ba463385f109ee26641b38bfb13150abe15789d90d721bb46ef42af834a272c44981db1dba275a104c57f04110aa60cc8e2a820315ac08042a79dd61c4c35d84670a4506960d289d8854b171c6f242a389fe380435f41a5834a0a8628389d707ea0a7e2bf89d0853704f4277418d8246063214bc4db196d0a5622b859284ab0dfc36c41a584aa27644eb81a51ea22742137c57118d509b62f88cab0b4109564eb856b198613f44d7425389fe36fa125c5e516f20e520d2c9d704a611640d2824b04aa07dc76389a913ae14d426d89d91da63b2c2cc8cd506c2266212ac45913ae094c29c424b83de2fda0d2c459112606944dc84fb0a72276412581a5137213ec4eb84590a6a118c4d7825513b213544e185d7201d0956474835b04d9094e27e8463135d0696449845913ae09544d784fd0a7207544ec85cd0bc61bac376862f0d3e094c2e3810d04d6125c24c892908f60ecc2ba84eb085a063c04281a484db321c494426b86b615b4380425588c6275a129c8e9049707cc79b424990523e1a11cc2390e01091e27d9008848b175c23e84af0d5e3b32054c0a918a508e6494834d133108562b982cd1a1d084e2b28e2084233afc10889f3065e285a108c321064a299a107c20f153a161454f420f8af615fc54d420d8a8216142aa42098d6216720fac4cf01ee3cea0e8c2d906960bd20a8c15104c5073e283831c839b09a46e241cb99b217d20b3c167038633ca087c10b021e241a073c0e70d11064e42182e509122fec6f184f91b9a065c27841918322233c1a488cc83230d4c1a688f883070d6c1a7894c808701a47f04041806e01040218af082fb0074016813482f702d40fd40db81b6027a0bcc179062d0596134804a80e307d4038415b849e0db47e4415387aa3cbc663414d8aba102c1a0414b9b5208ec01a414387560f7a02dc23b0bd2016c0a0c7af05f904165368a46820311942ce40fd9fb20bf2079c3c71d4103b62ba829081d313ec29e40df88c611d206bc02f003e04ca06ac97b12de11944ae40cd9236042c4ed40cb81962dec0b78ade819705940b58ace818b16e42e0831a81830f542ab40ad8b923722055cb19163617b458440a9900e0fac58840a795c22bba046c48119bd017626b8dca80b70f0c1e5849f1f95012e2b28f6c809315e42ce40358ae6153a009c26905b60d9c1a683408023140c7a2400f869a2652006c23902620bf2005c0df01310026069817c800f1e6c1b183671141000e20d87f1003e3c7a000c00d163a004c1cd8009164a003458e80111572000c59081670002001c062800b006a094c591803b029a01ac59386070422187c00782d11c2638da01ac0110006000401a8006802700440018001000e004c01acb2901da0a6c125401380122c94000800d163a001c0098b27029a33d2009c01316560024592800d163a004455c80031642059c00380c5001608440078b1f1bee1c2a009c00701d62ccc0048b25001a2c740088ab900062c840b38001015a02a40628df700d6181c1518e78801f065c65184f901190026001800b00ba003458e8307000e004455c80031642059c06281930e15000e0038e1b00222ae40738b2904da000414c8b2b052a2c9c14b8b250152003458e8007018a02dc05880111572002c62f830b06263e7c0b584ab006a409c3034001800e0004001800f1c35000e00080110026001c0768003166200240a04003801a2c74008843d0876000a009c001000e03ac599800f80122cbc21a81048013003458e8007002210cc220843f1666386c001cb3900262cda000c00d163a004455c816b009200240008b250202001c06280111572016c0558cec8003004455c800d163a05ac0068b1d000e03140088ab900b62a840078b2900960de400086070c16183405386390c022c8416082c503862ddc2b6861306b601dc3e64001800e03140088ab900d601240008002814f187c0068b1d000e002c0f88d812035012e0048fdf000d0126003800d163a070c5908e1b03a22cdc0088ab907d62cb47c48b2f0f3e2cd2001c00f1652003458e8007018a02dc0088ab900b6185c67680031a4a0014255824707aa0f82007c00d163a001c06280111572039c59081c30ce9002600380c500222ae402d800d163a2cac0e780090c2e349468286130c66181c02480b700962cb40538b25061203a4060800f07d2346459784ab1a99029e0088ab9014e02ae01d8e62814f003458e8b2b039e004455c805b000e031400486228097004455c803d014d00260248b2b001a2c7400380b300222ae4005807900f600040048b271662012c591820f0f4e2cb405386070c3e05ac6d540a7800e03140088ab900160fac0358e1b0551012e59580111572003458e816b00222ae4004800d163a) (ReplayFast.packedGroup 6 0x170c73285a90b55170e05981fd0a9a30b22cdc1d11bb200e22c7c1d1029e019c0318263043a0acc11a8038843b016403280630e7a166c06541d180b2053c059806700c6163c131821d03a20a0c159873d07c604bc0fe8bb90b37119c43741d1820e0744141c0390252138c14141d180ce019418b87fb06ba08043e985070f7a074432e8c670be61754430458f829e01a403380650b360acc240858f01ea134c28385a90b560cc45a045ab80ce019458b87228b530cac192871e8b1f0acc05e80b3025e163a2d3c7231cde2ee22cdc14f017a02cc01c812f0252163e0fe8394829f053c03380630eae163a2cac06900ca32a455285071d3d163e05e8023002e04ec2c881388b13019c03283170402160e1ae8780829f053c05e806300ca06140f681d50b1e062426e806704c615342c1823500ce01642c480650b2a141c58b859b1d7a26d423c459b8e8e0c943a145958b1208042ca83250b333af43a345958f1a174c2f186f30d7614a423387b6829f163c034806700c613940a7458f80d2019c031858f029f053c054458f8b2602f4688858f0e56160c7438e890bd5164e05e806500c607dc0c2458f817a01a403282fb072a17042dd81f7132213822c4c0bd00ce018c41c82630a9a163c68887630b1202f401180170eee04d22c7c06900c6019c131854d015202f4272858f0ec616460f683948b1f20e4034806300ce098c2a680a9017a162464683948b13160c08882350f79160e0348063159a2e9c5d283e7159d156e181855a8afb13641af42b389ae0acc3ac45778e7a1ce477d873283d714842f141e39a820e4201fc03f03c5079e03480651d1d028e0f580a303cd12ce2bf8860840702f4032806303da080a20fc32b0fbd05be03283e707d205bc259849d083e2dea298c3eb15b912ce034806500c615642998bd287c73d7c3de436f89b60d7e05e806500c607dc0c543278b823aaa17bc4f50e690b7628a8bf481db025c07642b382520f8a101c12103090806034806700ca0abc6e041ab825e3fa461640bd8a6239cc7da820303560ca405e80b300ce018c11a826305a61f5c72d8ded198e0ecc58981070dd63a143e741ab8a623ed410181ab1ce602fc05e80b30fc60dbc3fd835f0aba156c1f383e9056621841ea884709b2153402c8fc71cfe11dc1008c008567019c0328577179506ae7da81aa850701a403280630e7a211c43083d5162205ac5ec41ab8a62019403182030356062a101c20306520ccc39142038fc60c9c39e41ab83aa080c739806500c606240f781290356145470e41ab820e14c414182b3020e39cc29888470ec620e41aa847d092e376c34e86a70f1219b431881ab046a1f8c29880bd06de1fec1af8c6104fa3042159c1071ce614c405e806900ce0194031810305ee0dbc14187e3108e1fec1af8bf1182212cc5848c23179e00ec1594283865214843e887ef0f9d080e739806500c60a0c7358531016601940318203014e1cf419487228507016405f80b300d2019c0328063055e1cc416e8bff0506147410180a71cba20cc62a455d80d2019c032855c8aef0c1c60f455d907a2f322adc06700ca018c57c830715b114c629887971f6a3c3a298c2350a611566032806311362b6c2a8c16915d114ee033806517220c1c5bd4535817e02cc6b645319b321f2440d87e9102e174c19587271f8e1d341a78d350aca2052141c0b300ca018c64f82010506062a024c565009114be46c8359125514b626b80388a4317442e987d089cf0d341a788da856304a46f6416185620582268c57d08ba1672263c56b1559038607083948987021c00044c18eba15ec3b044bf8af6156a25cc5df099e3a0c2e084b88977319425344b99f2e337225ac491091e00ca259c3d5188912be5ab87a50a9d12b6256835106b22412256c99f06aa238a24ac34f069623b2238c46d07af0f5c458833113550f5e19783d688db231c533832d13b5117e62f826288af296c4e441c3997e2b8c0e18ad2839307245de81c1176507260e481c317d50a1e14381be88ab3ba45494451998e370c0254435886a3242226c34b1199112e24484cc888b00045cc827b173d110e1ad8940888324ec496832311010fb60758476818f329c06383ec887f15ac37d443d99be16f4427443b88ca169202ec48100ba135c18a83a3073e128221cc5650ace26c221bc565011110665f48418886b3f947414433818a0ad4157442f81723f5421744319e622372103c207040a3072217c5df19ce2172213c0b906e5106e2408df08217106c488810d021626f220dc8bb10f6044444b4419933a0cb4451440f9f4a273a066c0cd118d06863b286b70b8e0edc23088350a5206845f2440b9c92102c476833311c1102e7248331065a2432200ca490b0a292a1fdccbd1a56141c79043f784ae34dc14443f593021dc21f1c0f51cd10f861978a5c87bb26ac1ebc33311290f1e25d8daf1bdd0ee61b08bb082c316ec2e08ea881ff03fc0b04197832e13ba1d5c36719790df61be84788747045c0938032873715b47c6420d8baa08321ccc5d71e650e0e1fe8ed886eb07dc5f042b9805a0ae21b1c4391ce10d062ba8cb4867f09dc2e1433d8a023daa18fc4f307f50c5626b8cb2862713f4236431189ea373a187c48118dd0c2e6528fbe8613173c7d843058b8e1252162c5650b550b0e2b68b868583))))) (q (q (q (ReplayFast.packedGroup 6 0x79e00b8da88397005c3ca41ab802e2c3a0d3c0171b61062e00b8fec82df005c11f414f802e3f620a4c0171fa1051600b8fd4826b005c70a40f5802e332a078c01718e5032e00b8c768187005c0614033802e00ca05fc01718c902f62478f1e816715d404b828e80d30284028804d094d019e197808880cb005c63a4063877e333a02cc5e31c3e131a01ccd410d7d00961f38c288047150476d4017817a016405980230a0600e40f985eb002e04bc0d5828705fd005e0a480bd00b200e40f98023002e03d401282828073005c0a780bd059a03d415d80390e721c6c736856d1f32169201cc14f017e02f41f68023002e0164033806500c60cc4195802507160c5c3c68e6f025e032a012c06500c6029c732849d02dd008e07a802309ca053c05f83ed00b201a403180a91d0e31c40124023802e03d401180390506016405e86bf029e1f4c6a04039802e03d4011814f017a1ce4166871b0ada01640f984ff05761384397853d0ba211647cd85e28047016405e81f309fe17ac74380bf0166080c0b7401780b203d405e806500c61cf409a8017004604bc0a284e103e6029a011c13501ea1cf402c80bd00ca018c5688e6503e6138a00bc135108e053c05e82cd0f1221bc2b680f50e7a016415d806500c6008c00b80390f7a07cc35f80f1014e0d7409c849d0bae05bc22c84b304d905be2ac806900c62ee429883e507d62baa09ac14f017a0b343c4886f0ada03d415d806700ca04d41f1831704020d7428384b3039504d607a873d00b202f409a8839028a13fc0f985eb1d0e15641db826f105d051607a873d029e02fc034806500c60fb427280a915a23a1c7408024826b01640a780f5017e32ec09783ed043901660a780f5017e01940318023002e05140b781e70e7a21bc0c581eb026a029c26a805907da069a0f3c16f046a03d40b781450fa60abc39185d30e7201a40328023002e0bfc17c81350b76079c3fb850719520162157c16f028a1f4c0a780f5017e01940318023002e062c09a81eb014e13541f6832b0b4d07ae0a280f50046005c0b7818b026a1204059806900ca07f44078990831702cc032806305f62b447328d6b03cd05be00b802301ea04cc0b780f50506005c01180f502660cc407a814f017a019c03285a91cca062c3c64145856607ac0328067017a053c00b802301ea051409982af1cca0e2c18b841e856707ac0a282af029e0aec109833101110abe0f580f5028a0a0e141806700ca0c5c1ae80f50aed0a0e5db871e83d7005c01180f5028a04cc0b7c7bd01e303d439e814f017a019c0328e6507160c5c07841459bb2101c07a814502de1c5c0f586ed01ea053c05e8739059a1c6c2e2826a82df051429080bd029e0b3419587470eda1c543ef414581ea008c00b8135017a053c034806700ca1cf442387e3028a0a0c27d85eb055e0e2c159835f06062f0c0b78bc086bf0acc032855d02de2f3a159c06700ca018c2ad8ad6855f03d439e8145017e02cc0328063014e1274298820384de11ca0c5c38b062d03d615780f50316053c05e82cd04ba0acc101835f1bbe1bac2e2836f025200e21b7c8370ef21d442b6900b0fd9080e15780f504050ace0a7825d017a0b3415780f503160acc101c20300710ace6ef86eb0d3e1bb4159810706bf0bfc01c42b38b8a37f4422877d04d61d52157c14f017a09741578d991a822d72157c18b01ea0d7c6ef86f10c0a053c05e82cd0b26041c1b782bb1d2613fc15788370ef215b42d284630bd615c441042af8de21814375869f017a0b346fe8499108a1df41db856d09fe0aec2f585711056208c2cf8579104d03d62be82b30316053c05e80f5059a20dc3bc856d055e1e8c2c48eba855f0acc10187d30ea21f3c1ad81d18ba634d207ac18b00b203d410185cd0bc61bac34f85c5029e0744233825d0ebe0bfc08387f50932402c1d985631cb107460c585cd0bc61bcc35d814f0a46141c0f3825d05f103d6159818b029e02f4033806500c6008c00b82af027606140ea838b062e03d42d685d303a216643c640f580ca03d402c806908f2141c24484d2855f03d402c818b017a01a4033806500c607b40c2810703a211ec2d684d30a0e1c241ae831706ea0c9415741d190aa062e0a782bb017a0b3443787890ada062c0e88f0d0f7a0d5c29684d900b2119c412452d80c601940a780bd0a5a14d40f68185020e20e4166878903a21ef41ab8f0d10de15b43bd88468a5b07440c584db0a5914d63b181d10f7a062c0a780bd00ce01940318023002e20e409d8111030a164c1c58059062e1f8c437853508ce14ea0e8c14f017a21bc16687890ada097415d820316261d8c41c81830eca1b54259859e8317053c05e886f059a1e242b6825d00d20194031818b1ee607b4083876306b6074417c8b130b8216ec41c84cf108e163e23e82a486eb16543ef42af81ea01643c685d30b2a1eda0e8c35f017a0194031879d056600e20a7c14f029302fc0598473029234f20a7c06700c6053c0e8858f0b36098c6ec8063017a0dd427d806700ca0f8c2a682af094d166e03180bd06ea13ec03380651bb216a4131854d094e0abc5db878c8b1f053c0e880bd00ce018c01180171a220dbc1318235026514c6034806500c63a645e9853117ad07460a7806900ce019403181d10b1e166c15984811bb203d4269850704c6) (q (ReplayFast.packedGroup 6 0x1b9c0ce8601007e1b3420bc5d303470cfc69a403f833a00fc15881c70ba617142f186ef0dd500fe2e986f90ba6178c37986bb0dd61a7c33d81c704ee06740b184ad03461c2c47283b7007e12620d1c909134900fe2f287e708c23f3420b81a3007d1c2e2b987828df334d42b383f4838f15cc720403f838e00fa02dc32900b51bde2b4892a8db30994228464b8af6131a2cac54102a5016e36c85d3033a165402d85c50bc61bac37781910c951bbe34f87250476396c17c82ff07660b8416f8107024a00cc24c83c114323b9451e405b8b2a1b642e9819d0252003402d86e7832234d22d8c3c505ed016e00685690d9a1dd4079400d80b61c9411d800d0b623fdc1e5814e8b2b174c19285e30de21b142ca46e58af6016236dc4ff03de048c26d8e0c8db3174c0ce83250bc61bc436286010b2903ce07982fa8da3053c17c46a789ca3cea199c4611361043e770810f114d046e096811b03cd06760ce833311391a0611885730bfd19fe4f789f3198e15942bc84510de2099430287c5051513161aa835111b90cce0ce83331bbe1ba4633867f0d02131415f8212898b131476b46818da2278a33fc93113e627bc35389dc8667067413b85cd1bbe1bc4374860518ce19fc19983490d021b4650783611e3119fe3e387cb06d227ca32ac35106a624721b4c5650af6084c76b895b108216720cec655065206742e983690cfe192e69a82438ad215944aa419d865206741218eb8833b15cc75c819d046a00341e583c316fe192a366c5690c2f159c4a7436986523ae40a483690c2d1a062b28d3486d30524121c2350ba6178c3748c670de2181436286eb0d3e09dc2b982430d023962121c5d3149a200c4028a4904263b5c4ad836904861eac02446c388ce012235bc5650d6b159c521464f8c9e269a357c87f06622482353c26908a104062bc81008d2715a42b389328d0f0d541a488ee8b0f0d541a988ca83bb077434342438a82161c12145ff85160a4462f8bac8b2b268c4d380231355156e427873b0ab63a6a006cb7f029600d42df800c831b136c0c6430d869a165215cc02f057103fe18680fe867b121419e405f80be17fa067c0cf18151a4631586b480b71c9402d414b8e4a052a011c5db00451a261ab89308d0f3b1447346859bb2015407d44438d0a0d3c221468591f60d34469468393ce34a40ae428385060d6c1a688fe850725241a788d6829304bc1418c2d046a0522340c3b316c61262199c3331131128e0978283094519fe195887906b621fa33ac8f106b624c232ec9dd069e23c20a4c74f02910fde1fb895306b6242a1fbc35306aa235a167c2cf143a0d3c48542cf86aa0d2447f408f8aea023c167404d809a011c1fb82628cb70a441478659858e09d2079c5c1067a0b7c21780f3029d1956194832b115d00b60a7802c80cb12140324651869a0d5c4cd464f86a20d2c50d45178a2e3d1c79e457d8afa16aa326c64d143e26aa326c34906a2266a116c22d12020d3446c422d869e0d6c4a5417d845a05f2016c1ab005a0192325c14f00c908ce1198e288c27184c464834d11bd191e0888dfc8c8723d419288ea8c673adc71e462f8ba63cb2308c5cf0c2118b631688d5069e251a316c35b069a23f2315c62b064a3c02315c9ef065e2622265c4891bde13a46d78f1b099518a6081813d05f51896312834d06962472312c92f06ae25f20b7c16f0c41188e2e082e11e75188617c82ff0256053a30ec61d06a60d24497461d93ba0d34498461786520cac45788a110fe2d3c453433f95920cfc7fd89208c2b0cbc4f5417d85be05f2309c35b069e247a308c5d10ba62812306c9f7065228fa304c5890b25181e303835306a224aa303c95506ae26aa300c2351f8d17e666885f387860b7c21745f1829e10bc17d45ed8b9a17c22cdcb5d0b361dda2e5c50708b23f022e1c137000116ae495834d1335078e0f183948b370b2c1bb452f8a5e166c1ad88ea8b530cbc79445a793d60cbc4c240ad8ad202b20cbc4f3032d16561ad835711bd011602281be887310e404445598b2a1562246c48d0a69166e17483570a5d121e2438576852f0a5c0084599859a34422cac5650ada25c22c9c927069a265a2c4c3570696251a2bec3570696252a2bbc237045600ca29ec0bf0a7915762b990108ab715142a3842e8ab32a642b489728a773c2429d453d843a403229dc88b0666268229ac5df200114c626b808c886b151421a452d9b3e1092290c8ad0662269a28bc3511e7912ee1ac8111054912e61978f3e896b0cbc4e044a7870214920c8c191094e0d3c1ad893c8967136c0fb80e88537120c27a829a885f04c421744a786aa06420c6c1ef03190f861f089cc891f32c452b447b8a2a2e12217c11d0065107e168838c863f145c274831f0c4e0ffc78f441b8ad63e821f1c3550ec907e60fc83bf85a20e521d1c57b02010dd62328bec86df135420d435f8a2a112a01cc0391a210d0e0c784f91bdd0c0e1b38c670cda32f42838343031e0c72159c12916c9094e1668bad1e0d08060f987450402094a10bc21704e50abe16882cb01850a8e05a8da2816f02dc0fd4287857603b2141c12f1fd105f60be82fc802f005c25d426d802e12e211fc0170969017600b805c843b005c1d14203802e10ba100c0170545016e00b805a81fb005c07e414b802e052a0f5c01710b9) (ReplayFast.packedGroup 6 0x8b62fe82fe830b2bdc60c83e9182904360c2839081930be416f8150814b342c19a866b0c1636445af83eb16c1015606480a500aa0324124822d04de25640864025804a132a116c23505fe032407d801f0d0a137c72c83df0ae211bc05440c9846a36643a58233005a0bfc083805501fe08b414180c8845b0be42dd85c1059a026e2b9809a821b04340bec283058103264ac82c1151229ec23e82a480ab032402a80a584be0292035c0fb05fd015603580c902fa08d46ec840701f6015472c857102a206062e28ddf0dd61bc43028180840f1bac34f86ed0932110c380417f816a07f2064c0c9040e0bfc0bf8d76840f097c064c23505fe04946cc806b0b8a03243a5802d1bbe1bac378860501fe0e3c0c0c2bb059a256434b862d045a15e42cf40ff8ae20f0472c40c9819208d417c82df1b320e2c0a840c9846a36642cd8d990ab9026622383ec80d708d417c8d9905fe0b5403580fb09c21a0c02380990b1a083c5f1816b1635026646388bd1176230c2ed847d07aa171c2a085790c6901ae11a8d9905f20b7c17f806b072a05fc0a8406b86f20ba40b1833b0cce18ec11982f905be0bfc16582d104c2095c1668271013201ac0c0820680d70de41748163067619ac30586690c6e199c31d82f90b0a147c5ae862901fe03240358d9100762d0c5ac8b5b1a022cf22c2c4dd040f083c2c68c1b1636081c01d82248abb13746c6409b85fe049402d855d0516026c05a8ea88aa32bcc57a83e515e1132e57f8afb07ca2bf20c2c2fb01fe0612012c02507d60fa46134025804a30aa262cac1158a0f94561441795fe2b9420b8b00814b0bfc02380fa80d70cec332866b19f2182c5be806b1b2202945a58b3b0c322d320f4c16b03d22f4a256c55117a5034619d866b0c1601ac6c880d116de0f9c5b644178cae2c1a0f4c3eb07ce2f5a0e1c33b0cd6182c5be8d91095903260e1833b0cca187c20b84c5019207a20a8c151071d015e02a805705fd131655d8abf1b022af2256cb5507d22d4a20bcad515ce360457143f78dfe01cc09882fe820714cc295839504ba0be4081831c870f336c1df809886fb21ec44f8d4711450d7e13487ba854b1d041528a7a8613118c1db8f54856325dc02d9006821b246453d88c5021a0a3c4bb8283106a0edc2798d3d14dd003672d849d00190a3e72d823b0d0909261668ded045e013407d423d8bbe13640aa835e833b079c0a28c0e825b0f2c09682f68297173c2e88a5281e717442ca4003829603cc00189f1031623cc1aa819d0b8a08f44fc805b126e284c506856d0afe102211ec00301e627c40c588f306aa284c1848a0c831703cc0ce86011d65052e0798eb282830dfc2cf40fd8af6161450740f3800606742e2818b01fa03cc02d814b12723b2a079c0fd01e606742e5814081fb03f40c5c003031608f449c82c08317000c14781410ae603cc0ce84d9000607bc10882310af60fdc2c6867f070e30320a0c003056218440a0814b0565050612482b1028203cc0ce823b00b6396c17f82f91efe329409285c10316065a158c0fd0493000c124828f851e0fda124c1411306000c2d3847d0ba203cc0ce824903de0ac411e82b3927234d2158caab1c0509260a080030b4e260c12483f4847b1954344897e828303cc0ce82b3033a03cc001814105620fda0a0ccb90db5045639d8e9b109e045c09381e681e703cc0ce811506fa016c001823d127215c41548d35076616b41528107046a0502079c19d022a0df402d8003047a03cc49a856913fe34d21fbc2110c5615947a7437d820a084431582cf895a331a08ac003022a0b3c1be86931a6a173c1fb860d1a6a0edc4ff437d822a0b3c1be8e5b0766000c1fb85650ace27ea1fbcd35055227fa1bec9811306159c17ec3b705510b3e001819d059e08f611e8f130c390b3e00182fd13020b3c7c2862a85fb27b41a88986822b067408a87411302159c16042cf842204043154115800606741588cb9024618740068573022a08c433f42b182960ac4147c4c512fe0d64478423d8d0e19720a5c5870ce904562e68351130a261c284837d0e11000e194800281e71cec07940038296000c08a83f70ba6254c69a81298ada298a079c12901e504560ce86010229052e0ce814b00b604520a5c3290296000c52085d30bc61bac1678f6f0ad6298a0a5c19d1e26045675980038652000a01fc08100fa0a3a001c003007e090c0c881d0807f00fc07ec6010339000e0ce8003007e016e392823b00b6049408a814b07821b4202dc23b0aea0bf402d85bf1e85016e11d872505fa03f42df823c807f00fc1218416807f016c0ce85c5007e132c26c83250422238411885650af618ac2c68c1b1a8e084c22887291ea1132e2e981050422178c31584ad88ce1bc43028048807f000c10882310c561b64059400380b600fc0ce84d9095a17bc26581ef02422e8426c8da70a2a000c7e045cb89b2132a256c3290bde172c4f484ac8b970ca4256819d00b600fc2f7895909b2174c30385cb0bc517be194805b033a00fc26c85ef0c02132a2f7c5ef0ba61be2326c231006917be02d819d007e13642f784cb89e6145426545ef833a3c4c01f805b0ba6178c37586c90c99172e3748c670de218142bd85ef0b961672326cda70c9a2da432744ad8d6e17141928697133e26ac36a864a807f0ca42e9803f0d9a))) (q (ReplayFast.packedGroup 6 0x1b60b4817117a22c2c6b88fef021a06ea035c8091da101962c68007004a062c1b88fbd041e052430084e5189900161118005044d016e15682d28077000c7de402d81d60b4a003c007005a08cc117805b0ae600ec6ed82df0b76170432c809a808f2c2c62083eb189500f62bd8a7c8077399c14540379b66117a016c007004a0dc41198037000608d407f820f1f7a0be42c6802d15660b5443587ff17ce1e2a01bc007004a06441b88233014208d417c82df00060ac41398fbd0b1a083c5598b6b1866304c37d827d18ce389c4ba4021918a228c4638e071101007e0ed81d914bd003654885091509001e00380c900da007c01080070076032407280e9000e0324036800d003f08d4035400d800e03246b880b501c600346ed822f0b8216ec01b400d99a2001c06480b50b8200947d585bb18420b7c314802109aa057c01d80031b5a09447de820f186630145e88bf3184a05a46804007804a0dc400680b103f6001a006c00d004a0dc4001858d1f7a083c626400d9bb2009401e80b7001a0084270823501960be407d85bb003e326c020403d801a00941b8823505f21a142df854f0b1a158c0018fbd041e2acc6028b0b02e20df2006c03d1bb608bc6f68131001a00f6010803d008e0c9c17d4047807a008427d811d008e17e425040478b82019201ecdd9004a00f40bd823519020be40a78262807b008426a89e7093a13ec012803d0a5618a418e403d807a382c29c4021804a07fc02380b1084e0324003c021051a01f403f816d000e2d1c38c4047808e0a3c0238ddb045e37b4098800d008f040c0a88dd9014e011c12f80fa814f00941b8800303fe349c05380071102228c44f88c5156208620a8c4e5020708d417f82f9020604c62df85c10be60892081c2f90b8216ec10b85bf004a0dc40018103019235c407280e31b5a213c1078fbd189630cc3a980d482070bfc24d849d05f216fc012884f08de138c1e381ff020600f202ac0c91ae2038c05a8036807b0dc402a803d000d049654a8509151104862ea820881e305f40d340c98dfe01cc02382fe806f3aa41444025804a37642fe8d76804b101c01b80c91a221afc1558025040213643a2816f03f200bc24580c319a2056428c83d91d19032601b80c9047615cc17f85eb036a078a064c71d006e05bc01880c901e208d40a840f1804a00dc0a4871d03da139408681f10596334406185bb109a114c31140c9872a376438e803702de00940a4812109ca0b2c168825d19a203fc2dd86231e36069a04cc34d1af63f6a020c173132100de2038036807b07a401e4037846a032401b82cb008100de17f8037004a0e446d28dd0806f101c01b404389ce060c481403782ba049401b80990e9604c417f82fb050a0b840218425074e03c2098c037024a1d2c1668f41046a373417c80ff008614b2092c1250e9600dc66880250b8216ec17086a7046600b411a80fe824b00dc11a855a80af336c2164037880e057416582d1006e015c11a874b004a0bfc17c85c10b760b7c098812503560f64061413189ca03ec00f8fe50257349c2664057846a00dc6e6829b05fd00de098815d059a0b4404f82cb0e96009412e825705f2032c2dd82e118421a9c0bb83b3004a0be42dd82e10d4e0bfc02b8295027a058c095810706f20ba4020895908de05fc1078167082e070c01b8b7282ff17141038dde82ef0bfc06582f90b76015c16f8125035616fc1d88e590bd205da02bc05709a505de22781ca826304c40ae414f85be0942098c02505a20b2c3a5825d05fe0be42fc81310b7e053c0be83b082cf29a45388461152d057611a80c8825732340b984ce80af05dc264404380ae010a086c1731a520562081c4b71e360c4202ac10300aa0f9c1f58c42820730fc58183e9187903865d18ba507ce2e9a068cacb159d00ee210822c804b034401d802505fe096c1ca81ed0841034601d8025024204ac2fe83bf00e501066cc8376807700ec01280411a221afc07084e110a23502020c04109b900ee0868025040200ec282854d0782391c310403b804a040c100810d00ae11bc25185490a9a32941e68d9905fe05741cf817f03320de40c280d1162a2f7401d81671c0a30220bfc10d004a128c0818d99194a057417f8e05014d043620380251cb61c740b7810d01520f6c1d48e091f7104360128201004a365c237410382423572070c1ed0242043202acb0507ca2c1a012c0550e8200941fb82d101c1034606888bf08c622d2012c05502fe08d46cc82f905fe1c742f9820502fe08d46cc871d00aa0bfc09882f905be17c412482630206065c27d85eb070e0e5c2b182730e821a0c24982e90ab600920bec3ff018500961ed8379004a06040be4197846a081402a82f90b822dfc0cb4103846a081402a82f90b82040c6f84249846a366412b838f056a0dda102c055046a0be417f817f1b321c742f9823505f216fc2e08055040a089625085e90a9d081602a80418e82138a01ecaed049212b2012c025007a154426282050082089431e863f0cd619e419b830717a62b7c20683bc849305a474b8adc807b00940f4803c82ff01540bf84fb10c505fe02a823b0ae60be416f85bb0b821d04164824905160584754817f0719092617c82ff026216fc4278e6081a3118423388b6814b1404215403d867619ac30580a501a2364401e8307167d) (q (ReplayFast.packedGroup 6 0xf240a24057993a3bd402b429d9232044453d429794ee044448a429592c6044446d41f183e20dec6fd429186a2081209fc35d027d0086010846e851f0d241a589ac81c30b9477940d181c20342144c0d70679065e6888201032e0aba142cd11034f08e416581a685071354100815084fb1b5438680a484b71af4011425587123bb2128c4191441092e4e388bd065a2962124c8c314c20cb44ea4241881e297a11dcec9011108d6440892d065a255a119c8bb1f4e293a117c81f06a21f02116c4d902aa392c06284a8844f1ac41cd4223892a26741ac89028433085c496834d1339085e1ab834b1299024e0f68092841311f425d417f88ce05fa0e1c1c30d85081e23e86df0b1d08162ea857f0dc6095460142038afe11d20fdc47d0bb60c120fcc509094e34b2052c57f014907c62eb85091f2a3c720f4c351070a273c21d89b283cb29841a889d483b3293c1a889bc83a3299c1a889da809301240e1c67d0045070623e8509198102960a08ed080b736b402d400b8a02002c05241bd80fa01fc28281bc83730e943b5419789fe0c7c24484e08187065c38440718bbe05540ad844b00e2146c06141b592e225ac7c9896483230b8c0c841b3865e27244938f6313a506367738088808b13ec0f78123008a063209fc241027d06c61018372835f1ea4405418b884a1e1a032c065006503161b980c4823f29cc53a85091a5a2fe4292403f807e062a07cc0970a0a380c0dd80f91fe5024e08f809283570d2c34b41a7890605ea0d2c35911e506761a78302832f2fe423c4191849a33220c5c8ab134906260c483250c2906264d18329130904766d38dcd0239046e0fb84d902362dd40c3806f027503966c680e508e5003e4a2800e830f00bc246406399720a5a029c48500c50136029804c830b15ac3f941838aca104a0c0c56509a105fe2eb81a482a717440a9417d90ee0d3c442417b8e8a13fc18f80c282ef014467e82f682e315fc263415985ce0eb2053c4d9075d0166044832f00b100d60b88035054205a202ccf4b011100fe1978fa28073008c0444035814e001c2e280350a7619240b985cf02b2178c375869f076e1a5c24c82f101120f742bc8058806b05ec0b8803902d200d42de85bf0a8e15cc431865b007e05dc0d88d6482d3001c0538169067e0b020bdc171038e001c053816907660cfc69a85cf055205e677c89b682ef15cc01a854703ce024432d4173897214820b8c0a7000e17340ac815c82d316a40b4416f9fce37c20b6cb81105905ae5f782f7043a138a0b4cff50c2e254a080c4d70201057e52a808882bb18cc69a415988720cbc0ac86b514c505662b58565148104762ef84f3023a0f1c23d414b8ba2173c25a814a829f055426c8188825b15041af410d89020f0c29a83cb07860672080c48119120c540aa8fe5086a0f0c11240f1825a0d1c078819c814f029c166814f12b2001c08089590b9a0b0435f835d03e6178c3848cd50de2141c302862708b2092c08686511931053e05382cd000e040e06580fb92b20b02065c613061a0d6422640a7800e040c0658503029e15cc145829104ca020469b808501fe0ecc68882631ae232e409187ad03da17340dc835d0bc6063c24186eb0cf6335438485071f720fcc05385e5082a288c1a58f110111029e2e685e30de21a34375866f068a03ec05341518fba0c3c24084d501ae14d409941038072032c0a7857305160a4408187ad1ae20542081c36d0205053e4ac814f000e04062e28ddf0dd61bc43028697020215f20a8cd3704c502de05b82628197032c2b9828b052234dc6d982628197001c4ac80ca829f344400387d90ac615cc065c2c1019614ba0a4cd371fd60c62098c15509b210d208ec4f305b9046e0fb84d902aa061a05bc179071900e605b818b007215cc05b82cd0b2217fa075c215059a1a040f6829c8073001c01c862501c73da41604039800e00e41928f290ba6038c7948d350bc61bc430280ea807302dc01c818a821b02241a58a36820709d47bf8f7881f7171434b856501f50406075834b06ae25142c48949020224fa075c089001e0e8c07540ff8a0600d408d8ef081f715ac51240eb92460d344c940e38b56038a007c00f1249032e065838f06ba3b5a05bc003016e15cc7838215059a00da071c1d1131902de4ac800701c6000c4ac8379000e0b0406580b706b20d5c46885cd0dc902de2e685e301d602dc47140eb8dca032a074c0e906b20d5c43a40e990fa0d6c43b40cb81120d6406540e38a5e0b02065cf49011102de3748c670de218141ad83590ed21d9c05b40c992b234d205bc3690111029e5138a2f14563174519409b89e613aa036c4d7094900561ce801506c5015602a890d069e2882020c56d0081019611f83fd1b6e3ee40d78fb30851001e203800680ab0d541a48902808f01246698f048017002c211401f9166007c486404186a61022018c8c50af6231a010cf150855001e0038065004205bc71f80b1004a062c064828d0b1a0dc47de820f0e7e2f440b58b0a804300c42c68007004a062c1b880650a3e3ef41078149046a180417f82f90b8216ec020837103163ef401084e11899010611a82f90b76170460982ff0c0206642b980550cb62c2c0d781b317e630140e0817103c900860c58fbd06e200c427f8273004231340368c05008217f4299839f008d) (ReplayFast.packedGroup 6 0x104601860508d6117440c881d03a6167c15e851280731354046402f805e000401c89bd13b626b44ea80c912c21d9413e402f82ee00e402b800112c200bc02d81ef12ee2a2c53e847d153a0f5453381930ae207e42c6820f180e0e241c08c371a76311a02dca8b14fa11f4100891a805f3b4c4b0805b12ea2a145308a770822217c2b6802e80b7016c4b480a314b1016e769896100d615b402d81b3014715b4084405b80d6147c769820903de15c40fc80a30bae0f5415f857f044e0e04603805b17f9028e0cc816306020ce41ea86690afe18dc051858d180d08262b68209041e0102104ca4f04122432035c95700d63d64084406b92ae15c410681ef03f215fc1ea858d12f2301c011838100d508364b1847d11b608064bb84ba82ef00042368177000226b412582490bb6080411a41f987b62e0c7d488a48073015c0fc892d13b600044d689c713aa083426d80531366118c63186d70d7a00e2106c1f9138e27544ed892d000226b42ed82018afe089c1b0825083f3000402b896102ee136c0298f590b9206cc7ac85c9040207e40848a8a84033d644ba8a9d14d60afc69841f98b923d6437186c502123eb47958a9e8367298453380df148905de00089610602092c23682350492175c2b6857f0b920a4460187070dc6074c36286c700e2299202ec4fb00b9000602b8001023b04a408e4157922a246c48780df8afe037a094c20109b213540cb40cd89c2033204fc09f1101000602b8379060200040b183390432199c34780f502ae13fc094415781ea3b4c10c81571eb205dc4bd8a8b13b6246c54e8a7114fa28ec2eb83d5076e3e1c16c8c6903f61a8c28785410a861a641fc8f1682ef07dc37e86fb0d4a319c0bb8d331da105de5428a771f0e29aa0abc4fd0253083c4bb8ed31f5a03ec4bd8a8b13b62a7454f8a7d14761504134847d05b21acc30140fb83ee1b8c3838c030c0a141c1ae85390ee6116471d400180ae00042708201019b04dc085820f0b1a2eba000c05712ee0a1402b8219019a05dc000892d13b6271c4ea88ed13660f54231808704062aa45c18aa68003000402b40cd8ae20f1407d8f79041e16342e482731fba2aba000c5c901f605dc10c812912f62a2c48d80cd153a29c41ea80870002035c1ef820f0b1a2dc2094cfad0b920de418086e30d8a1b1c3028129041e1c1c60181d302ae131c535415780e205c4537412992ba05c44ba40fb843215c41e282891ef20f7c2d8820f0b1a09cc0948fad01f504a64bd8a8b153a28ec54f83d502ad03ee2b887070a0e0c4c7a68c8b08b211d204fc8b9026e042c04f84c310f50326496856d13b501c6106804b00e2191467140478bc61bc4302804680e30594025826706d5015e02b81b300e22a3c4b68a2f198e1bac3648a9308aa3d4c39640578366173402b80710c0e34d4061c12900ce0cbc37b40578366377c37580570b8a01c42be8d9712b21a5a02bc0710a5e03240d980fb0912173466284f700ae0e0c64d8f23055e141c061416b8d760e646e981f90801032603881b3019215f42e685e30de60b0410b895f1ba6259a064c5cd02d615f406442178ad229e46e98a8683b715043dd41b380e206cc4ed401f89ca007a0d9c5c900e215f454e897b12ee2a7c107854106be28ea0b5c4830ae2014c1e284e31ef20bdc031816b024e03c200fc23303fe102c08581371d86007c5c441939f1e29c209ec1150069015e0ed8571078a39dc02b8cc5055e04f41c68583063901c603881930366077e00782c083b713d46a441b5998e1bc4362803883673d4c2b6896a832701c44e7819312de297c2b681091521064e4b783570b920de44b7856d10ae214c18086970df62a4436a870d0d82080c2bf859f1dd63b44235845d057a074c30d867706d6059454a40f187fa002a038c071032603c2033c0670251064e0c984670ada377c37986bb0a521ba463386f10c0a06cc7688381025106ce0d989508327119c1608f510a2d04862338255104903c6038896108ce25dc07885c9135a27540908361133903c6233827f14c225d410782c280e3119c03880f10ada085c49640f181e2119c1608f510b2503c61bc8467060227543df83370afe04842ea86650b3a0d7465686d70dba141c28685090d161aec4e384890326225c5b3852907e207540ed81df079e0f4c20f88ed1dc63c8c14980f080e3119c03881b5042f377c37986bb0a5207542ac820b9bbe1bc430282811df506d623382c11ea21622038c977036a1724233820b0a0e0a94644821704fe179c51a867300e212240c98fc506ba37345d8818f09e10a9628382190b92119c70b85e70ce609fc4ba88c303b6245427c8a351bde063c0e68a9a84ff119c101420b8b92022c382835712e906d610585cd1952178c37586e918ce09fc2b6856503690a062bf835d0c82168a13fc5c903561a5c1ab89428417119c105856d04fd082e2e4846704fe0d5c105427f92ea07ac4b4420b8e0a080c006405380a610f42438cde838314246e981c11caa1c4c35586ad08d2116c1cc8d2d0d3e1ae42c58dfd0a4a044467b41eb8a12022a0abc269186904262e482908117148c6fc8eea805f11f425d85d7057e38e437182070b1e0eec1da865302120bcc13f8281041617dc307808b1049006e00d802f02ae06c40f5424385b20d840a64129848604a44a942a18782)))) (q (q (ReplayFast.packedGroup 6 0xf5c0b982cf00b1008e1188573059a338404a806704a6008c131819103ce01aa010c1d51be5007e000800500de007c01081c70462059c777900702023b4c10781b302ae11d43d08a96804308c40c881550ae600842a786f504ae093c13a828a804301bc0aa82a107820f240d88842803f0004002806f003e15cc11885df08de11b4120864902ce15ac3c18ed3046613945ea8c1906162eac17989ad112e04840f08f9103d1007e000800500de08c4047878509ca007c07680b300420b1c12b8fbb026a364c18b406f842a02340c8815b04e9019e126824f017d013621980c480932dd4130825f04b20a2c66481611f91008628280970aea03e470c8d79011e0082011c5df01c100160008231009200146ff8023006a04540a580350ae601340af848f0aca084c143815c809b377c375869f0b8a01344dd8ca71bfa11f41d9854f0a7e1b84176818d02a6274a026cddf0dd2319c375869f0b8a01340bc8ca71bfa11f41d9854f0a7e1b84176818d134e02242f6837f042501366ef86f10d8a01bc0774023809200040028dff0462008c4ed81d101462a7454f8541151629f42b9820f0b1a11f41ea85db0b92019c2a781430099019e1ea83b31f52019c0fd40a39bfe299c54e85730462136c038816f200e2a7c1e583c30a82028c0a2821b04ca083c1218a3a814b0994025404d80ce18d2011c049000a02ac0008dff0ae608c40b1830100462a244e38a85009a2962011c58d041e3eb4011854f0a7e050c76980a5153629dc4ea81e5016d029676980cf07aa11f460b85530c6a1b1435e82eb0e221b5c4d680890aca0292011c20f1f5a0ecc011406785d6305a011c023153629dc0f2806680470f54067847d194e091406386a30d3a1444235868d0d8a319c35483ef0046030476884b119e20d9453240cf9da6293c0ec8a7b0aca0812055c049000a3eb406780ab0b92271a067c001046215cc002804909b605bc7d48fad041e163405585c9156a0f544ea40ab8002083c03890071bfe019434b8c0303661b540a04065851e3c2c4ce4005800208c402480f7000a02ac5458a731506271401a848f198e019437589130d3e067c1d980ce815703cc00280f709ba0004118804904ee16340558ddf0dd2319c37886051502104441f89c1065e0da2055cddf0dd2319c37886051df615fc77585070156057c36189be81e7001407b84dd1da600044e38a7f150a08c42bf8a890b1a159460d82ef04fd001607b8001000a1374118803502ce11bc107858d18b103be0118ede816f1594103406788fa03d2002c0f70092058c000800500ce3eb42f186f30d761ba463386eb0d3e02dc1d980cf02d60f82067c5730462153c2db85bf1ef2052410a40b7994e26ec166811e80cf29f44ed886d10e22a5c0e08a9c800b00047d680f709ba08c402480050bc61ba43798c6701e60d74067806702f2374c22b406784620b3410a8067016d033e2f186e918ce03cc2c6857f1f263bac28380ab0da601be23e806e8157306c1ae816304ee0de416680b71876096414c80cf01550016000858d01ee3b4c2b98231041e00140778a6115362a442b281f081df137407f854f028603ba07fc4dd1f5203be1ea8c56800b03dc26e80010462306c024816304ee0c041bc82cd19c2019419c8c3b012a199c332866b0c76187c3058005191e0bcc58d8baf02ea17f409d8ec117c60724077814681ef1c2c00040f58aca38e2079c5d71a5a3b446f58a8c812711f40794065812e15d40f680931e0e380c114811300c903ce1ea857f0bae3edc1b0870d0e1e19bc35686bd077235fc2588cff018101362b2810880930004118804d006a0104061824b08e219242318049047501360008573046201040618471009a07e407682bb0afe03cc270858d18ae0f54125821300b103ce1e280fe809b0004020804d026e138420580c308e215fc066858d1bbe016429d80f3175e1bac2b283e3021e268a026c4710002030c1188e9b109e16fc2db804d06ba3b4477d870f0496096c11d40c382e60922026c3190636095c07b804d026501062b98040817f09d410a408d846215cc10a825300cf09341278274803f04dc0ff82410216007c5c481dd1359015e28482a6808308c410a8d3704a5000602b8041047a000202ec4d9030e04c4046400180ba0004033805d0002052c0d140a389f6136c29e80bf07861282033c0c30aca019a038c4db00a501be2e885e30dd21aa437886c507aa3bec2bf84b1027e155a02ec04100ae01bc094819100ba046a037c057000201bc68882390596365c0b48237045608fc0bd406f8002040c02b804109fa00042e680f503ee178c37586e90d3e319c037895f0ab201c40518569150e02243238916814723644b38647125501c61058cd71dd501be06582c080830004020806f07ae15b46ef86e918ce1bc430286c50dd61b241808173014a3bec77581d300e20162037c6af065e3ce2020c05700820004081826f00ad010668881a7032d00be09881870081000602b802f047a0002020c05d02aa1364257814f00de00cc136839f008102360c8805d09b215c40358c2f16ea07bc257406b8ae201bc01983c10083097c2a7400180ae0004017896108da08d4124856d00821924231805b1da6080a02dc4d5021a0dba020c46d049208d425589610a3e00e4769857f0baa15b437182030e0e) (q (ReplayFast.packedGroup 6 0x15b41ab85c90afe037a05dc0011312000405d88dd02c602042e2807d123a01ac2b68cc70dd6402c4be40bb82c6009c00080810182247403589890ada3bec7a8835d08ce1afc05d40e79972009c00080ea81c310dc03540d9a00e39d44bb40d781b2035c09b8fe5090204aa06cc0d9026d037e60186970fd502de1a680b681b312040fa40a382fe0d9c000846700ae028c50640d188ce1c0a067c8a3000222641928007007103361b38f76819300042184053838a014a038c73b00e1031e279831e8037140c00d40c580023d92035c06b13b5030e2b78f54818308c473a8034816708c405940bf939a022406080bf139e085436c89c88183000408240bf939e02ee49280890ad2077a05cc5c906ae02de2b686fc81670d0401a40b1800e019a055ca31000e00044ca832513bd028e2bd8032812b0004220406185ea000416b889e8073025444a88970146018401c8891036a2232051c897112a028c44740a98ad60c2204ac897012a222444a8463013902564458895112e17342f186eb0de2181404485650af602540be87648147119c04ec05d0111025e2418cde80c3018437886051112192c04440959cea21f42b6839b0b3a221c233888f03e6060c0444037806e263a049c5450a9d023e0008a14811b00041fa408391722b1c43d4081800e267400380830192276c000898f02c6110400480810111020e0b1807c81030d3413482db0bba15042bc81650d96053203fc007011101f6020802680e7042c2e1406f804a009a035c99b011200044c683671e21019e000821080c3178c00085d3110501762b2857b1d29016e4ed834b1475014e0698d58809b00040038982802b018403d8014801b3b544ed4009801200040038690801328d454e800d001224541a780011422019c2b28a9a801b172400389d480130134004800114220c8c6fa88c280130004508805b00ba2a440048975153a15b40068a6b08ca00944ea82d70b9225d448a8a6b010e0d6c4328be50e020ecc330832311863f3c542848109ae01b42508107024e045c2f482f503ce3bda006c001142217644ba8a9d0ada0174004805b122a0d6c432820f000e014c4ea85c90e0e0c8c00684d711850026026805b052e000450882d714ee171c48a805d152225d41ad885f08222a6c2b48e570e021b5433082f5043e088441a84bb076a11fc2fd8a9d08ce3bb40c085a508ea075c00440678bb20d9c1078c0280bb25d454d856909e600944ea85c900b624541ad800114222a7410785d9064603ec461405b92ea0004508802513aa172416b8a9b146a2f9c191835d1c8a230a02cc1d50835013601289d4809317240d5403f8002078a01bc8f70222280a019c50919260e62017c0010312271c7c18a0680570a544964029842a3384166823101d600da011c12f0246008a013c00700470004792401f8b920d64371401b8246027200cc88104d2228a000c0070036008c019801f000202e40158027003200a4116401f800200fc0aa802f0e92000405d80b90162020c03f804d039636dc27c801f0f0e18cc17e402f9da621cc40f8865005e08bc102403f805632247f283148067008c00d8033007e00040b183010092020c03e814b035e1d242f186eb0de21a7c3468f870f0e13f42b88b51085611641d98c5b0f620cbc409404990e61f0440f886510921ffc049883a8067008c01f8001017602c4041807d08ee00cc0d7874910620ecc1db818a806700cc432403f868e0002019c86b109221cc0e18858805f3d7443940238002020410a83470e6e3b4c01187d50581008e3ea88650ffe21ac3c5820f0259006e003801b01b2000200dc0250035007e5c0816d0ace219a00dc0010102085400d801f05061d142938027003204cc05d80b1005600a40398e4b004611cc1e680d080473b4c3a28527004e0064099873700fa02045a884fd0ae2116401780330a6e039c01184450371008e0118872806711643ea807d00fe141c642819b0eb500be22c8ed3004e006409987d50e6e14cc0db82c100471f541018864803f000401380190046000405d80b90b2e02c40158027003200a40398e4b08ee0d1c272801f037a0f34054401f816201f403f81fd0a4e066c2608bae8037000400d85c1003d006e00080270032006c011c3470271006e00d85b90002007e03f80831e4e02ec041807f0fb5006e00080b9016202ec624831b06ba020410a87d50e6e006c3a283470582033200dc019016201cc05c80bb1892138c56881190e7d00060038000800b379c4634001800a000400d801f0b32008c118802f006a0f5c0b980b30db20162011c0010036007c2cc8005005e008c238402f8ae613640f780488047000400d801f0b32001401186490ad6030c0b8860500b63b4c03286e28047006c000801f0b32030c2bf823101da02cc11d82bb04ca15942cf8eff0095007e00d8001000a007c0118573005e0f5c0b980590b9e15940ae4023803e001400d80010ae600bc0118470805f13640c8802e8047008c00f8005003619242b580c31dde054476980de80470004118801f000a006c01c820f0b1a01742388ed31dde030c09b810b04762e3c2ea85650a821b8c34b8c03040609f438387bb0c0a074c22e846b10322f142cf401f800a047400dc01f000200141188035004600fc0c882310ae6006c32d809503ce3d0c019403f807e) (ReplayFast.packedGroup 6 0x2d600189fc815f000c4d940ad80062912054c00311b5029e00189ac814b000c4ce40a38006263a050c0031379027e0018a64813b000c50a409b800627d204cc0031405025e001897a811f000c4b740898006255a042c003152d020e0018a0a8103000c514407d8006253203dc003147501d600189e480e7000c3ff406f80061fe2036c003127501860018a1680bf000c486405d8006240a02cc0031259013e00188ec8093000c47b4035800629f200ac003200d00160018a39000a24641a78a9f000628e401a8001142a005410a8265001234e461840058092000c01a8a9f000a166454a80d909f229ec2e38a3914de119402381ed000e02241a586fb0cda013c04283b717c9013e001834b0376063c695808e800b000c51c8035153e00142cc802501ce2a5404481250b920d2c024818514dd012673a8034800b000c51c8919069e000450a8025033a02242e483230df600140279006806b00d4024803f83e600fa024c003000e02242e4897914720d340248a89024a175c0008977002a346a024c001006a000c50a85d9002a001c04485c912f228e41a689771a3602642838342806b000c4bc8919006a29bc02c8a7b000e022454f80b90d3602a201ac003000e022402c829d14f6011c48c8a390b9225e402e84fd12ee018402486a11bfa00043868a89142a00d41d5405d8006001c0448a3912f20d3402f8a9480b3000c0238919000e02242e48a3912f22a7c0278a6f010e016454a80a301062a241f9829b00b901660008058809f14c404b84db009d0186001826b153d014600185d90b92300c1ae805080bf000c2e48a9f12ee018202ec00309ae01b473d83b306ea29ba028cb5d00bd013e0018a9f152a028c544404b8006083a023c00300dd00c60698030808317840ac40038002000a01cc0011d4500d628380a6805f063c056402189ae367200aca1506ce28e2007c007005d000e0038035001e010400a8003004203841604021864a0b042b289390b9a280406085e301fa283c32186eb0de233542a081110cbe1a7c36285550aa612642d9849707a20eec23f804a8007000c04485cd05820c942f18a0914261bcc233856d0d7614a40108936802b001c01a800f000600542e6804700720222023c0350b9a000c00a8501078a001c2b8804f064a01ac0238050809f00d42e68003002a001c00782b2808309bc01a4039864a24dc7bd8a12801f09bc001800f04ee030410a8ddf04ca1bc4374860518ce010401c806b06b2190a020c089064a069201cc00306f2114402e804f08ce212a00ac015008100d601a823112b2001c01c82c1001f15f4007862508ce0c9404e4039806a152c01a82311f5e001c01c859b000500e6040803901d20c94071406f81da0012030c27f0011017e191800480b3100c00f84b306de116414f403d807a29ea00cc46f0b922adc00c80be80a70854052800880a3249c4e9856d0c1200043178d348063071414c80530c7200c2027c07506d1012e03a805e806301d4057401f83ee091c26d84b30892039200ec4f30a2a029a00cc46706650056118813c800b01bc01c80050696033a002c031118e005400288b9118a159c03780390b921a5c36a8f80802b1e14462807d110215a400e840300de00e400c887b06b204dc085801f006222ec2e485e70e02198c3508061043e08842b884e50976067c23f8015076613dc1c190031751007600e807d1101007645c806f003204dc085887b003e09dc043809f00e602d406e80511d5e013c050801d04e212f42028b8d173a09e45cb4019918e071c46280310032033c440856900de00e41ab801f07e623042e48fc3031e012c28284ef09da12442838f611f39012e03780390062071c44088c106ae172445c84f90572016403d401f918e23142b280b704ca026c06288b300de00e402586cf0d8e1a6c00f887b19c200c446080851bae3782025c8c50096002205bc0c51166085404dc8c500322314440856900de00e41ab85c90ac215040044083816e1a6c6eb4031918e13cc43188c50af600c445c80c710f601bc01c83590ace172404180bd031e374404d88bd01b6175c03981cf0e0d02f606380310106220445c887b00de00e42e48359118a159c2f38631003e1a6475a81a91176041c24185810766118c061409b918a15ec27980311172031c43d806f00720d642b385c91ba222f42eb87070a0e026c27680bd0a71031e01888b9018a22cc27f81f3038e0ae4440807b0906031c03780391102231406288b30b921cfc06782d917ce0d74157839280f701bc01c8357118a159c45d8f9d0166063c33981cd019d00c66cb80cf18da220443d88c50ad201bc01c85c90062351c03d40c580de031401c40b38b8e179a03dc001113d01e64d988ed010e24b203ac00100f201d403d832f000e1e3a03cc07b065201d203bc5650d2d01d603d800101be171403b807901d601ac03a878f0f260b6c0598e410ed2032c2b68dc681d7000403d807700f20c943f087c3016603ac3b740df804a037c03d8001064a1f2a05dc2e901010256279886280f7025405d807b06422072076c007010103ae2b68fc281bf001c3cc40bb800e1efa03dc07b00f200943df88690ffa1ee433886c70abe21c204ac0010fc9020604a83230656020204ac09501760cc40044095800202ec1988163142e17540138041012a))) (q (q (ReplayFast.packedGroup 5 0x4c2e4808f05d2037437e86bb033202ac03784671c2e148c283850b01c613e424484e907e600142e486970daa15ec25f85a1017600c2021c0ab08ca020201ec005014a01647698001168a028a01ac04901522d1402e40138026001c02d4013800a00d42e3803b011e004c01e8214802700d42e3808f0bce19cc04b800100c2004c03d403b81620134002803b0b8e15ec02b806300aa01dc3868efd0085018e05e8057800a023c01d857b0b8e015403b80b310b61c3433986c7019a024c01d800500aa01dc386857b06c237ac16285f50b5e175c1f98507056e063c2788489001d00ee000805700fe018c01d80650b92026c033806c813701fc01d83210b920224033cbe70009019601d805705d201942e4808f00ce02dc04d85d91806027e2bd800480cf018c02b832100ce39d405a406780ce0ba403285c9087e319c7db8008812b0594004406380c6015e02b80070149015e003804f014e028c0328ed3011e1bec33680568127000404d408f802a0d04067407981b211d203acdff008d010e00080748043008426b80468043008427a8dca807b09940474021804200f42a485ea804300f40108046807b000424085e90a06127c24d8043007a089404985b70a8e0a3410e842f01ad00f611885030a0200f2021c49b093e140428185e9086a153c04a803d99fa001c12e850109f611bc06c850300f2010c4ac858d0096023c01e8b7304f630e204ac49b086a127c2f48f02811f0024047800480cf0ba4033408f8096076a035c08f08ce025a01ec09701a611d201bc3a1007900ae2c780c2801b001c035803f01aa2d741ae8dff000200dc015800d01963b4c2ec804b180500362b6800c80d7041c5b2804680af037c630404f868202bc02780db00ca01ac0048599017e119402b8095018e022c2838fd7032a3384048809d883a079c3264095817e07ac060405781ce015c060404f812a0d04057870b0142038405f809d0342013a04ec70b068202bc03584f91da6038437d866d0d2e1c3405f80a508ca1c0c060800101460d9c1fd4045808a009a03cc5c900f22aa202fc05f009e0c8406440398072016203fc2d905ae01d2031c075064202f201ec063004d0016000809d000a027c190807e8007000c01e4039800600e2029c00300a501e6001807881c7000c7f14037800600da02dc00300b500ae001802a801b000c006400980060022032c00300c9037e0018fdc81bb000c10c40db8006088a02ac00300a9036600181668087000c02140d58006042a069c00301a9033e0018976818f000c3e040c580062a2a061c0031459030600189c6817b000c51040b98006297a05bc00314cd) (ReplayFast.packedGroup 4 0x2a8c151802c8023027c161400d8016000c0008011001a008c00184f505ee06fc71a8012801b000c27a85eb001a06b42a482f68027000c0108f5b0a3a0c42008c00300160004022400d8016000c27a848300020c7401b84ee8017000c241800100420f1400580110036009a005c003090637a439d83c50ae200040138115022e049c07885768013021c01c4001808e001c00480030a0200841e2873b022a15c47bc8231046e005c091821d00020104005400980060024025858d000e008400a8019000200a406e8079018a3d5c042400980060084023826f0002007a001c009000e000c01e40098076000c012804e800700ec001803300fa004c174800901b617240478030800700cc00180ab0b92004c1ab84670091000e01d807500020ba400480cb0076023c006809900060142006c03b008e007401d808f05d20024065800d005600ce0008009009a00cc2e48035000900ce02685c9011e0d2c00986e30d8e0004002857b1a8e025403640318dc61b1c01f4009802600ec018859900a602ac0398e7519c2010c00480910afe00cc061808b09f2122428384e9032a0272029c031009b023c34a86c70076004c01fc053000900c601d803f009a001401882d900261724233806b0b6a0004041404d8b920ba406e80498026023c10180088063)) (q (ReplayFast.packedGroup 2 0x3c06880b8800b00140048001067e022405b80030042003c2eb856f014e17247c58507063a00bc05e40098002002400584630161002e000800b011900260058001011a0034000800900210036006800100bd004600080390002004415f80b08023002c001848309ea003403480010026004405840139552) (ReplayFast.packedGroup 1 0x61c2c00380010012001405680b7011215b400180a70b920cfc0058071004d002e00080030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23039 : (runProg 6 (evenMask 217) (s23039,get4 s23039 0) p23039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h63 h64 h79 h84 h93 h94 h100 h109 h114 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23039 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4428,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z808 u79 79),(R Z5470 u120 120),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1920 u117 117),Z7456,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4782 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1102,(R (R Z5807 u115 115) u117 117),Z1102,Z1102⟩,(R u121 Z2112 121),Z3645⟩,⟨⟨(R u65 Z428 65),(R (R Z4976 u93 93) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1341,Z6824,Z1341,Z1341⟩,(R u126 Z2391 126),Z3876⟩,⟨⟨Z585,Z5316,Z585,Z585⟩,⟨(R u28 Z1612 28),Z7059,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u63 Z2833 63),Z4226⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4514,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z881,(R (R Z5519 u93 93) u124 124),Z881,Z881⟩,⟨Z1969,Z7598,Z1969,Z1969⟩,Z3424⟩,⟨⟨Z298,(R Z4813 u93 93),Z298,Z298⟩,⟨(R u7 Z1145 7),Z6029,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2183 u122 122),Z3710⟩,⟨⟨Z478,Z5195,Z478,Z478⟩,⟨(R u28 Z1395 28),Z6886,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2463,Z3988⟩,⟨⟨Z663,Z5342,Z663,Z663⟩,⟨(R u65 Z1692 65),Z7139,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2902 u64 64),Z4272⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4602 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z917,(R Z5604 u117 117),Z917,Z917⟩,⟨(R u7 Z1996 7),Z7775,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3498⟩,⟨⟨(R u71 Z332 71),(R Z4887 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u20 20),Z6723,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2225,Z3784⟩,⟨⟨Z499,(R Z5225 u93 93),Z499,Z499⟩,⟨(R Z1469 u61 61),Z6910,(R Z1469 u61 61),(R Z1469 u61 61)⟩,(R u57 Z2518 57),Z4056⟩,⟨⟨(R u7 Z707 7),(R Z5385 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u114 Z1744 114),Z7220,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u121 Z2963 121),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4702 u115 115) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5645 u115 115) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u36 Z2041 36),Z3566⟩,⟨⟨(R u71 Z365 71),Z4939,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),(R Z6760 u44 44),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2292 u100 100) u124 124),Z3835⟩,⟨⟨(R Z545 u79 79),(R Z5274 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u63 Z1557 63),Z6977,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R Z2744 u61 61),(R Z4112 u120 120)⟩,⟨⟨Z777,(R (R Z5427 u93 93) u117 117),Z777,Z777⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z7287 u44 44),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z4359 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4434,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5490 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,(R Z7479 u44 44),Z1928,Z1928⟩,Z3353⟩,⟨⟨Z268,Z4788,Z268,Z268⟩,⟨(R Z1123 u94 94),(R (R Z5812 u117 117) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u121 (R u109 Z2121 109) 121),Z3653⟩,⟨⟨Z450,Z4984,Z450,Z450⟩,⟨Z1358,(R Z6852 u44 44),Z1358,Z1358⟩,(R u63 Z2407 63),Z3880⟩,⟨⟨(R Z596 u92 92),(R Z5322 u115 115),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1623 28),(R Z7078 u44 44),(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R u63 Z2839 63),(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4540 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z891 84),(R (R Z5540 u93 93) u124 124),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1974,Z7607,Z1974,Z1974⟩,Z3443⟩,⟨⟨(R u7 Z314 7),Z4829,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z6081,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2188 u122 122),Z3716⟩,⟨⟨Z482,(R Z5204 u117 117),Z482,Z482⟩,⟨(R u28 Z1401 28),Z6890,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4000⟩,⟨⟨(R Z677 u46 46),(R Z5348 u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1700 65),(R Z7154 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2935 57),Z4280⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4616 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z942 u20 20),(R Z5612 u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2012 71),(R Z7783 u44 44),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3505⟩,⟨⟨(R u7 Z336 7),Z4921,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,Z6733,Z1210,Z1210⟩,Z2236,Z3803⟩,⟨⟨Z515,(R (R Z5231 u93 93) u117 117),Z515,Z515⟩,⟨(R u62 Z1504 62),(R Z6928 u44 44),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u116 (R u114 Z2598 114) 116),Z4064⟩,⟨⟨(R u7 Z716 7),(R Z5398 u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u114 Z1757 114),Z7241,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u62 (R u57 Z2972 57) 62),Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4715 u117 117) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,(R Z5736 u124 124),Z1032,Z1032⟩,(R u36 Z2048 36),Z3583⟩,⟨⟨(R u71 Z369 71),(R Z4948 u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1288,Z6785,Z1288,Z1288⟩,(R (R u109 Z2342 109) u125 125),Z3858⟩,⟨⟨(R u28 Z552 28),(R Z5283 u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u63 Z1572 63),(R Z7005 u44 44),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u62 Z2781 62),Z4191⟩,⟨⟨Z783,Z5433,Z783,Z783⟩,⟨(R u36 Z1825 36),(R Z7303 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z3207 126),(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4443,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R Z5501 u115 115) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1946 u46 46),(R Z7535 u44 44),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3373⟩,⟨⟨Z290,(R Z4794 u115 115),Z290,Z290⟩,⟨(R Z1128 u94 94),(R (R Z5845 u115 115) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u121 (R u109 Z2128 109) 121),Z3665⟩,⟨⟨Z459,(R Z5019 u124 124),Z459,Z459⟩,⟨Z1384,(R Z6865 u44 44),Z1384,Z1384⟩,(R u63 Z2420 63),Z3884⟩,⟨⟨Z620,(R Z5327 u93 93),Z620,Z620⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7102,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R (R (R Z2874 u115 115) u117 117) u120 120),Z4256⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4548 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R Z5570 u93 93) u124 124),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u7 Z1981 7),(R Z7627 u44 44),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3458⟩,⟨⟨(R u71 Z318 71),(R Z4835 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z6585 u44 44),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2213 u44 44),Z3754⟩,⟨⟨Z486,Z5209,Z486,Z486⟩,⟨(R u28 Z1410 28),Z6895,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2493,Z4022⟩,⟨⟨Z687,(R Z5370 u120 120),Z687,Z687⟩,⟨Z1706,Z7181,Z1706,Z1706⟩,(R u57 Z2945 57),(R Z4296 u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4662 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u115 115),Z5618,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2019 71),(R Z7808 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3524⟩,⟨⟨(R u7 Z341 7),Z4926,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R Z6744 u44 44),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2240,Z3823⟩,⟨⟨Z522,(R Z5242 u115 115),Z522,Z522⟩,⟨(R u62 Z1513 62),Z6937,(R u62 Z1513 62),(R u62 Z1513 62)⟩,Z2632,Z4082⟩,⟨⟨(R u7 Z723 7),(R (R Z5408 u115 115) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1768 36),Z7264,(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u57 Z3021 57),Z4334⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4723 u120 120) u124 124),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1072 u117 117),(R (R Z5750 u120 120) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2078 u100 100),Z3594⟩,⟨⟨(R u1 Z389 1),Z4953,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1300 28),Z6798,(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R (R u109 Z2347 109) u125 125),Z3862⟩,⟨⟨(R u28 Z563 28),(R (R Z5303 u115 115) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z7021,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u126 (R u114 Z2815 114) 126),Z4196⟩,⟨⟨Z798,(R Z5439 u117 117),Z798,Z798⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z7366 u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4403 u93 93) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4461 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),(R Z5511 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1951,(R Z7557 u44 44),Z1951,Z1951⟩,Z3386⟩,⟨⟨Z294,(R Z4799 u93 93),Z294,Z294⟩,⟨(R u7 Z1137 7),(R (R (R Z5863 u115 115) u117 117) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2162 u44 44) u46 46),Z3675⟩,⟨⟨Z472,(R (R Z5052 u117 117) u124 124),Z472,Z472⟩,⟨(R Z1389 u92 92),(R Z6878 u44 44),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2432,Z3976⟩,⟨⟨Z652,(R (R Z5336 u93 93) u117 117),Z652,Z652⟩,⟨(R u1 Z1663 1),(R Z7114 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2881,Z4263⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4582 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,(R (R (R Z5582 u93 93) u117 117) u124 124),Z907,Z907⟩,⟨(R u7 Z1990 7),Z7726,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3472⟩,⟨⟨(R u71 Z325 71),(R Z4857 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z6713,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2221,Z3760⟩,⟨⟨Z490,(R Z5219 u120 120),Z490,Z490⟩,⟨(R u28 (R Z1419 u20 20) 28),Z6900,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,(R Z2504 u128 128),(R Z4038 u120 120)⟩,⟨⟨(R Z701 u94 94),(R Z5378 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1725 36),Z7197,(R u36 Z1725 36),(R u36 Z1725 36)⟩,(R u121 Z2956 121),(R Z4303 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z4668 u124 124),Z88,Z88⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5623 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z2030,(R Z7845 u44 44),Z2030,Z2030⟩,Z3547⟩,⟨⟨(R u71 Z361 71),(R Z4934 u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),Z6755,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2275,Z3829⟩,⟨⟨(R Z540 u79 79),(R Z5264 u117 117),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u62 Z1519 62),Z6946,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2735,(R Z4103 u115 115)⟩,⟨⟨Z770,(R (R Z5413 u117 117) u124 124),Z770,Z770⟩,⟨Z1802,(R Z7274 u44 44),Z1802,Z1802⟩,(R u63 (R u57 Z3031 57) 63),(R Z4351 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4738,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R Z5783 u117 117) u120 120),Z1077,Z1077⟩,(R (R Z2082 u100 100) u120 120),Z3613⟩,⟨⟨(R u65 Z418 65),(R Z4966 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6809,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,(R u126 (R u109 Z2384 109) 126),Z3868⟩,⟨⟨Z577,(R (R Z5308 u117 117) u124 124),Z577,Z577⟩,⟨Z1606,Z7046,Z1606,Z1606⟩,Z2826,Z4214⟩,⟨⟨Z804,(R Z5460 u117 117),Z804,Z804⟩,⟨(R Z1897 u45 45),(R Z7392 u44 44),(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z3318,(R (R Z4413 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4429,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u79 79),(R Z5471 u124 124),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1924,(R Z7457 u44 44),Z1924,Z1924⟩,Z3327⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4784,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,(R (R Z5808 u115 115) u120 120),Z1103,Z1103⟩,(R u121 (R u109 Z2115 109) 121),Z3647⟩,⟨⟨(R u65 Z430 65),(R (R Z4977 u93 93) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1346 28),Z6848,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u126 Z2393 126),Z3877⟩,⟨⟨Z590,Z5317,Z590,Z590⟩,⟨Z1614,(R Z7064 u44 44),Z1614,Z1614⟩,(R u63 Z2834 63),(R Z4235 u115 115)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4534 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z886 u20 20) u50 50),(R (R Z5537 u93 93) u115 115),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1971,(R Z7601 u44 44),Z1971,Z1971⟩,Z3425⟩,⟨⟨(R u7 Z304 7),(R (R Z4824 u93 93) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z6057,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2185 u122 122),Z3712⟩,⟨⟨Z479,Z5197,Z479,Z479⟩,⟨(R u28 Z1397 28),Z6887,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3990⟩,⟨⟨Z664,Z5343,Z664,Z664⟩,⟨(R u65 Z1694 65),Z7145,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2903 u52 52) u64 64),Z4274⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4603 u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z5605 u120 120),Z935,Z935⟩,⟨(R u7 Z1997 7),Z7777,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3500⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4896 u115 115) u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R Z1204 u20 20),Z6724,(R Z1204 u20 20),(R Z1204 u20 20)⟩,Z2226,Z3787⟩,⟨⟨Z500,(R Z5226 u93 93),Z500,Z500⟩,⟨(R Z1470 u61 61),Z6918,(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R u57 Z2521 57),Z4058⟩,⟨⟨(R u7 Z710 7),(R Z5386 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u114 Z1746 114),(R Z7223 u44 44),(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4703 u115 115) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5647 u117 117) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u36 Z2042 36),Z3570⟩,⟨⟨(R u71 Z366 71),Z4941,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1276 121),Z6764,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2293 u100 100) u124 124),Z3839⟩,⟨⟨Z546,(R Z5275 u124 124),Z546,Z546⟩,⟨(R u63 Z1560 63),(R Z6978 u44 44),(R u63 Z1560 63),(R u63 Z1560 63)⟩,Z2772,(R Z4114 u124 124)⟩,⟨⟨Z779,(R (R Z5428 u93 93) u120 120),Z779,Z779⟩,⟨(R Z1817 u115 115),(R Z7289 u44 44),(R Z1817 u115 115),(R Z1817 u115 115)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4436,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z830 1),(R Z5492 u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1934,(R Z7483 u44 44),Z1934,Z1934⟩,Z3355⟩,⟨⟨Z269,Z4789,Z269,Z269⟩,⟨(R Z1124 u94 94),(R (R Z5814 u120 120) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u121 Z2123 121),Z3654⟩,⟨⟨Z452,(R Z4987 u117 117),Z452,Z452⟩,⟨Z1378,Z6855,Z1378,Z1378⟩,(R u63 Z2409 63),Z3881⟩,⟨⟨(R Z597 u92 92),(R Z5323 u117 117),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1640,Z7087,Z1640,Z1640⟩,(R u63 Z2843 63),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4542 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z5556 u93 93) u120 120),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1975,Z7613,Z1975,Z1975⟩,Z3445⟩,⟨⟨(R u7 Z315 7),Z4831,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),Z6133,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2189,Z3718⟩,⟨⟨Z483,(R Z5205 u120 120),Z483,Z483⟩,⟨(R u28 Z1404 28),Z6892,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2485,Z4010⟩,⟨⟨(R Z678 u46 46),(R Z5349 u120 120),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1701 65),(R Z7163 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2939 57),Z4286⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4653 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z943,(R Z5613 u117 117),Z943,Z943⟩,⟨(R u71 Z2013 71),Z7790,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3506⟩,⟨⟨(R u7 Z338 7),Z4922,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1213 84),Z6740,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2237,Z3805⟩,⟨⟨Z517,(R (R Z5232 u93 93) u120 120),Z517,Z517⟩,⟨(R u62 Z1507 62),Z6932,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R u116 (R u114 Z2599 114) 116),(R Z4068 u93 93)⟩,⟨⟨(R u7 Z719 7),(R Z5399 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u114 Z1758 114),Z7257,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z3018,Z4319⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4716 u117 117) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1044,(R (R Z5745 u115 115) u124 124),Z1044,Z1044⟩,(R u36 Z2049 36),Z3585⟩,⟨⟨(R u71 Z370 71),(R Z4949 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1290 28),Z6786,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R (R u109 Z2344 109) u125 125),Z3859⟩,⟨⟨(R u28 Z554 28),(R Z5294 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1574,Z7008,Z1574,Z1574⟩,(R u62 Z2786 62),Z4192⟩,⟨⟨Z784,Z5434,Z784,Z784⟩,⟨(R u36 Z1831 36),Z7306,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4452 u115 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),(R (R Z5503 u117 117) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1948 u46 46),Z7538,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3382⟩,⟨⟨Z291,(R Z4795 u117 117),Z291,Z291⟩,⟨Z1129,(R (R Z5847 u117 117) u120 120),Z1129,Z1129⟩,Z2136,Z3670⟩,⟨⟨Z467,(R Z5026 u120 120),Z467,Z467⟩,⟨Z1385,Z6866,Z1385,Z1385⟩,(R Z2423 u45 45),Z3885⟩,⟨⟨(R Z625 u45 45),(R Z5329 u93 93),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7106,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4562,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),(R (R (R Z5578 u93 93) u115 115) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1984 7),Z7659,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3469⟩,⟨⟨(R u71 Z319 71),(R Z4836 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),Z6597,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2217,Z3756⟩,⟨⟨Z487,Z5211,Z487,Z487⟩,⟨(R u28 Z1413 28),Z6896,(R u28 Z1413 28),(R u28 Z1413 28)⟩,Z2498,(R Z4030 u115 115)⟩,⟨⟨Z689,(R Z5371 u124 124),Z689,Z689⟩,⟨Z1712,Z7187,Z1712,Z1712⟩,(R u57 Z2947 57),(R Z4297 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4665 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z997 84),(R Z5620 u115 115),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2021 71),(R Z7823 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3531⟩,⟨⟨(R u7 Z342 7),Z4927,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1232 u120 120),Z6748,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2241,Z3826⟩,⟨⟨Z523,(R Z5243 u117 117),Z523,Z523⟩,⟨(R u62 Z1515 62),Z6939,(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R Z2634 u52 52),Z4084⟩,⟨⟨(R u7 Z725 7),(R (R Z5409 u115 115) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1771 36),Z7265,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R u57 Z3022 57),Z4342⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4724 u120 120) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5758 u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R (R Z2079 u100 100) u120 120),Z3596⟩,⟨⟨(R u1 Z398 1),(R Z4962 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1302 28),Z6799,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u126 (R u109 Z2377 109) 126),Z3863⟩,⟨⟨Z573,(R (R Z5304 u115 115) u120 120),Z573,Z573⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z7030,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u126 (R u114 Z2816 114) 126),(R Z4200 u93 93)⟩,⟨⟨Z800,(R Z5440 u120 120),Z800,Z800⟩,⟨Z1871,Z7369,Z1871,Z1871⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4462 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R (R Z5516 u93 93) u115 115),Z859,Z859⟩,⟨Z1954,(R Z7563 u44 44),Z1954,Z1954⟩,Z3388⟩,⟨⟨Z295,Z4800,Z295,Z295⟩,⟨(R u7 Z1139 7),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2175,Z3677⟩,⟨⟨Z473,(R (R Z5054 u120 120) u124 124),Z473,Z473⟩,⟨(R Z1390 u92 92),(R Z6880 u44 44),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u109 Z2438 109),Z3982⟩,⟨⟨Z653,(R (R Z5337 u93 93) u120 120),Z653,Z653⟩,⟨(R u1 Z1666 1),Z7120,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2888,Z4264⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4584 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u114 Z908 114),(R (R (R Z5584 u93 93) u120 120) u124 124),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u7 Z1992 7),(R Z7729 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3489⟩,⟨⟨(R u71 Z326 71),(R Z4866 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1182,Z6714,Z1182,Z1182⟩,Z2222,Z3762⟩,⟨⟨Z491,(R Z5220 u124 124),Z491,Z491⟩,⟨(R u28 (R Z1420 u20 20) 28),Z6902,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,(R Z2505 u128 128),(R Z4040 u120 120)⟩,⟨⟨(R Z702 u94 94),(R Z5379 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1727 36),(R Z7198 u44 44),(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u121 Z2957 121),(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4695 u115 115) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5633 u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u36 Z2035 36),Z3550⟩,⟨⟨(R u71 Z362 71),(R Z4935 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1248 57),Z6756,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2281,Z3830⟩,⟨⟨(R Z541 u79 79),(R Z5265 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u62 Z1520 62),Z6947,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2740 u61 61),(R Z4104 u115 115)⟩,⟨⟨Z771,(R (R Z5415 u120 120) u124 124),Z771,Z771⟩,⟨(R Z1813 u100 100),Z7275,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u57 Z3032 57),(R Z4352 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4749 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R (R Z5784 u117 117) u124 124),Z1079,Z1079⟩,Z2083,Z3620⟩,⟨⟨(R u65 Z421 65),(R Z4969 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6810,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R u126 Z2386 126),Z3873⟩,⟨⟨Z579,(R (R Z5310 u120 120) u124 124),Z579,Z579⟩,⟨(R u28 Z1607 28),Z7048,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u63 Z2827 63),Z4216⟩,⟨⟨(R Z805 u79 79),(R Z5461 u120 120),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u109 Z1899 109),(R Z7394 u44 44),(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z3321,(R (R Z4414 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4431,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5476 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1925,Z7460,Z1925,Z1925⟩,Z3335⟩,⟨⟨Z247,(R Z4785 u93 93),Z247,Z247⟩,⟨Z1114,(R (R Z5809 u115 115) u124 124),Z1114,Z1114⟩,(R u121 Z2117 121),Z3649⟩,⟨⟨Z436,Z4980,Z436,Z436⟩,⟨(R u28 Z1347 28),Z6849,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2394 126),Z3878⟩,⟨⟨(R Z593 u92 92),Z5318,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1617 28),Z7070,(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R u63 Z2836 63),(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4535 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5538 u93 93) u117 117),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1972,Z7604,Z1972,Z1972⟩,Z3427⟩,⟨⟨(R u7 Z305 7),Z4827,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),Z6065,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2186 u122 122),Z3713⟩,⟨⟨Z480,Z5201,Z480,Z480⟩,⟨(R u28 Z1398 28),Z6888,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z3996 u93 93)⟩,⟨⟨(R Z674 u46 46),Z5345,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u65 Z1695 65),Z7147,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2904 u52 52) u64 64),Z4276⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4610 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z938 u20 20),(R Z5606 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2007 71),(R Z7778 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3501⟩,⟨⟨Z334,(R (R Z4899 u117 117) u124 124),Z334,Z334⟩,⟨(R Z1207 u20 20),Z6726,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2232,Z3789⟩,⟨⟨Z503,(R Z5228 u93 93),Z503,Z503⟩,⟨(R Z1471 u61 61),Z6920,(R Z1471 u61 61),(R Z1471 u61 61)⟩,(R u121 (R u114 Z2541 114) 121),Z4060⟩,⟨⟨(R u7 Z713 7),(R Z5387 u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u114 Z1755 114),Z7224,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4704 u115 115) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R (R Z5648 u117 117) u124 124),Z1023,Z1023⟩,Z2044,Z3581⟩,⟨⟨(R u71 Z367 71),Z4942,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),Z6774,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2294 u100 100) u124 124),Z3840⟩,⟨⟨(R u28 Z549 28),(R Z5281 u117 117),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u63 Z1562 63),Z6983,(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u62 Z2774 62),(R Z4116 u124 124)⟩,⟨⟨Z780,(R (R Z5429 u93 93) u124 124),Z780,Z780⟩,⟨(R u36 Z1819 36),Z7295,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 Z3192 62),(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4441,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z5499 u115 115) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R Z7485 u44 44),Z1937,Z1937⟩,Z3357⟩,⟨⟨Z287,Z4790,Z287,Z287⟩,⟨(R Z1126 u94 94),(R (R Z5843 u115 115) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u121 Z2125 121),Z3656⟩,⟨⟨Z453,(R Z4989 u124 124),Z453,Z453⟩,⟨Z1379,(R Z6859 u44 44),Z1379,Z1379⟩,(R u63 Z2411 63),Z3882⟩,⟨⟨(R Z598 u92 92),(R Z5324 u120 120),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7090,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z4254⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4544 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z899 114),(R (R Z5557 u93 93) u124 124),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1976,Z7615,Z1976,Z1976⟩,Z3446⟩,⟨⟨(R u7 Z316 7),(R Z4833 u115 115),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z6257,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2207,Z3719⟩,⟨⟨Z484,(R Z5206 u124 124),Z484,Z484⟩,⟨(R u28 Z1406 28),Z6893,(R u28 Z1406 28),(R u28 Z1406 28)⟩,Z2487,Z4012⟩,⟨⟨Z679,(R Z5350 u124 124),Z679,Z679⟩,⟨(R u65 Z1703 65),(R Z7167 u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2940 57),(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4654 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),(R Z5614 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2016 71),(R Z7793 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3517⟩,⟨⟨(R u7 Z339 7),(R Z4923 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1219 84),Z6741,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2238,Z3806⟩,⟨⟨Z518,(R (R Z5233 u93 93) u124 124),Z518,Z518⟩,⟨(R u62 Z1509 62),Z6933,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u116 (R u114 Z2602 114) 116),Z4070⟩,⟨⟨(R u7 Z720 7),(R Z5400 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z7258,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u63 (R u57 Z3019 57) 63),Z4320⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4721 u120 120) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1046,(R (R Z5747 u117 117) u120 120),Z1046,Z1046⟩,Z2071,Z3589⟩,⟨⟨Z386,(R Z4950 u124 124),Z386,Z386⟩,⟨(R u28 Z1291 28),Z6788,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R u109 Z2345 109) u125 125),Z3860⟩,⟨⟨(R u28 Z558 28),(R Z5295 u120 120),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1584,Z7011,Z1584,Z1584⟩,(R u62 Z2787 62),Z4194⟩,⟨⟨Z796,Z5436,Z796,Z796⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z7339 u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,(R u63 Z3231 63),(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4454 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),(R (R Z5504 u117 117) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1949 u46 46),(R Z7548 u44 44),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3384⟩,⟨⟨Z292,(R Z4796 u120 120),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z5848 u117 117) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2157 u44 44) u46 46),Z3671⟩,⟨⟨Z469,(R (R Z5049 u115 115) u124 124),Z469,Z469⟩,⟨Z1387,(R Z6874 u44 44),Z1387,Z1387⟩,(R u109 Z2428 109),Z3947⟩,⟨⟨(R u109 Z632 109),(R Z5333 u93 93),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7110,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z4260 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z4571 u115 115),Z35,Z35⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R (R Z5579 u93 93) u115 115) u124 124),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u7 Z1986 7),Z7672,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3470⟩,⟨⟨(R u71 Z321 71),Z4852,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),Z6649,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2219,Z3758⟩,⟨⟨Z488,Z5212,Z488,Z488⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z6897 u44 44),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,(R Z2501 u128 128),(R Z4031 u115 115)⟩,⟨⟨Z691,Z5375,Z691,Z691⟩,⟨(R u36 Z1714 36),Z7194,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R (R u57 Z2948 57) u61 61),(R Z4299 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4666 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5621 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u71 Z2022 71),(R Z7827 u44 44),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3545⟩,⟨⟨(R u7 Z343 7),(R Z4932 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,Z6749,Z1235,Z1235⟩,Z2269,Z3827⟩,⟨⟨Z529,(R Z5244 u120 120),Z529,Z529⟩,⟨(R u62 Z1516 62),Z6941,(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R Z2635 u52 52),Z4086⟩,⟨⟨Z758,(R (R Z5410 u115 115) u124 124),Z758,Z758⟩,⟨(R u36 Z1773 36),Z7267,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u63 (R u57 Z3029 57) 63),Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4734,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5771 u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R Z2080 u120 120),Z3609⟩,⟨⟨(R u1 Z402 1),(R Z4963 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1313,Z6801,Z1313,Z1313⟩,(R u126 (R u109 Z2380 109) 126),Z3864⟩,⟨⟨Z574,(R (R Z5305 u115 115) u124 124),Z574,Z574⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z7031 u44 44),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,(R u126 Z2818 126),Z4204⟩,⟨⟨Z801,(R Z5441 u124 124),Z801,Z801⟩,⟨(R Z1893 u45 45),(R Z7384 u44 44),(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4410 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4463 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5517 u93 93) u117 117),Z864,Z864⟩,⟨Z1957,(R Z7574 u44 44),Z1957,Z1957⟩,Z3390⟩,⟨⟨Z296,(R Z4809 u117 117),Z296,Z296⟩,⟨(R u7 Z1141 7),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2177,Z3707⟩,⟨⟨Z476,Z5193,Z476,Z476⟩,⟨(R Z1391 u92 92),Z6884,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2452 u79 79) u127 127),Z3984⟩,⟨⟨Z654,(R (R Z5338 u93 93) u124 124),Z654,Z654⟩,⟨(R u1 Z1672 1),Z7123,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z2899 u52 52) u64 64),Z4270⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4594,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u114 Z909 114),Z5598,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u7 Z1993 7),Z7769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3493⟩,⟨⟨(R u71 Z328 71),(R Z4874 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1186,Z6715,Z1186,Z1186⟩,Z2223,Z3763⟩,⟨⟨Z492,(R Z5222 u93 93),Z492,Z492⟩,⟨Z1449,Z6903,Z1449,Z1449⟩,(R Z2506 u128 128),(R Z4042 u124 124)⟩,⟨⟨(R Z703 u94 94),(R Z5380 u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1737 u50 50),Z7201,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u121 Z2961 121),(R Z4306 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4699 u115 115) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5635 u120 120),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u36 Z2036 36),Z3563⟩,⟨⟨(R u71 Z363 71),Z4937,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),Z6757,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R Z2289 u100 100) u124 124),Z3831⟩,⟨⟨Z543,(R Z5266 u124 124),Z543,Z543⟩,⟨Z1553,Z6950,Z1553,Z1553⟩,(R Z2741 u61 61),(R Z4108 u117 117)⟩,⟨⟨Z774,(R Z5418 u93 93),Z774,Z774⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7283 u44 44),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,(R u57 Z3033 57),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4768,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5786 u120 120) u124 124),Z1082,Z1082⟩,(R u57 Z2086 57),Z3641⟩,⟨⟨(R u65 Z424 65),(R (R Z4974 u93 93) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6811,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u126 Z2388 126),Z3874⟩,⟨⟨Z581,(R Z5313 u93 93),Z581,Z581⟩,⟨Z1609,(R Z7049 u44 44),Z1609,Z1609⟩,Z2828,Z4218⟩,⟨⟨(R Z806 u79 79),(R Z5462 u124 124),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u109 Z1902 109),Z7437,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z3322,(R (R Z4415 u93 93) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4432,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5479 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1927,Z7473,Z1927,Z1927⟩,Z3351⟩,⟨⟨Z267,Z4786,Z267,Z267⟩,⟨Z1121,(R (R Z5811 u117 117) u120 120),Z1121,Z1121⟩,(R u121 Z2119 121),Z3651⟩,⟨⟨Z440,Z4981,Z440,Z440⟩,⟨(R u28 Z1349 28),Z6851,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2401,Z3879⟩,⟨⟨(R Z595 u92 92),Z5320,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1618 28),Z7073,(R u28 Z1618 28),(R u28 Z1618 28)⟩,Z2838,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4538 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z890 u20 20) u50 50),(R (R Z5539 u93 93) u120 120),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1973,Z7605,Z1973,Z1973⟩,Z3428⟩,⟨⟨(R u7 Z306 7),Z4828,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z6073,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2187 u122 122),Z3715⟩,⟨⟨Z481,(R Z5203 u115 115),Z481,Z481⟩,⟨(R u28 Z1400 28),Z6889,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R (R Z2478 u46 46) u64 64),Z3998⟩,⟨⟨(R Z675 u46 46),(R Z5347 u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1698 65),Z7153,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2933 57),Z4278⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4614 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z5610,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2010 71),Z7781,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3503⟩,⟨⟨(R u7 Z335 7),(R (R Z4901 u120 120) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1209 84),Z6731,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2233,Z3801⟩,⟨⟨Z514,(R (R Z5230 u93 93) u115 115),Z514,Z514⟩,⟨(R Z1472 u61 61),Z6923,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R u121 (R u114 Z2542 114) 121),Z4062⟩,⟨⟨(R u7 Z714 7),(R Z5388 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1756,Z7231,Z1756,Z1756⟩,(R u62 (R u57 Z2971 57) 62),Z4317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4712 u117 117) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1027,(R (R Z5650 u120 120) u124 124),Z1027,Z1027⟩,(R u36 Z2047 36),Z3582⟩,⟨⟨(R u71 Z368 71),Z4945,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1282 u93 93),Z6780,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R u109 Z2336 109),Z3854⟩,⟨⟨Z551,(R Z5282 u120 120),Z551,Z551⟩,⟨(R u63 Z1566 63),Z7003,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u62 Z2780 62),Z4189⟩,⟨⟨Z781,Z5432,Z781,Z781⟩,⟨(R u36 Z1822 36),Z7298,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4442,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z5500 u115 115) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u46 46),Z7513,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3372⟩,⟨⟨Z289,Z4792,Z289,Z289⟩,⟨(R Z1127 u94 94),(R (R Z5844 u115 115) u120 120),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u121 (R u109 Z2126 109) 121),Z3663⟩,⟨⟨Z456,(R Z5010 u124 124),Z456,Z456⟩,⟨Z1381,Z6860,Z1381,Z1381⟩,(R u63 Z2418 63),Z3883⟩,⟨⟨Z599,(R Z5325 u124 124),Z599,Z599⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7094,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),Z4255⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4546 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z901 84),(R (R Z5569 u93 93) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1977,Z7626,Z1977,Z1977⟩,Z3452⟩,⟨⟨(R u7 Z317 7),(R Z4834 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z6489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2210 u44 44),Z3722⟩,⟨⟨Z485,(R Z5208 u93 93),Z485,Z485⟩,⟨(R u28 Z1407 28),Z6894,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2489,Z4014⟩,⟨⟨Z683,(R Z5369 u117 117),Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z7169 u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u57 Z2941 57),(R Z4295 u115 115)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4655 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z5615 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2018 71),(R Z7799 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3519⟩,⟨⟨(R u7 Z340 7),Z4924,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1220 84),Z6743,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2239,Z3808⟩,⟨⟨Z519,Z5236,Z519,Z519⟩,⟨(R u62 Z1510 62),Z6934,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R u114 Z2611 114) u122 122),Z4072⟩,⟨⟨(R u7 Z722 7),(R Z5401 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,(R Z7261 u44 44),Z1765,Z1765⟩,(R u57 Z3020 57),Z4330⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4722 u120 120) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1049,(R (R Z5748 u117 117) u124 124),Z1049,Z1049⟩,(R (R Z2077 u100 100) u120 120),Z3591⟩,⟨⟨Z387,(R Z4952 u93 93),Z387,Z387⟩,⟨(R u28 Z1299 28),(R Z6789 u44 44),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R (R u109 Z2346 109) u125 125),Z3861⟩,⟨⟨(R u28 Z560 28),(R Z5296 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1600 u79 79) u93 93),Z7017,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,(R u62 Z2792 62),Z4195⟩,⟨⟨Z797,(R Z5438 u115 115),Z797,Z797⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z7364,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4394 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4458 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R (R Z5506 u120 120) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u46 46),Z7551,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3385⟩,⟨⟨Z293,(R Z4797 u124 124),Z293,Z293⟩,⟨(R u7 Z1135 7),(R (R Z5850 u120 120) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2159 u44 44) u46 46),Z3672⟩,⟨⟨Z470,(R (R Z5051 u117 117) u120 120),Z470,Z470⟩,⟨(R Z1388 u92 92),Z6877,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u109 Z2429 109),Z3974⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z5335 u93 93) u115 115),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1659,Z7113,Z1659,Z1659⟩,(R (R (R Z2877 u115 115) u117 117) u127 127),Z4262⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4578 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u7 Z1987 7),Z7717,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3471⟩,⟨⟨(R u71 Z322 71),(R Z4856 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),Z6685,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2220,Z3759⟩,⟨⟨Z489,(R Z5218 u117 117),Z489,Z489⟩,⟨(R u28 (R Z1416 u20 20) 28),Z6898,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,(R Z2503 u128 128),(R Z4032 u115 115)⟩,⟨⟨(R Z699 u94 94),(R Z5377 u115 115),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1723 36),Z7195,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2955 121),(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4667 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5622 u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u71 Z2023 71),(R Z7829 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3546⟩,⟨⟨(R u7 Z344 7),(R Z4933 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),Z6751,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2272,Z3828⟩,⟨⟨Z535,(R Z5245 u124 124),Z535,Z535⟩,⟨(R u62 Z1518 62),(R Z6942 u44 44),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R Z2638 u52 52),Z4094⟩,⟨⟨Z762,(R (R Z5412 u117 117) u120 120),Z762,Z762⟩,⟨Z1791,Z7273,Z1791,Z1791⟩,(R u63 (R u57 Z3030 57) 63),(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4735,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R (R Z5781 u115 115) u124 124),Z1076,Z1076⟩,(R (R Z2081 u100 100) u120 120),Z3611⟩,⟨⟨(R u65 Z415 65),(R Z4964 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z6802 u44 44),Z1322,Z1322⟩,(R u126 (R u109 Z2382 109) 126),Z3866⟩,⟨⟨Z576,(R (R Z5307 u117 117) u120 120),Z576,Z576⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z7038,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2825,Z4212⟩,⟨⟨Z803,(R Z5459 u115 115),Z803,Z803⟩,⟨Z1894,(R Z7388 u44 44),Z1894,Z1894⟩,Z3317,(R (R Z4412 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4464 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,(R (R Z5518 u93 93) u120 120),Z869,Z869⟩,⟨Z1962,Z7597,Z1962,Z1962⟩,Z3422⟩,⟨⟨Z297,(R Z4811 u124 124),Z297,Z297⟩,⟨(R u7 Z1143 7),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2180,Z3708⟩,⟨⟨Z477,(R Z5194 u93 93),Z477,Z477⟩,⟨(R Z1392 u92 92),Z6885,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2454,Z3986⟩,⟨⟨Z657,Z5341,Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z7124 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2900 u52 52) u64 64),Z4271⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4601 u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u114 Z910 114),(R Z5603 u115 115),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u7 Z1995 7),Z7771,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3496⟩,⟨⟨(R u71 Z329 71),(R Z4886 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,Z6718,Z1197,Z1197⟩,Z2224,Z3764⟩,⟨⟨Z493,(R Z5224 u93 93),Z493,Z493⟩,⟨Z1461,Z6909,Z1461,Z1461⟩,Z2507,(R Z4044 u124 124)⟩,⟨⟨(R Z704 u94 94),Z5383,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,Z7208,Z1743,Z1743⟩,(R u121 Z2962 121),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4701 u115 115) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5636 u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2038,Z3564⟩,⟨⟨(R u71 Z364 71),(R Z4938 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1270 121),Z6759,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2290 u100 100),Z3833⟩,⟨⟨(R Z544 u79 79),(R Z5273 u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1554,Z6974,Z1554,Z1554⟩,(R Z2743 u61 61),(R Z4110 u120 120)⟩,⟨⟨Z776,(R Z5424 u93 93),Z776,Z776⟩,⟨(R (R Z1815 u100 100) u115 115),Z7286,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,(R u121 Z3060 121),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4771,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1098,(R Z5800 u124 124),Z1098,Z1098⟩,(R u57 Z2093 57),Z3644⟩,⟨⟨(R u65 Z427 65),(R (R Z4975 u93 93) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6813,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R u126 Z2390 126),Z3875⟩,⟨⟨Z583,Z5314,Z583,Z583⟩,⟨(R u28 Z1611 28),Z7056,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u63 Z2830 63),Z4220⟩,⟨⟨(R Z807 u79 79),(R Z5468 u115 115),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u109 Z1908 109),Z7455,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z3325,(R (R Z4416 u93 93) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23039 ok23039)
