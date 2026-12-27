import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s30536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807421963) (lf 90117) (lf 90117)) (node (lf 97318390243469) (lf 954857684640038952) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 125357211287616) (lf 6107586627) (lf 6107586627)) (node (lf 17114783927) (lf 138003608305758) (lf 17114783927) (lf 17114783927))) (node (node (lf 80999653353768227677749252) (lf 1144034160575987719) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925158) (lf 1144034160575987752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 868438) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195149) (lf 909801898499457032) (lf 3195149) (lf 3195149))) (node (node (lf 1491095) (lf 105560230330392) (lf 1491095) (lf 1491095)) (node (lf 12953575601) (lf 9371900847131911159852) (lf 12953575601) (lf 12953575601)) (node (lf 55531981545509) (lf 1130500272620437512) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473717) (lf 8191237155624174780436) (lf 3473717) (lf 3473717))) (node (node (lf 1351717) (lf 774704904928591900) (lf 1351717) (lf 1351717)) (node (lf 44535120453641) (lf 8486484158687564480566) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941733) (lf 1130500274499485732) (lf 1941733) (lf 1941733)) (node (lf 3211615) (lf 101166479114282) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597603) (lf 105557411561483) (lf 1597603) (lf 1597603)) (node (lf 1958059) (lf 864793387331960872) (lf 1958059) (lf 1958059)) (node (lf 12544200349672429731908) (lf 9371927879724791709760) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007675) (lf 6051207670890045292552) (lf 1007675) (lf 1007675))) (node (node (lf 5435957261) (lf 981870486713761816) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957843482) (lf 8412535047308448284716) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956382669815962) (lf 17046683754) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227927) (lf 7305577262904345001996) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897410068490) (lf 868376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161600707) (lf 9371981911925203976236) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616135) (lf 1130493675819008012) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309887) (lf 972878684648833046) (lf 3309887) (lf 3309887))) (node (node (lf 125355399856260) (lf 7379562406379015110684) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 109963645616186) (lf 114912455614661) (lf 114912455614661)) (node (lf 15973843120) (lf 1130517866820010022) (lf 15973843120) (lf 15973843120)) (node (lf 3228009) (lf 1071978769453793374) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221568645) (lf 1116987273641295883) (lf 13221568645) (lf 13221568645)) (node (lf 1466419) (lf 105560230330408) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 8486457146985404858440) (lf 47834326425623) (lf 47834326425623)) (node (lf 1126034063100707004) (lf 6494001586253917896712) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 12013723795) (lf 900814488306286616) (lf 12013723795) (lf 12013723795)) (node (lf 12953559197) (lf 7379562415175108132908) (lf 12953559197) (lf 12953559197)) (node (lf 12913148743045081579550) (lf 1117009263874359380) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490077) (lf 101164465848332) (lf 3490077) (lf 3490077))) (node (node (lf 10478164980977407000588) (lf 1026940568519524376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125908377182403) (lf 8043645207327418089526) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1130500273425743892) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260743) (lf 828759099465662500) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663433) (lf 116558702215196) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 139650460008506) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056437) (lf 1130512369932877872) (lf 2056437) (lf 2056437)) (node (lf 3391859) (lf 972891875701358672) (lf 3391859) (lf 3391859)))) (node (node (node (lf 40134926082057) (lf 15301640203) (lf 40134926082057) (lf 40134926082057)) (node (lf 34638307680295) (lf 17046683688) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426767385) (lf 1035937872572366920) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 936849886690279432) (lf 3252619) (lf 3252619))) (node (node (lf 85771907383428) (lf 900822184887795736) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953575607) (lf 900814490588217388) (lf 12953575607) (lf 12953575607)) (node (lf 7181475939) (lf 1026940568922259546) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 6494001592850987663380) (lf 3260715) (lf 3260715))) (node (node (lf 6375596059) (lf 85767678656540) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 12214681654) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196222757368004680) (lf 1130525562327777302) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473749) (lf 7969786164642314584102) (lf 3473749) (lf 3473749))) (node (node (lf 12550774955) (lf 1035913683047989276) (lf 12550774955) (lf 12550774955)) (node (lf 6375989319) (lf 1035930175990972474) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 138001460822078) (lf 2007253) (lf 2007253)) (lf 3416479)))) (node (node (node (node (lf 155659) (lf 837755296490422283) (lf 155659) (lf 155659)) (node (lf 6936768500368374268044) (lf 94565113888808) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 139650862661696) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161192) (lf 6051162634893771505672) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 95118293049477) (lf 1144039658134208523) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 1144039658134208552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 50033349713947) (lf 126458467762266) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 972852293282758664) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 109956934729752) (lf 48929945346057) (lf 48929945346057)) (node (lf 869299194305118384) (lf 94565114232876) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13134568226422340206660) (lf 1130512367248523272) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3408183) (lf 936830093333495828) (lf 3408183) (lf 3408183))) (node (node (lf 3020234789) (lf 100066027552796) (lf 3020234789) (lf 3020234789)) (node (lf 48933703852101) (lf 8486529194683838267446) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 1130507971080994852) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342687) (lf 891809490222497840) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 125351036780555) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731369638) (lf 1026922976333217832) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12544200349672429617172) (lf 9372062987713613070400) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1007725) (lf 675614717875765256) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 1116978477548142616) (lf 1204243) (lf 1204243)) (node (lf 105015911276715) (lf 9371765739143089799212) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 116555346788436) (lf 6241820701) (lf 6241820701)) (node (lf 3408153) (lf 8191020978444014092300) (lf 3408153) (lf 3408153))) (node (node (lf 120409073868947) (lf 981901273039798296) (lf 120409073868947) (lf 120409073868947)) (node (lf 1613893) (lf 7084387493895012302902) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1130507969470382092) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440961) (lf 828753601236353050) (lf 3440961) (lf 3440961))) (node (node (lf 56627600613411) (lf 8043645193033766928412) (lf 56627600613411) (lf 56627600613411)) (node (lf 114912455614601) (lf 8412616119798322495546) (lf 114912455614601) (lf 114912455614601)) (node (lf 1007735) (lf 1130500274902138922) (lf 1007735) (lf 1007735)) (node (lf 3391851) (lf 891820485338775620) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11074183301) (lf 12482723851) (lf 11074183301) (lf 11074183301)) (node (lf 417811) (lf 109956934729768) (lf 417811) (lf 417811)) (node (lf 103367511405016791359471638) (lf 981894675970048072) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 14093884496544902529118) (lf 7969741112153366380552) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 981879282806915096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 8043645201829859950636) (lf 35738356244535) (lf 35738356244535)) (node (lf 17047478490) (lf 1035947767908483158) (lf 17047478490) (lf 17047478490)) (node (lf 3162407) (lf 6124994653782087483412) (lf 3162407) (lf 3162407))) (node (node (lf 12684861595) (lf 1144039658134208536) (lf 12684861595) (lf 12684861595)) (node (lf 125908377182341) (lf 109963377180726) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720617126) (lf 1130514567077117972) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490121) (lf 972878685588357156) (lf 3490121) (lf 3490121))) (node (node (lf 57727649128485) (lf 126454307012636) (lf 57727649128485) (lf 57727649128485)) (node (lf 14631395522) (lf 954865382698156090) (lf 14631395522) (lf 14631395522)) (node (lf 2023651) (lf 138000521297968) (lf 2023651) (lf 2023651)) (lf 3252619))) (node (node (node (lf 79791760605869319544422404) (lf 17046683659) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 65425170161687) (lf 1035944469373550632) (lf 65425170161687) (lf 65425170161687)) (node (lf 12691900403601361141784) (lf 1144024264971468872) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326211) (lf 855758702970912776) (lf 3326211) (lf 3326211))) (node (node (lf 954848892909928580) (lf 981886979388424216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200551866551) (lf 11543429164) (lf 140200551866551) (lf 140200551866551)) (node (lf 6913024035) (lf 1144034160576118874) (lf 6913024035) (lf 6913024035)) (node (lf 3391789) (lf 6494019607249497178132) (lf 3391789) (lf 3391789))) (node (node (lf 1581213) (lf 85769020833820) (lf 1581213) (lf 1581213)) (node (lf 13423403202) (lf 8043735279319965663286) (lf 13423403202) (lf 13423403202)) (node (lf 59930564976683) (lf 1130494776270176282) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408215) (lf 891813892429758502) (lf 3408215) (lf 3408215))) (node (node (lf 26941055131685) (lf 8486484144393913319452) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252492816) (lf 9372062984415078187066) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147479) (lf 1130525565414785092) (lf 8121147479) (lf 8121147479)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 85767678558219) (lf 548883) (lf 548883)) (node (lf 8707709974640019669132) (lf 864791188308672552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 954868681233039424) (lf 1744981) (lf 1744981)) (node (lf 136905708437720) (lf 6124985639985762959368) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 11544002701) (lf 774704900767711256) (lf 11544002701) (lf 11544002701)) (node (lf 136352328261814) (lf 1144050653250650152) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825607806998102042) (lf 126459138850916) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 5682263784414951669772) (lf 3293455) (lf 3293455))) (node (node (lf 1261056275853262856) (lf 109958276907032) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5570601027) (lf 981879283881033772) (lf 5570601027) (lf 5570601027)) (node (lf 13134568226422339960868) (lf 1130522262853320712) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3391803) (lf 828752501456273430) (lf 3391803) (lf 3391803))) (node (node (lf 6778363941) (lf 7379535384781250838556) (lf 6778363941) (lf 6778363941)) (node (lf 48933166948361) (lf 1116992771199942710) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648386740300103758) (lf 1130496976098770982) (lf 1648386740300103758) (lf 1648386740300103758)) (node (lf 3424613) (lf 936857586492899398) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483134469) (lf 837764092583575559) (lf 2483134469) (lf 2483134469)) (node (lf 35737416605713) (lf 1144016568389681192) (lf 35737416605713) (lf 35737416605713)) (node (lf 9003002018649834406084) (lf 125357748158536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056429) (lf 693629116385280008) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 327704) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029082) (lf 7822257251347178405932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810645) (lf 8486484175180238897236) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 6272568601973985820684) (lf 3195163) (lf 3195163))) (node (node (lf 981886983818403986) (lf 1117009263874179096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55531042054213) (lf 8043618185729653817398) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1130534357749841932) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178821) (lf 7969885237237047148570) (lf 3178821) (lf 3178821))) (node (node (lf 10847144912192706764806) (lf 109961632350236) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 119310502109321) (lf 9371846811632964010042) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007715) (lf 1130514568553513002) (lf 1007715) (lf 1007715)) (node (lf 3539307) (lf 8191291225207982391364) (lf 3539307) (lf 3539307)))) (node (node (node (lf 73735) (lf 1026922976333217803) (lf 73735) (lf 73735)) (node (lf 12282388627) (lf 1144024264971190312) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1117002666804428872) (lf 66526426882133) (lf 66526426882133)) (node (lf 1148555360443678942) (lf 828755799051681800) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5704425491) (lf 1116987273641295896) (lf 5704425491) (lf 5704425491)) (node (lf 69823216705591) (lf 9150449846254446313516) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827025) (lf 1035953265466703958) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 6125057704176870785044) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 1144050653250650136) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276696404100) (lf 8412616117599299239990) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273498665) (lf 1130493676490096662) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178833) (lf 8191210142822503530532) (lf 3178833) (lf 3178833))) (node (node (lf 10920940888539839889416) (lf 954848888681562140) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14631395522) (lf 102261695627322) (lf 14631395522) (lf 14631395522)) (node (lf 2056403) (lf 138003206307928) (lf 2056403) (lf 2056403)) (lf 3449251))) (node (node (node (lf 13422895236) (lf 116555346771979) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957927) (lf 125351037157416) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 125358553464916) (lf 16711885001) (lf 16711885001)) (node (lf 3383707) (lf 7969876220142187741192) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 1144016568389681176) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581121) (lf 11543593004) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 1144050653250650218) (lf 15369789603) (lf 15369789603)) (node (lf 3178801) (lf 882806691967041556) (lf 3178801) (lf 3178801))) (node (node (lf 2885984291) (lf 6862963500321660567580) (lf 2885984291) (lf 2885984291)) (node (lf 15436669122) (lf 9371900852629469298742) (lf 15436669122) (lf 15436669122)) (node (lf 109412288176133265261609034) (lf 1130507970409906202) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3277145) (lf 999900283486847014) (lf 3277145) (lf 3277145))) (node (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712329) (lf 8043681241621995257920) (lf 1712329) (lf 1712329)) (node (lf 8523800631) (lf 1130534361642156102) (lf 8523800631) (lf 8523800631)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 1116978477548142603) (lf 1335429) (lf 1335429)) (node (lf 1564849) (lf 981884780365135912) (lf 1564849) (lf 1564849)) (node (lf 51133264076869) (lf 1026926274868330560) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 7305577260705321746440) (lf 2056315) (lf 2056315))) (node (node (lf 647199) (lf 900805692213133336) (lf 647199) (lf 647199)) (node (lf 1531963) (lf 100067101294636) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 15435907174) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227925) (lf 6493920523659648335884) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 704536) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 1026915280154820652) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 1103463281961631756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 6494019608349008805910) (lf 3522875) (lf 3522875))) (node (node (lf 125905692565637) (lf 8412553052910864777244) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 7822284280641524072506) (lf 57729796874249) (lf 57729796874249)) (node (lf 2089199) (lf 138001058676774) (lf 2089199) (lf 2089199)) (node (lf 3359079) (lf 111063023288394) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630814725) (lf 94563771711499) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381381648) (lf 105558888153128) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 9003002018649834291348) (lf 139651399532616) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007229) (lf 828752500516749320) (lf 2007229) (lf 2007229))) (node (node (lf 10403094675) (lf 7113867288) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 8486340038001930223660) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 9150611997831264501844) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 7453250294686092181516) (lf 3326235) (lf 3326235))) (node (node (lf 51129237069837) (lf 126450683002904) (lf 51129237069837) (lf 51129237069837)) (node (lf 97926681115941660810297348) (lf 7379562420672666271798) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127008828350631) (lf 738671711003901972) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342661) (lf 7969741127546529169444) (lf 3342661) (lf 3342661))) (node (node (lf 126456052375714) (lf 8412616103305648078876) (lf 126456052375714) (lf 126456052375714)) (node (lf 972891882211803272) (lf 125356808634426) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 811059) (lf 138000118644778) (lf 811059) (lf 811059)) (node (lf 3309935) (lf 7969930297422576746566) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 12885426187) (lf 1122313) (lf 1122313)) (node (lf 20669939732) (lf 15301640232) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882073) (lf 981894677043822664) (lf 66526426882073) (lf 66526426882073)) (node (lf 9408965512754617893054) (lf 792708308187611144) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 5704491029) (lf 100061329932312) (lf 5704491029) (lf 5704491029)) (node (lf 11732696719070832541726) (lf 900814489246040108) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1777873) (lf 1144040757645852758) (lf 1777873) (lf 1777873)) (node (lf 3522857) (lf 7305649324896429572116) (lf 3522857) (lf 3522857))) (node (node (lf 14832345229) (lf 864776894657396764) (lf 14832345229) (lf 14832345229)) (node (lf 56630687899719) (lf 116560447045686) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 138001058545686) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277139) (lf 936838889426518052) (lf 3277139) (lf 3277139))) (node (node (lf 58827831877675) (lf 954848890023739420) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 9371927876426256826426) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 1130512370872401982) (lf 1728691) (lf 1728691)) (lf 3187075))) (node (node (node (lf 221195) (lf 7114244107) (lf 221195) (lf 221195)) (node (lf 135802102669479) (lf 139646433148968) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189259) (lf 139652204838996) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260681) (lf 7969885227341442498568) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 105558888153112) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691421881) (lf 8043735273822407524396) (lf 106115691421881) (lf 106115691421881)) (node (lf 59930430972003) (lf 1130488177992351752) (lf 59930430972003) (lf 59930430972003)) (node (lf 3326257) (lf 101165002719252) (lf 3326257) (lf 3326257))) (node (node (lf 12013838499) (lf 774704903586414620) (lf 12013838499) (lf 12013838499)) (node (lf 57729259987013) (lf 100062672371766) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 137999044902938) (lf 1941613) (lf 1941613)) (node (lf 3440987) (lf 7969876236634862157862) (lf 3440987) (lf 3440987))) (node (node (lf 103915460059301) (lf 837764092583575592) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933395) (lf 9371846814931498893376) (lf 5704933395) (lf 5704933395)) (node (lf 17114800375) (lf 1130534361910591562) (lf 17114800375) (lf 17114800375)) (lf 94560952975371))))) (node (node (node (node (node (lf 155653) (lf 125351036649483) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 981879282806915112) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 126456722931776) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 1130534363252768862) (lf 16577781943) (lf 16577781943))) (node (node (lf 9887580933094851559428) (lf 1144034160575987723) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 1035953265466703912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 16643981398) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 7969930263337716285448) (lf 3244301) (lf 3244301))) (node (node (lf 12215050386) (lf 1116998268757737496) (lf 12215050386) (lf 12215050386)) (node (lf 12953559225) (lf 981879282807259180) (lf 12953559225) (lf 12953559225)) (node (lf 59930430971973) (lf 138001058430984) (lf 59930430971973) (lf 59930430971973)) (node (lf 3506485) (lf 882786897804951572) (lf 3506485) (lf 3506485))) (node (node (lf 2751766563) (lf 9150359765465805717532) (lf 2751766563) (lf 2751766563)) (node (lf 57730333745223) (lf 981884781439172662) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941677) (lf 134702523777060) (lf 1941677) (lf 1941677)) (node (lf 3244383) (lf 1071957877793341482) (lf 3244383) (lf 3244383)))) (node (node (node (lf 106663500726404) (lf 109955994943495) (lf 106663500726404) (lf 106663500726404)) (node (lf 1564839) (lf 900822184887795752) (lf 1564839) (lf 1564839)) (node (lf 12544200349672429731860) (lf 1026926275271098432) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2089211) (lf 6124994647185017716744) (lf 2089211) (lf 2089211))) (node (node (lf 3288473609) (lf 1026906483658555416) (lf 3288473609) (lf 3288473609)) (node (lf 11585104749883086422042) (lf 8486322023603420708908) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810525) (lf 139654620758136) (lf 1810525) (lf 1810525)) (node (lf 3277079) (lf 7453151215494289850380) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 16643981336) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 1116987273641803820) (lf 15235342531) (lf 15235342531)) (node (lf 61029942616103) (lf 1130494775330652172) (lf 61029942616103) (lf 61029942616103)) (node (lf 3350935) (lf 101165136936982) (lf 3350935) (lf 3350935))) (node (node (lf 1026915284114751620) (lf 105563585773596) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 7822320309438543102010) (lf 119310502125765) (lf 119310502125765)) (node (lf 130857723101360) (lf 1130525563401519142) (lf 130857723101360) (lf 130857723101360)) (node (lf 3309929) (lf 130854232637544) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10000375941) (lf 1144008871808172043) (lf 10000375941) (lf 10000375941)) (node (lf 450611) (lf 1144019866924613672) (lf 450611) (lf 450611)) (node (lf 52232641372183) (lf 954873079279550536) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089087) (lf 828753600028393480) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 11543085080) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 105564659515436) (lf 12684992669) (lf 12684992669)) (node (lf 12913288357382577569822) (lf 1144030862041235540) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3522845) (lf 1071957875780075532) (lf 3522845) (lf 3522845))) (node (node (lf 1279072873654419468) (lf 1144034160575987736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377215173) (lf 8412580088802280210486) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 138001058529300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3293511) (lf 7969786163542802956324) (lf 3293511) (lf 3293511))) (node (node (lf 57727649128487) (lf 10469687324) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175328513094792527882) (lf 954865381355978810) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007267) (lf 1130514568956166192) (lf 2007267) (lf 2007267)) (node (lf 3424627) (lf 999913473465630800) (lf 3424627) (lf 3424627)))) (node (node (node (lf 79790579942186610048679940) (lf 15435874315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34638307680279) (lf 116554004594728) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691760790363645214744) (lf 9150620998433449492552) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260675) (lf 972878683709308936) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 12482723864) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117047) (lf 9150485875051465343020) (lf 140200686117047) (lf 140200686117047)) (node (lf 6778806339) (lf 1035947768177016922) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 828753600833699860) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 981870486713860124) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 136351656640566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282128667113555558440) (lf 137998776467478) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490133) (lf 792724800862027814) (lf 3490133) (lf 3490133))) (node (node (lf 102815948431523) (lf 85769021210652) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 9150620990736868098106) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 1130534361105285182) (lf 2023543) (lf 2023543)) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 864776894657298443) (lf 286731) (lf 286731)) (node (lf 8707709976289488486564) (lf 1116987273641295912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 954868679890862144) (lf 14295916691) (lf 14295916691)) (node (lf 206716307161176) (lf 6272523563778688778248) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 94568470126724) (lf 136347495776267) (lf 94568470126724) (lf 94568470126724)) (node (lf 136902151184567) (lf 1144040757645852712) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 14630600794) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211535) (lf 999873891047030792) (lf 3211535) (lf 3211535))) (node (node (lf 48929945329673) (lf 981894675969933336) (lf 48929945329673) (lf 48929945329673)) (node (lf 1597507) (lf 1116987273641639980) (lf 1597507) (lf 1597507)) (node (lf 13134568226422340206628) (lf 1130514566271811592) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3424567) (lf 972858890352525332) (lf 3424567) (lf 3424567))) (node (node (lf 55528357437477) (lf 7822239228152575868956) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874309) (lf 1026920777712959542) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076833871) (lf 1130514568150859812) (lf 61030076833871) (lf 61030076833871)) (node (lf 3514795) (lf 891820490707484740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 7113867275) (lf 2483101701) (lf 2483101701)) (node (lf 1450033) (lf 1035930175722176552) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 116561655005256) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007709) (lf 828747002958528520) (lf 1007709) (lf 1007709))) (node (node (lf 1543675923) (lf 94560953106456) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 7084387488397454164012) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810651) (lf 1117009263874195540) (lf 1810651) (lf 1810651)) (node (lf 3424537) (lf 666609717644263436) (lf 3424537) (lf 3424537))) (node (node (lf 102265051635858) (lf 1026937269984591896) (lf 102265051635858) (lf 102265051635858)) (node (lf 46734143692867) (lf 7379535399074901999670) (lf 46734143692867) (lf 46734143692867)) (node (lf 56631493189671) (lf 1103492968776024076) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522881) (lf 972878684917268506) (lf 3522881) (lf 3522881))) (node (node (lf 56628540153895) (lf 8412580074508629049372) (lf 56628540153895) (lf 56628540153895)) (node (lf 119310502125705) (lf 8486403096093294919738) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 1130507971483648042) (lf 974947) (lf 974947)) (node (lf 3441003) (lf 7674755369545411149892) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13221666949) (lf 954865381221548043) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 981894675969933352) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 1026930672914841672) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14093884496544902529086) (lf 747672311913824264) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 1026915279751708696) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 8412580083304722071596) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 119853881704534) (lf 1827037) (lf 1827037)) (node (lf 3211559) (lf 828744804740546580) (lf 3211559) (lf 3211559))) (node (node (lf 14832345243) (lf 126450951569432) (lf 14832345243) (lf 14832345243)) (node (lf 1026937276696404162) (lf 7822320307239519846454) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9076870067985174806694) (lf 1130525562193559572) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162443) (lf 101166076461092) (lf 3162443) (lf 3162443))) (node (node (lf 57727112224777) (lf 10469851164) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663170) (lf 9150539925943575281722) (lf 1663170) (lf 1663170)) (node (lf 2023635) (lf 1130534360165761072) (lf 2023635) (lf 2023635)) (lf 3375481))) (node (node (node (lf 79791760605869320014209030) (lf 116554004594699) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11437512784544503578662) (lf 116555346772008) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 9372062992111659581512) (lf 14564368585) (lf 14564368585)) (node (lf 3449251) (lf 7305793433487435923464) (lf 3449251) (lf 3449251))) (node (node (lf 116558702747780) (lf 1026922976333217816) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114325179) (lf 119858310889516) (lf 17114325179) (lf 17114325179)) (node (lf 7181459523) (lf 1117018059967381604) (lf 7181459523) (lf 7181459523)) (node (lf 3440941) (lf 7969759133148945661972) (lf 3440941) (lf 3440941))) (node (node (lf 1573020) (lf 1116978477548240924) (lf 1573020) (lf 1573020)) (node (lf 126457260597442) (lf 8486457137089800208438) (lf 126457260597442) (lf 126457260597442)) (node (lf 61030076801067) (lf 1130496975293464602) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424599) (lf 909828290939273254) (lf 3424599) (lf 3424599))) (node (node (lf 26941055131661) (lf 981870487788011548) (lf 26941055131661) (lf 26941055131661)) (node (lf 1513254010252492816) (lf 109964048269376) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 134703328591940) (lf 8121147447) (lf 8121147447)) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 981870486713761803) (lf 548899) (lf 548899)) (node (lf 8707709976289488437388) (lf 900819985864507432) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972369429) (lf 9150539929242110165056) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905708437688) (lf 6493920521460625080328) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 94568470126724) (lf 819740897712504856) (lf 94568470126724) (lf 94568470126724)) (node (lf 16644513974) (lf 6863008545114027376684) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 15301689444) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 6051198665889813790732) (lf 3326223) (lf 3326223))) (node (node (lf 1261056275853246472) (lf 1117002666804314136) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 5033746499) (lf 9150566939844758159404) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260036) (lf 1130525561388253192) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440955) (lf 7010501420816051503126) (lf 3440955) (lf 3440955))) (node (node (lf 6778298373) (lf 102265050841116) (lf 6778298373) (lf 6778298373)) (node (lf 57729259970569) (lf 1144014369366818870) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648386740300070990) (lf 1130500274633703462) (lf 1648386740300070990) (lf 1648386740300070990)) (node (lf 3457381) (lf 108864000032838) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630618117) (lf 837764092583575563) (lf 4630618117) (lf 4630618117)) (node (lf 35737416572945) (lf 900825483422728232) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406036) (lf 126457259802696) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 116553870016536) (lf 3422773267) (lf 3422773267)) (node (lf 9224227824150619963546) (lf 837764094462738476) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810589) (lf 981901274113589332) (lf 1810589) (lf 1810589)) (node (lf 3244315) (lf 6493929530858903093260) (lf 3244315) (lf 3244315))) (node (node (lf 119859250946194) (lf 1144030862041055256) (lf 119859250946194) (lf 119859250946194)) (node (lf 55531042021381) (lf 8412553067204515938358) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563847118798886) (lf 1130485979774369812) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 936833391868379162) (lf 3195205) (lf 3195205))) (node (node (lf 10847144912192639614982) (lf 7822320292945868685340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013001) (lf 116560715481146) (lf 119311039013001) (lf 119311039013001)) (node (lf 1007699) (lf 1130517867088445482) (lf 1007699) (lf 1007699)) (node (lf 3162479) (lf 936856481612562500) (lf 3162479) (lf 3162479)))) (node (node (node (lf 188423) (lf 102261695397899) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 14227767336) (lf 12550824099) (lf 12550824099)) (node (lf 48934106603545) (lf 1144024264971305032) (lf 48934106603545) (lf 48934106603545)) (node (lf 1148555360443678910) (lf 828759097586614280) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1946361877) (lf 900819985864507416) (lf 1946361877) (lf 1946361877)) (node (lf 69823216705567) (lf 9371810775139363586092) (lf 69823216705567) (lf 69823216705567)) (node (lf 14832836817) (lf 125351439925334) (lf 14832836817) (lf 14832836817)) (node (lf 3326247) (lf 6272631656766815633428) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 774704900767809564) (lf 10537312397) (lf 10537312397)) (node (lf 1630279) (lf 8486403093894271664182) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 1130494776001740822) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211601) (lf 882795693897973796) (lf 3211601) (lf 3211601))) (node (node (lf 10920940892388331913224) (lf 8043735265026314502172) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5436465227) (lf 8412697184591615311930) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 16443179112) (lf 2056371) (lf 2056371)) (lf 3473785))) (node (node (node (lf 13422895236) (lf 1117009263874179083) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 126450683002920) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354006204616) (lf 126458065109076) (lf 136354006204616) (lf 136354006204616)) (node (lf 3178761) (lf 8191237149027105013768) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 900825483422728216) (lf 47832447000599) (lf 47832447000599)) (node (lf 175926223028272) (lf 136350985551916) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 1130480481410842632) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 891813891221798932) (lf 3211569) (lf 3211569))) (node (node (lf 2886000675) (lf 7379472334386467536924) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 981884780365398070) (lf 1646665) (lf 1646665)) (node (lf 109412288176133265261609002) (lf 1130512368456482842) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342681) (lf 101166210678822) (lf 3342681) (lf 3342681))) (node (node (lf 59926672416805) (lf 1144000075715657756) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 8412616123096857378880) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 1130517869235929162) (lf 7986798679) (lf 7986798679)) (lf 3506559)))) (node (node (node (node (lf 1597573) (lf 1144000075715018763) (lf 1597573) (lf 1597573)) (node (lf 1958065) (lf 1026920777309929512) (lf 1958065) (lf 1958065)) (node (lf 51133264076821) (lf 1116998268757917760) (lf 51133264076821) (lf 51133264076821)) (node (lf 1040507) (lf 7674512142180183867400) (lf 1040507) (lf 1040507))) (node (node (lf 9961593097067841011718) (lf 10469212184) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638576050203) (lf 7822239236948668891180) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 136354877866086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277077) (lf 828743704692031500) (lf 3277077) (lf 3277077))) (node (node (lf 85231410240267290920763402) (lf 14630469656) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 9150611975841031946284) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820014244) (lf 1130484879725854732) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211583) (lf 7969786155846221561878) (lf 3211583) (lf 3211583))) (node (node (lf 94569074278532) (lf 8486340029205837201436) (lf 94569074278532) (lf 94569074278532)) (node (lf 57730333745161) (lf 8043645209526441345082) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040730801) (lf 1130507971215212582) (lf 16040730801) (lf 16040730801)) (node (lf 3408231) (lf 972891881070067792) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9463472261) (lf 981879282806915083) (lf 9463472261) (lf 9463472261)) (node (lf 1450157) (lf 981890277923356712) (lf 1450157) (lf 1450157)) (node (lf 52232775721031) (lf 954873077937373256) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941725) (lf 7231862342004387381256) (lf 1941725) (lf 1941725))) (node (node (lf 12013707411) (lf 136347495235608) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 837764095804915756) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 9371972926716181774420) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 7969759128750899150860) (lf 3375389) (lf 3375389))) (node (node (lf 1279038238836817932) (lf 7114244120) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953940565910847266820) (lf 105565330604086) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 135805726941383) (lf 1130493676355878932) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162439) (lf 747687705076613156) (lf 3162439) (lf 3162439))) (node (node (lf 26940786663461) (lf 8486403079600620503068) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 126456320278586) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 1130534359763107882) (lf 679987) (lf 679987)) (node (lf 3342703) (lf 936857581124190278) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40133852209157) (lf 105560230330379) (lf 40133852209157) (lf 40133852209157)) (node (lf 169328146415636) (lf 15435874344) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526426865737) (lf 9150566955237920948296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3187075) (lf 855785093397463048) (lf 3187075) (lf 3187075))) (node (node (lf 83418980732527781374738436) (lf 981884780365135896) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691405495) (lf 8043681230626878980140) (lf 106115691405495) (lf 106115691405495)) (node (lf 122060556402896) (lf 136347495776342) (lf 122060556402896) (lf 122060556402896)) (node (lf 3162411) (lf 7674584206371291693076) (lf 3162411) (lf 3162411))) (node (node (lf 8117414155484147122316) (lf 900805692213231644) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687883331) (lf 12214517814) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738601) (lf 1130507970141470742) (lf 66527500738601) (lf 66527500738601)) (node (lf 3375445) (lf 828755801064947750) (lf 3375445) (lf 3375445))) (node (node (lf 10994520700901422022666) (lf 9150539909450900865052) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302214727) (lf 8486529196882861523002) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1130514569895690302) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3219847))) (node (node (node (lf 352267) (lf 139646433148939) (lf 352267) (lf 352267)) (node (lf 105015642841239) (lf 1026940568519524392) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 14630469718) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293449) (lf 891787499989942280) (lf 3293449) (lf 3293449))) (node (node (lf 12215050386) (lf 981890277923356696) (lf 12215050386) (lf 12215050386)) (node (lf 12953575613) (lf 8412670155297269645356) (lf 12953575613) (lf 12953575613)) (node (lf 57731139264581) (lf 1130493675550572552) (lf 57731139264581) (lf 57731139264581)) (node (lf 3375413) (lf 7305793440084505690132) (lf 3375413) (lf 3375413))) (node (node (lf 15235063971) (lf 8043555121041219354652) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1116992771199778870) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742821) (lf 1130534358689366042) (lf 7315742821) (lf 7315742821)) (node (lf 3473755) (lf 7969885243834116915238) (lf 3473755) (lf 3473755))) (node (node (lf 95119232770189) (lf 864785690750451752) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 116561118134336) (lf 6107619411) (lf 6107619411)) (node (lf 16712130791) (lf 1130525566220091472) (lf 16712130791) (lf 16712130791)) (lf 102258473893899))))) (node (node (node (node (node (lf 286725) (lf 7113736203) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 1026915279751708712) (lf 103915460010125) (lf 103915460010125)) (node (lf 102157552558725185994768402) (lf 12885770304) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 138004682096744) (lf 2039929) (lf 2039929))) (node (node (lf 9887652990688889487364) (lf 125351439925259) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9076626847213796245654) (lf 125351439925288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909905947) (lf 17046683734) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260685) (lf 8191291192222633558024) (lf 3260685) (lf 3260685))) (node (node (lf 13745439023113) (lf 13422362648) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559217) (lf 1026915279752052780) (lf 12953559217) (lf 12953559217)) (node (lf 57731139018789) (lf 1130507969201946632) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522869) (lf 7674737328758622568468) (lf 3522869) (lf 3522869))) (node (node (lf 3020202019) (lf 7084369465202851627036) (lf 3020202019) (lf 3020202019)) (node (lf 48933166964745) (lf 9150566945342316298294) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 101166076616740) (lf 15906676909) (lf 15906676909)) (node (lf 3277151) (lf 101166881767472) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1089541) (lf 116553870016523) (lf 1089541) (lf 1089541)) (node (lf 1958055) (lf 12482723880) (lf 1958055) (lf 1958055)) (node (lf 12544182333624451366932) (lf 9371972915721065496640) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056411) (lf 6493929528659879837704) (lf 2056411) (lf 2056411))) (node (node (lf 5435957257) (lf 1035913683047514136) (lf 5435957257) (lf 5435957257)) (node (lf 105016045559963) (lf 819749697295401004) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869909) (lf 981901273039814740) (lf 6241869909) (lf 6241869909)) (node (lf 3293463) (lf 7674512144379207122956) (lf 3293463) (lf 3293463))) (node (node (lf 120407060603027) (lf 17046683672) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1144008871808679980) (lf 14161633475) (lf 14161633475)) (node (lf 65427989127207) (lf 1130496974353940492) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375425) (lf 1071957876451164182) (lf 3375425) (lf 3375425))) (node (node (lf 125355869642884) (lf 7822284264148849655836) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 900822185827434554) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973613744) (lf 137999850209318) (lf 15973613744) (lf 15973613744)) (node (lf 3342697) (lf 7674737355146901635140) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074117765) (lf 1026920777309929483) (lf 11074117765) (lf 11074117765)) (node (lf 483379) (lf 13422362664) (lf 483379) (lf 483379)) (node (lf 103367511432038939215151174) (lf 9150539933640156676168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975096895) (lf 7231871349203642138632) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12013756563) (lf 954857684640038936) (lf 12013756563) (lf 12013756563)) (node (lf 864795044787617948) (lf 7822284272944942678060) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 105785658223678075989245982) (lf 9372062998708729348180) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227941) (lf 7969885229540465754124) (lf 3227941) (lf 3227941))) (node (node (lf 10537361557) (lf 1035953265466703896) (lf 10537361557) (lf 10537361557)) (node (lf 117111478853765) (lf 8486367065097252634678) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 1130507970007253012) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342663) (lf 792723701350400036) (lf 3342663) (lf 3342663))) (node (node (lf 57727112241161) (lf 119857237147676) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328519692063694858) (lf 8043735281518988918842) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007251) (lf 1130517867491098672) (lf 2007251) (lf 2007251)) (lf 3506547))) (node (node (node (lf 79791760533807327459983364) (lf 868363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 981901273039798312) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 9371981927318366765128) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293443) (lf 101164197412872) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747794) (lf 954865381221548056) (lf 116558702747794) (lf 116558702747794)) (node (lf 17114341567) (lf 9371846803936382615596) (lf 17114341567) (lf 17114341567)) (node (lf 7181492323) (lf 9371981937213971415130) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 7969741118750436147220) (lf 3326251) (lf 3326251))) (node (node (lf 6375596055) (lf 1026906483658653724) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 139650191573046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108807751456828358694338600) (lf 1130534358420930582) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539285) (lf 855785095410728998) (lf 3539285) (lf 3539285))) (node (node (lf 102266125508770) (lf 1144000075715493916) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449862223) (lf 1116994970223198266) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 1130514570298343492) (lf 8523817079) (lf 8523817079)) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 10469212171) (lf 548875) (lf 548875)) (node (lf 8707655931444491223180) (lf 1144008871808172072) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 8043735284817523802176) (lf 14698569923) (lf 14698569923)) (node (lf 206716307046488) (lf 6493884492663606050824) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10470137988) (lf 139646433312779) (lf 10470137988) (lf 10470137988)) (node (lf 12886417590) (lf 136347495776296) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357895706) (lf 136354072559706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244303) (lf 1071931485487693832) (lf 3244303) (lf 3244303))) (node (node (lf 1261056275853262868) (lf 1026930672914726936) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 4765294659) (lf 8412697176895033917484) (lf 4765294659) (lf 4765294659)) (node (lf 13134550210374361710628) (lf 1130517864806744072) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3522871) (lf 6272631657866327261206) (lf 3522871) (lf 3522871))) (node (node (lf 6778331173) (lf 819740899860201500) (lf 6778331173) (lf 6778331173)) (node (lf 44535120437257) (lf 9371972910223507357750) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 1130525563267301412) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375461) (lf 936856486981271620) (lf 3375461) (lf 3375461)))) (node (node (node (lf 4630585349) (lf 136347495235595) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 102261695397928) (lf 35737416605737) (lf 35737416605737)) (node (lf 117112149942421) (lf 13422477384) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 7231817306008113594376) (lf 893021) (lf 893021))) (node (node (lf 1812111379) (lf 105557411561496) (lf 1812111379) (lf 1812111379)) (node (lf 105015911211163) (lf 7379535393577343860780) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 1144030862041071700) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 8781316788803793485836) (lf 3490073) (lf 3490073))) (node (node (lf 119857237680274) (lf 1035944469373550616) (lf 119857237680274) (lf 119857237680274)) (node (lf 55530236715075) (lf 102266795671606) (lf 55530236715075) (lf 55530236715075)) (node (lf 65428391780391) (lf 1130514566540247052) (lf 65428391780391) (lf 65428391780391)) (node (lf 3547567) (lf 7674728324857902694426) (lf 3547567) (lf 3547567))) (node (node (lf 10846928731713944436742) (lf 8486367050803601473564) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 119311039013061) (lf 900822187169611834) (lf 119311039013061) (lf 119311039013061)) (node (lf 974931) (lf 1130511270018580522) (lf 974931) (lf 974931)) (node (lf 3457387) (lf 909834883848290372) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221798021) (lf 102260353220619) (lf 13221798021) (lf 13221798021)) (node (lf 12550856883) (lf 109958276907048) (lf 12550856883) (lf 12550856883)) (node (lf 1777753) (lf 1035937872303800392) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 8781397851398063046664) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1677893651) (lf 1035922479140667416) (lf 1677893651) (lf 1677893651)) (node (lf 69823350956087) (lf 8486367059599694495788) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967054545) (lf 1117012562409111638) (lf 14967054545) (lf 14967054545)) (node (lf 3227943) (lf 7305586274501646270484) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 136347495776280) (lf 86322065875085) (lf 86322065875085)) (node (lf 954873085387358340) (lf 900819986804178998) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500755045) (lf 1130534358286712852) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 1071957877390688292) (lf 3195211) (lf 3195211))) (node (node (lf 57727649128457) (lf 136349911810076) (lf 57727649128457) (lf 57727649128457)) (node (lf 1786059) (lf 9371900854828492554298) (lf 1786059) (lf 1786059)) (node (lf 2023603) (lf 138001461477438) (lf 2023603) (lf 2023603)) (lf 3408249))) (node (node (node (lf 1122436) (lf 981901273039798283) (lf 1122436) (lf 1122436)) (node (lf 11437512784544503578646) (lf 1144030862041055272) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711885013) (lf 14227783764) (lf 16711885013) (lf 16711885013)) (node (lf 3514795) (lf 7453367386077380771848) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 1035930175722176536) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 125355869110316) (lf 17114325175) (lf 17114325175)) (node (lf 15504023779) (lf 1144039658134257764) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 7969786154746709934100) (lf 3457325) (lf 3457325))) (node (node (lf 1335331) (lf 1144000075715117084) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 954863183674900534) (lf 126457260597442) (lf 126457260597442)) (node (lf 61030076604459) (lf 1130500273828397082) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 936849888703545382) (lf 3490135) (lf 3490135))) (node (node (lf 59926672416811) (lf 9150566931048665137180) (lf 59926672416811) (lf 59926672416811)) (node (lf 184723389923344) (lf 7822320312737077985344) (lf 184723389923344) (lf 184723389923344)) (node (lf 8523800679) (lf 1130514570432561222) (lf 8523800679) (lf 8523800679)) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483658555403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450155) (lf 12214255656) (lf 1450155) (lf 1450155)) (node (lf 51132995625029) (lf 9371900858127027437632) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521802424) (lf 828743704423596040) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 253969) (lf 837755296490422296) (lf 253969) (lf 253969)) (node (lf 136352328261814) (lf 7084369473998944649260) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 136354743648356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 6124985642184786214924) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 1144024264971190296) (lf 1269787) (lf 1269787)) (node (lf 5570617411) (lf 9371927868729675431980) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820260004) (lf 137997836943368) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473723) (lf 828753600967917590) (lf 3473723) (lf 3473723))) (node (node (lf 88255274378863047984037892) (lf 837755298369716252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 7379562422871689527354) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718439) (lf 134702523793446) (lf 17114718439) (lf 17114718439)) (node (lf 3506533) (lf 1071965575314260038) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132547092496) (lf 12885426216) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9002984002601856041108) (lf 13422641224) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056381) (lf 6272631650169745866760) (lf 2056381) (lf 2056381))) (node (node (lf 5570256915) (lf 125351036780568) (lf 5570256915) (lf 5570256915)) (node (lf 9224218816401005428890) (lf 8043618180232095678508) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14832803997) (lf 9150566961834990714964) (lf 14832803997) (lf 14832803997)) (node (lf 3277083) (lf 7969732107153134878732) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 119852807929880) (lf 1286173) (lf 1286173)) (node (lf 11953868501719538221060) (lf 837769593363054646) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214755541699262988326) (lf 1130488178797658132) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3227973) (lf 6494001601647080685604) (lf 3227973) (lf 3227973))) (node (node (lf 127005875298467) (lf 900805693153017884) (lf 127005875298467) (lf 127005875298467)) (node (lf 972891882211819716) (lf 12482953274) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1007667) (lf 1130522265135022122) (lf 1007667) (lf 1007667)) (node (lf 3244399) (lf 972885278631592004) (lf 3244399) (lf 3244399)))) (node (node (node (lf 319495) (lf 1116994970222805003) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 704552) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 8412697192288196706376) (lf 66526426882121) (lf 66526426882121)) (node (lf 1148555360443547838) (lf 7305703361494888349704) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 46731190542357) (lf 12214255640) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732417495893935570974) (lf 109962706092076) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1810649) (lf 1144039658134208598) (lf 1810649) (lf 1810649)) (node (lf 3408169) (lf 6493992585651732906004) (lf 3408169) (lf 3408169))) (node (node (lf 12684861589) (lf 819740897712603164) (lf 12684861589) (lf 12684861589)) (node (lf 47833655337027) (lf 9150485880549023481910) (lf 47833655337027) (lf 47833655337027)) (node (lf 66527500754985) (lf 1130496975025029142) (lf 66527500754985) (lf 66527500754985)) (node (lf 3244369) (lf 7969885242734605287460) (lf 3244369) (lf 3244369))) (node (node (lf 1400875) (lf 8412670146501176623132) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 8486484160886587736122) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 16845832296) (lf 1859795) (lf 1859795)) (lf 3506553))) (node (node (node (lf 1638537) (lf 1144030862041055243) (lf 1638537) (lf 1638537)) (node (lf 105015777091735) (lf 7114244136) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794139) (lf 14227947604) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 882780300735184904) (lf 3211529) (lf 3211529))) (node (node (lf 84022336846697872777953286) (lf 12885426200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 21475369022) (lf 139649520484396) (lf 21475369022) (lf 21475369022)) (node (lf 15504007331) (lf 1130484879457419272) (lf 15504007331) (lf 15504007331)) (node (lf 3244337) (lf 936849887495585812) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 94568469331996) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453701) (lf 1026920777310191670) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288167125515646877738) (lf 1130514567479771162) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359067) (lf 1071957877524906022) (lf 3359067) (lf 3359067))) (node (node (lf 11068532859376786292772) (lf 9372062967922403770396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5839167571) (lf 8486403099391829803072) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1130525565817438282) (lf 7986798647) (lf 7986798647)) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 94560953106443) (lf 1335443) (lf 1335443)) (node (lf 1400999) (lf 100062672109608) (lf 1400999) (lf 1400999)) (node (lf 48933972254741) (lf 8412697187890150195264) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 7969660047360073564168) (lf 1007723) (lf 1007723))) (node (node (lf 1140957193) (lf 954848888546885656) (lf 1140957193) (lf 1140957193)) (node (lf 11585104751532957909034) (lf 819749695953223724) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029609626) (lf 139653412798566) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 7010429357724455305228) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 15301640216) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 9371972904725949218860) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 1130485979237498892) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 891813891356016662) (lf 3244351) (lf 3244351))) (node (node (lf 125355869642914) (lf 837755299711893532) (lf 125355869642914) (lf 125355869642914)) (node (lf 99135754527527676485877828) (lf 8412580091001303466042) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906513073) (lf 1130512369261789222) (lf 15906513073) (lf 15906513073)) (node (lf 3424615) (lf 114361558171728) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000343173) (lf 1026915279751708683) (lf 10000343173) (lf 10000343173)) (node (lf 1581233) (lf 1026926274868150312) (lf 1581233) (lf 1581233)) (node (lf 52232775720983) (lf 8043735289215570313288) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 7969732104954111623176) (lf 1941693) (lf 1941693))) (node (node (lf 14161191059) (lf 139646432772120) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 9150422824656682041388) (lf 12685107357) (lf 12685107357)) (node (lf 69825364451359) (lf 1035944469642133588) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391773) (lf 7969786150348663422988) (lf 3391773) (lf 3391773))) (node (node (lf 1279072873654468628) (lf 136347495612440) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 117111478853827) (lf 7822284278442500816950) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 1130494775867523092) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 828755800930730020) (lf 3211591) (lf 3211591))) (node (node (lf 22542605918217) (lf 900805694495195164) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 12483117114) (lf 58829979639883) (lf 58829979639883)) (node (lf 13651140118577370775602) (lf 138001058758704) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3482023) (lf 972886378143219782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541666230281) (lf 14227767307) (lf 22541666230281) (lf 22541666230281)) (node (lf 20669825044) (lf 868392) (lf 20669825044) (lf 20669825044)) (node (lf 48933972287513) (lf 9150611991234194735176) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 882806691161735176) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670547) (lf 100062672109592) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575611) (lf 8412616112101741101100) (lf 12953575611) (lf 12953575611)) (node (lf 1859683) (lf 139646433312854) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 7969732111551181389844) (lf 3195179) (lf 3195179))) (node (node (lf 2080595991) (lf 10469310492) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 119858981978166) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139051561) (lf 1130512368188047382) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391829) (lf 828759099599880230) (lf 3391829) (lf 3391829))) (node (node (lf 10994736873683535806474) (lf 981870486714236956) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 6375989323) (lf 1026922976736215098) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1130517868430622782) (lf 2040053) (lf 2040053)) (lf 3375485))) (node (node (node (lf 614411) (lf 1026940568519524363) (lf 614411) (lf 614411)) (node (lf 135802505322647) (lf 1035947767908483112) (lf 135802505322647) (lf 135802505322647)) (node (lf 51133398278219) (lf 15301640278) (lf 51133398278219) (lf 51133398278219)) (node (lf 3326217) (lf 8781541966586139164680) (lf 3326217) (lf 3326217))) (node (node (lf 1237138) (lf 1026926274868150296) (lf 1237138) (lf 1237138)) (node (lf 106115691389105) (lf 954857686116761644) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162520133) (lf 1130494775062216712) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391797) (lf 7674728321559367811092) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 8412490002516081475612) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1144014369366655030) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 1130494776941264932) (lf 7315742765) (lf 7315742765)) (node (lf 3490139) (lf 891803992664358950) (lf 3490139) (lf 3490139))) (node (node (lf 130303739125901) (lf 900814488306286632) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151171) (lf 12885606464) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 1130534362313244752) (lf 16712130743) (lf 16712130743)) (lf 196619))))) (node (node (node (node (node (lf 548869) (lf 774704900767711243) (lf 548869) (lf 548869)) (node (lf 130303739076749) (lf 1035922479140667432) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698586323) (lf 136352327729216) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264484952) (lf 5460866824533992112136) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 9887652997285959254020) (lf 1117018059967332363) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9076653869361651826838) (lf 1117018059967332392) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 125358956118106) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 936823496263729160) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 954873077803057176) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526449) (lf 1035922479141011500) (lf 12953526449) (lf 12953526449)) (node (lf 59930162274341) (lf 1130511267736879112) (lf 59930162274341) (lf 59930162274341)) (node (lf 3359031) (lf 891794097059708948) (lf 3359031) (lf 3359031))) (node (node (lf 6778298403) (lf 7379517370382741323804) (lf 6778298403) (lf 6778298403)) (node (lf 57729259986953) (lf 9371927874227233570870) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 138001058660388) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 125351036780551) (lf 872488965) (lf 872488965)) (node (lf 1958079) (lf 981886979388424232) (lf 1958079) (lf 1958079)) (node (lf 12544200348022960848916) (lf 1144019866924957760) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2056379) (lf 828744803935240200) (lf 2056379) (lf 2056379))) (node (node (lf 5436219409) (lf 85769020735512) (lf 5436219409) (lf 5436219409)) (node (lf 103916399648923) (lf 9150404810258172526636) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 1026937269984608340) (lf 6241869853) (lf 6241869853)) (node (lf 3326231) (lf 7969660049559096819724) (lf 3326231) (lf 3326231))) (node (node (lf 120409073885339) (lf 116554004594712) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 9372062976718496792620) (lf 15235375299) (lf 15235375299)) (node (lf 57731273252903) (lf 1130500272888872972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 972859989864153110) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 864776896133988380) (lf 1368103) (lf 1368103)) (node (lf 119311039013063) (lf 8043681238323460374586) (lf 119311039013063) (lf 119311039013063)) (node (lf 15839396016) (lf 1130534359494672422) (lf 15839396016) (lf 15839396016)) (node (lf 3359083) (lf 7969885260326791331908) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221601413) (lf 900822184887795723) (lf 13221601413) (lf 13221601413)) (node (lf 417827) (lf 954873077803057192) (lf 417827) (lf 417827)) (node (lf 103367511432038939215151126) (lf 9371900862525073948744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 7305658325498614562824) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 94563771711512) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 864785692227010604) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 1026940568519524438) (lf 17114587355) (lf 17114587355)) (node (lf 3309861) (lf 6051207677487115059220) (lf 3309861) (lf 3309861))) (node (node (lf 10537361549) (lf 125351439925272) (lf 10537361549) (lf 10537361549)) (node (lf 125907571875973) (lf 864791191127326774) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 1130512368053829652) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457353) (lf 909828290805055524) (lf 3457353) (lf 3457353))) (node (node (lf 26940786647049) (lf 125354795368476) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291233317385788735498) (lf 8412670162993851039802) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 1130525564072607792) (lf 2056439) (lf 2056439)) (lf 3539315))) (node (node (node (lf 79791760605864921497911300) (lf 16643981323) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 65425170161703) (lf 1026937269984591912) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691900403601495359512) (lf 1117002666804592712) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3318163) (lf 1071957875511640072) (lf 3318163) (lf 3318163))) (node (node (lf 116558232961156) (lf 102260353220632) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325111) (lf 116559775957036) (lf 12819325111) (lf 12819325111)) (node (lf 6913024067) (lf 1117012562409242714) (lf 6913024067) (lf 6913024067)) (node (lf 3375405) (lf 747678908983590932) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 1035913683047612444) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 954863182332723254) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030211084331) (lf 1130493676758532122) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359063) (lf 882806693175001126) (lf 3359063) (lf 3359063))) (node (node (lf 1417261) (lf 8412697168098940895260) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1144016568390074426) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 1103500669115629636) (lf 8121147495) (lf 8121147495)) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 954848888546885643) (lf 286739) (lf 286739)) (node (lf 8707709976289488486540) (lf 837769590141796392) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 8412670166292385923136) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 6051198663690790535176) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11543879812) (lf 85764591550488) (lf 11543879812) (lf 11543879812)) (node (lf 136352328261814) (lf 139646433312808) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 139652607492186) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3260687) (lf 5534689831825006821388) (lf 3260687) (lf 3260687))) (node (node (lf 10330573011789929414664) (lf 1035937872303685656) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5033730115) (lf 8486484153190006341676) (lf 5033730115) (lf 5033730115)) (node (lf 13134568224772871192612) (lf 1103500665089097736) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3359035) (lf 6493992586751244533782) (lf 3359035) (lf 3359035))) (node (node (lf 3020201989) (lf 8486322014807327686684) (lf 3020201989) (lf 3020201989)) (node (lf 57730333745221) (lf 9371981917422762115126) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648378493627318350) (lf 1130534359360454692) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 3391845) (lf 107764488405060) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409392645) (lf 139646432772107) (lf 1409392645) (lf 1409392645)) (node (lf 26941055115281) (lf 1116994970222805032) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307415701) (lf 119860189937736) (lf 119311307415701) (lf 119311307415701)) (node (lf 208915397443676) (lf 7674539163777948139528) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5570207763) (lf 109955994943512) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 102266124582956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832853149) (lf 8412697198885266473044) (lf 14832853149) (lf 14832853149)) (node (lf 3162395) (lf 6051207673089068548108) (lf 3162395) (lf 3162395))) (node (node (lf 119859250954395) (lf 116555346771992) (lf 119859250954395) (lf 119859250954395)) (node (lf 55531042021443) (lf 7822257256844736544822) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029808136231) (lf 1130525561656688652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359043) (lf 882790196339834906) (lf 3359043) (lf 3359043))) (node (node (lf 10847144904496058220550) (lf 864776897476165660) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912455598217) (lf 9150485882748046737466) (lf 114912455598217) (lf 114912455598217)) (node (lf 974899) (lf 1130512369530224682) (lf 974899) (lf 974899)) (node (lf 3506539) (lf 7969930296323065118788) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7231862348606289805445) (lf 981886979388424203) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388643) (lf 1117002666804314152) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603593) (lf 109958277021768) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310257855) (lf 6494019600652427411464) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1946329107) (lf 94565113888792) (lf 1946329107) (lf 1946329107)) (node (lf 69823350956063) (lf 864785693569187884) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827033) (lf 1144034160575987798) (lf 1827033) (lf 1827033)) (node (lf 3260711) (lf 7969669061156398088212) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186389) (lf 139646433312792) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026930679425286276) (lf 8043681236124437119030) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 1130488178931875862) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244363) (lf 7305766427282834440228) (lf 3244363) (lf 3244363))) (node (node (lf 10920940892388331929636) (lf 139648446742556) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14631395522) (lf 1026922976333447226) (lf 14631395522) (lf 14631395522)) (node (lf 2056419) (lf 134704671424600) (lf 2056419) (lf 2056419)) (lf 3424633))) (node (node (node (lf 13422895236) (lf 1026937269984591883) (lf 13422895236) (lf 13422895236)) (node (lf 11437512780695877238806) (lf 119852807929896) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 119860995244116) (lf 136903762026697) (lf 136903762026697)) (node (lf 3547567) (lf 7674728314962298044424) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 102261695397912) (lf 30238650343447) (lf 30238650343447)) (node (lf 1144019871287689398) (lf 126455380754476) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15369789635) (lf 1144040757645885542) (lf 15369789635) (lf 15369789635)) (node (lf 3522861) (lf 792714905257377812) (lf 3522861) (lf 3522861))) (node (node (lf 2617548835) (lf 6715389547731715719196) (lf 2617548835) (lf 2617548835)) (node (lf 15436677319) (lf 9150539923744552026166) (lf 15436677319) (lf 15436677319)) (node (lf 58830516477995) (lf 138001058578458) (lf 58830516477995) (lf 58830516477995)) (node (lf 3178841) (lf 972878685722574886) (lf 3178841) (lf 3178841))) (node (node (lf 24741897609229) (lf 1026906484061798428) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513254010252492816) (lf 900825484362317888) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800663) (lf 1130525565549002822) (lf 8523800663) (lf 8523800663)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 85769020735499) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 954863182198259752) (lf 1450151) (lf 1450151)) (node (lf 51132995624981) (lf 981890277923536960) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905573990584) (lf 7231790284410349322248) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 647185) (lf 864776894657298456) (lf 647185) (lf 647185)) (node (lf 16644571321) (lf 7379517379178834346028) (lf 16644571321) (lf 16644571321)) (node (lf 122610245001371) (lf 139653278580836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 6272559594774731063308) (lf 3195157) (lf 3195157))) (node (node (lf 50031738724379) (lf 14227767320) (lf 50031738724379) (lf 50031738724379)) (node (lf 97322144410151951708749891) (lf 8486529189186280128556) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099004218327990436) (lf 1130534357481406472) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506491) (lf 7969741119849947774998) (lf 3506491) (lf 3506491))) (node (node (lf 125905692565667) (lf 8043618171436002656284) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 105565599039546) (lf 48933703852041) (lf 48933703852041)) (node (lf 1958119) (lf 101166210834470) (lf 1958119) (lf 1958119)) (node (lf 3539301) (lf 972888582535184458) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630683653) (lf 954857684640038923) (lf 4630683653) (lf 4630683653)) (node (lf 1369121227708629008) (lf 954868679756480552) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 9003002017000365523092) (lf 136352864600136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 6493992579054663139336) (lf 2007277) (lf 2007277))) (node (node (lf 10134659219) (lf 126450682626072) (lf 10134659219) (lf 10134659219)) (node (lf 9224227823600260169882) (lf 8412553061706957799468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1826911) (lf 1026937270387376212) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 828753600296828940) (lf 3293467) (lf 3293467))) (node (node (lf 15944730714125) (lf 125351037157400) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 9371783759039157452854) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407143526599) (lf 1103472078591655956) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260741) (lf 828753601907441700) (lf 3260741) (lf 3260741))) (node (node (lf 15503646887) (lf 8043681221830785957916) (lf 15503646887) (lf 15503646887)) (node (lf 972891882211819656) (lf 119859250413626) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 811091) (lf 1130525563669954602) (lf 811091) (lf 811091)) (node (lf 3285391) (lf 999906876395864132) (lf 3285391) (lf 3285391)))) (node (node (node (lf 581639) (lf 1144016568389681163) (lf 581639) (lf 581639)) (node (lf 20669939748) (lf 14630469672) (lf 20669939748) (lf 20669939748)) (node (lf 48934106505241) (lf 8486484168583169130568) (lf 48934106505241) (lf 48934106505241)) (node (lf 1148555359906676926) (lf 7969786148149640167432) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 5704458261) (lf 954863182198259736) (lf 5704458261) (lf 5704458261)) (node (lf 11732696719620923899934) (lf 7822320301741961707564) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1810641) (lf 126450951569494) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 7231862348601457147924) (lf 3457321) (lf 3457321))) (node (node (lf 12684861581) (lf 837755296490520604) (lf 12684861581) (lf 12684861581)) (node (lf 56629748359235) (lf 9371846809433940754486) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273269289) (lf 1130500273559961622) (lf 57731273269289) (lf 57731273269289)) (node (lf 3342673) (lf 891802893152731172) (lf 3342673) (lf 3342673))) (node (node (lf 58826892337187) (lf 8486457122796149047324) (lf 58826892337187) (lf 58826892337187)) (node (lf 6376005711) (lf 981886980462428218) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 1130511271360757822) (lf 1859763) (lf 1859763)) (lf 3539321))) (node (node (node (lf 106507) (lf 126450683002891) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 136347495612456) (lf 101717107859607) (lf 101717107859607)) (node (lf 52233044189267) (lf 136353669906516) (lf 52233044189267) (lf 52233044189267)) (node (lf 3227913) (lf 7674737322161552801800) (lf 3227913) (lf 3227913))) (node (node (lf 84023517438318590189256710) (lf 954868679756480536) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 21475369008) (lf 954857684774584364) (lf 21475369008) (lf 21475369008)) (node (lf 1876069) (lf 1130485978969063432) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 972878684514615316) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 7822194192156302082076) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964805) (lf 1035927976699150390) (lf 48933166964805) (lf 48933166964805)) (node (lf 109412288176132714901618730) (lf 1130525562596212762) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391835) (lf 7305793449980110340134) (lf 3391835) (lf 3391835))) (node (node (lf 11068532857727317475340) (lf 819749693805658152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 9150485886046581620800) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 138002266128458) (lf 7986667575) (lf 7986667575)) (lf 85763786211339)))) (node (node (node (node (lf 1597587) (lf 105557411561479) (lf 1597587) (lf 1597587)) (node (lf 1564843) (lf 1144014369366392872) (lf 1564843) (lf 1564843)) (node (lf 51132995510293) (lf 8486484164185122619456) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007707) (lf 666607518621007880) (lf 1007707) (lf 1007707))) (node (node (lf 3288473613) (lf 85767678558232) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 8043600165833586163756) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224362949183415074970) (lf 16643981418) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 7231790286609372577804) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897477251082) (lf 15435874328) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624729795) (lf 9150620983040286703660) (lf 13624729795) (lf 13624729795)) (node (lf 57731273482279) (lf 1130488178260787212) (lf 57731273482279) (lf 57731273482279)) (node (lf 3277119) (lf 936849887629803542) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 9150422815860589019164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527523827993837576) (lf 864793390150582330) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15973843152) (lf 1130514568285077542) (lf 15973843152) (lf 15973843152)) (node (lf 3457383) (lf 118759604682840) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 94565113888779) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 1035933474257109032) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 8412670170690432434248) (lf 48934106488855) (lf 48934106488855)) (node (lf 1810621) (lf 738665112659066888) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 864785690750451736) (lf 10403111059) (lf 10403111059)) (node (lf 12953559213) (lf 9371783753541599313964) (lf 12953559213) (lf 12953559213)) (node (lf 69825364418639) (lf 9371981933915436531796) (lf 69825364418639) (lf 69825364418639)) (node (lf 3440925) (lf 972878683977744396) (lf 3440925) (lf 3440925))) (node (node (lf 1279072873654468620) (lf 139646433148952) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125907571876035) (lf 864791189785149494) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 1130496974890811412) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227975) (lf 7969759141945038684196) (lf 3227975) (lf 3227975))) (node (node (lf 57727112241189) (lf 9150485866255372320796) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979607107) (lf 136351925076026) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023669) (lf 1130507971886301232) (lf 2023669) (lf 2023669)) (node (lf 3359091) (lf 936859780147445834) (lf 3359091) (lf 3359091)))) (node (node (node (lf 40133852274697) (lf 14630469643) (lf 40133852274697) (lf 40133852274697)) (node (lf 1499191) (lf 16643981352) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 9371972920119112007752) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 891813890416492552) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 1116992771199516696) (lf 117108525670533) (lf 117108525670533)) (node (lf 140200686117051) (lf 8486403088396713525292) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913040483) (lf 1144050653250650198) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 738671709728833556) (lf 3244331) (lf 3244331))) (node (node (lf 4228112411) (lf 954848888546983964) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 125356540198966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 1130514567211335702) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424597) (lf 7305703377987562766374) (lf 3424597) (lf 3424597))) (node (node (lf 10994736881380117200906) (lf 1026906483659030556) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 7449731147) (lf 9371972912422530613306) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1130525565012131902) (lf 2007269) (lf 2007269)) (lf 3391869))) (node (node (node (lf 1155085) (lf 119853881704459) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 119853881704488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278171) (lf 15435874390) (lf 51133398278171) (lf 51133398278171)) (node (lf 3178765) (lf 7674755336560062316552) (lf 3178765) (lf 3178765))) (node (node (lf 12215050386) (lf 1035933474257109016) (lf 12215050386) (lf 12215050386)) (node (lf 12953575609) (lf 9150539918246993887276) (lf 12953575609) (lf 12953575609)) (node (lf 59930162520101) (lf 1130496974085505032) (lf 59930162520101) (lf 59930162520101)) (node (lf 3424565) (lf 7969876226739257507860) (lf 3424565) (lf 3424565))) (node (node (lf 8338730055520019054755) (lf 8486276978811053899804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 8412697182392592056374) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 1130496975964553252) (lf 7315693613) (lf 7315693613)) (node (lf 3539291) (lf 7969786166841337839658) (lf 3539291) (lf 3539291))) (node (node (lf 103915728511141) (lf 11543085096) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151123) (lf 119859653066816) (lf 5839151123) (lf 5839151123)) (node (lf 17114783975) (lf 134704670769240) (lf 17114783975) (lf 17114783975)) (lf 5771558923))))))
set_option maxRecDepth 524288 in
private def p30536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34c165896902d22902326c627145a09143f9876d04b2032c12b81810c6a18cc2e086310ba2353c84b8d1d1172035c53584330c9a0c1c6ab821303e22822326c44d0c4e28b43128a7f0c462a3c30c8a410596193453a47f38eda188c5478627145a091430c86fb0fda1c3c14f82cb1482441c50e87050e5a1f5c31985c10c4a17441458a8d11721794305844d08be11845358a4d086610c40b48345025e40246a7476d9ab241cc6b7464d8bde0fec25c84470c9a1db43c587f28ebb1f843ae51058fc21c44882511d848a0962882c627145a18648824c2785e2189c613911d1fe544963138c27173d447e3118627223e2aea891cd691ae2174c2e386271a9e0a241328c271669448617e8d6ea23f2c941688aa4984f188c88f82c905a2309a88fc62317260b2c5a3472585e61c94387511d859a2cd2379c1df0dbe1b743e487db0d9a1bcc88dd075059a08e288cc24504ad445e6ed83df1bc5445631381e52227007482c5111872600b4033510f83aa0c1c84b8d211a4e07bc6c0510d89be442e2a68fdc829b1894313814ca21318943138027005234a46a2814d81720534098510784960b4414f5105848a0a7a881c7ed0fd6413a34bc6970fb619d2880c22720c943fe6b5856d1ae93fae01f806c897b3fac67c4119823212f46bb4d9d87c20f746ce50fd838e35f2878c24521cd43be07a80b1015634d2690d0f11a423492330c6251b62402c6d7465b80aa026c34686610d9a1a2432d86f10c4e188c8779074a1f705cc29781b2a1f31f2436650f7820a03d287ac0a3013e33ca879c1bb038233ea878c1f103d635fa33bc7c90ced435e02a81c121ad43be12f82ef05e208e26cecd9f20163672876c053013642b407c50eb8c4a188c22184c91b4543a6053809aa1cf095c818829ea1cb1fb438750e384ae43868258608a1bf13246db50dd8dba42cc11b50db8c621682690c1e91a41436601e806ea1af00a403150d59b3e14bc6f650d38fb61a02837d06f046d3f7e2de862f1fbe1efa338c6710c9941f62de907d0f194346022808aa19f1b2c866c7db0db942ae85586cca197015486050c98c6a18cc01d803d02b542961ef83e31bd9199e36486d10cb6199c33987432149431e346809aa18b026c344868d0cb61984339873f214b429403350c38f921cfa860c173035d42fe31283cca17b189431184c8a177370c8058dc0a173402c6f750b79ae6402c6ba50b580c6000c07a50b38fb61bca858c03d00d942a6854809aa15f1f2435050ad8d4242ae3e4868ca1531a3c7fd80f48def199c37b50a789a2168a852c00706c1428e03c807b1ad541ae0a9906a8d3b1f6434e50a18076023a836c09b20da19ca84fc7b70d6942766de81c71a05426e313862305fa09cc1775081a1021b2284cc15d01e9425e0a39088a12b1f6436450938432423a848c7db0d61423e31a8631043e083a39dc7d90e754236358908b8fb61a2a844c6270c4a04ba843c65b0ce6018a842c6a30f6e1b3a841c0f500c61a74840c7d90ce541fe3ed8696a0fb1fb43df507b8cce1b4283cc03b00d91ea63f087a8a0ef1b4404d86670d2141ce313862520e506962688e02833b067400c81a484eb189c311827505fe0bba83ac173035941ce05f8132a0e308d4837c09b0de241b63ec8688a0d7010c04550698c4a0f841ee90679be2402c6fc50658c62418e10c85a0a0c318c42e785c1007e010428c505f8bca192c7ea8606a0bb006c82dc02103353f960208fe48ce31fac33887dd8fba18ba82cc6270c4a04ca82bc4c91c053f5e2f28fd68e1b1654329466f8cde1c32818d0310e1d41562ee846f0c21414e21190518ec6182c336c66d0fa9413e2f29034a04b4094387504d84b2412e3e690498fc21bf2823c7cd0c1519ae3e7866b0e520bca3a8c75107d541162fe85dd0516184a821c5f306b21112820c5fd0bba0a2c30a417982f2008a392c6710e4940fe0bb8045033d40f62f8864ca07719c439282f4a0730bd413690378e4a1c1e3f68706a06b186c32646ff8dfe0bd43358728a0671fac818c7ed0df540be12c8ff78c5e3fdc37f502d81e609b272dc243035609aa3e1c7c30b791d7e3e8875e8eeb1dd43f686ba9ca3188c2fc86529c57396c728829b1c5540ae38181130d5b19b435650298bba17ec30982fd0b49409e3f68774a04b1fb43e550238bba1842810c75b0ecf1fb43b3501f8d7e40763e886fea037177c289863b086140662f882cd04d5405e1fa8420a02b005c00f834ca027012c1a850118562087c15a500f81760382806c2bf05722aba805c31f07a1402605b80e0a00f294c63b855b18e140168028e8306fe39e2802cffd1d0e0e0c73b500381c200740d042b58c4e0ad2800c6231fff0afc3204ffd872a0df473d4ffb8f6e1a8a7fcc62f0f223fde3e887e282f305e40bd85da87630ec4037461788e2185a7fac5dd0c2d3fce311862717cd3fc61f4873b1fdf1f643a84fed89ae19027f5cd0b090e344a1e4c31b07913fa61d08fe786320daa7f2c3af00dd3f8e1d483689fc318bc17987df0fc21c9a7efc7ed0fb93f76304850b1fb71f343c7c7e10f1d3f6630f84bb09220f7c3244fd78c12192c7eac7cb1fa71fb43f54fd18bd211643054fcf818e04b27e6c5eb0c153f2e204840b00453f263058fc78b5e095a7e2c62104960b2414e41cf8356073a1cec3590739) (ReplayFast.packedGroup 6 0x9847ef5077a0ee06ba3e0c7e10f8216f28a0c2cb141d44c631286230c4e44c416482cd17b1308631286230c4e2d0461082d1173544fe18c842f069944f60e08dc9838a372289dc04901c144e602881bd0056018a89bc29b05a944d633b86f4a26715b46fa414d804e00a4691814d1a7942d6028802d072601926cec6251b39420e02890ab0f0e1b440d6800f000a420a855c0510cf61a9485a506987ca41a20d8d0ab036144c631286230c4e2e1c1658b30a25f07146f0512d879a376a894cdbf04ca355a845c0150136422c32e51278d22076c371c7870dc544966bd829b1b75448e05b80fc8e6b1f2439a512182ee083a88fc2151b211d163918744a2271e1c35b510fa1ce44168259118a13b01140fd81770335424e345809aa11b0a6c04d908d02353fbe18382969aa3026c6a1c3ef1fde1a2269dc21b0b3d1fae6d4829b1b7d1dde61382f68e4b19dc34147118536076a169c297050509d603d81da826304c437e827520e618d42e985c70c62425c8498289043a085c107427585a609d46c386fd20e609d41698d510c4a189c09781451a76041437e91151afe233c8878d4285a71bf416991130335100e11682f685a718943138017026509d637e82750c46060416990971fb20624592440185960bca169c27503121bf40c090971fb2189431382750396100c87387cb0fda1fac3e687e10eee1c442f2802b00a21864588883f1576060c122829f05460b4c0ee840100ba233a201c27503021bf4839813100b218643118627212e1c940c48fd9164a2aec591840305162b3a7ecc6350c620846109821504211c962e985c70506086484e440385961c92200c6df0dba1f243ed865f0d16026c7ec840108060052392c24521e20a7c0e387249ac705940b1904f053e1fbc69ac7e10e211bf637e8d352252358c6b6910504e943be8738d6f848a41326b1c6fd1a6a42c467c8d632242358c09885d30b8e35bc18382829adf358c09885d30b8e35bc84dc3070501358e13a909b1ac635be09882771add426e10c8217224540263ab87230d0d36f618c83689a3b08048684c278f9e1ca237ec6fd1ade0a5c68e8c2719f1347668e86fd026209d46a181051a9e09dc6b1cd69038a35e26a1c6190c46189c4a788ef12020b2c8784d1d8dfa04c413a86230c4e35bc14b8c2719f2071c0de8d6d1ad2426c13b8d711a9e04144a788ef05962402613c0cb0c6617042e8894b13b210cc21b846f00e70104039494ba19201b237ecd6f04ea1bf46b383071ada07246bc46fd8dfa33e4613806c8dfb04c46b7828b019609d431186271a3a253c4778805129a1bf43f087cd21ce15540e681cb038a252c6b68d671ad206d411f8c2703351bf612280510262097c13a86190dfa1c4412b829f0546060c0c481bd05a607746b486df04ee1f246a786a121dd34760828d4f04ee0c1c6b481c11ad9309e06586350c6617042e8804d008a10dc0ad89d9984e034c06b89d8984f24bc06c88a697931e1c3324a1d9ac2191c6b2476d8c121c3e31787cd0fc21f7a36bc7bd0dad04c650e81310e1e309c89286350c621db469a9073212e34cc68d82651a8634f4183821d1a8236f469f476d97921c3c613912504ea34748399059212e005c03690091ac60c1c68181050ed9358e88f8cf71aae07346b1511f8c6a18c4082826519e6340467e821d19fe36f610781eb223d34763878bc92012040489680f31a9d287631281310e1e309c8928627143a347469a4a1d8e1e2f248049127184e44940828a1d1b79449e893870f0c4a309c89286271a3a33e2893c13117921c3c13a86330b821744804806d007e0104830843717162db40c680d71a7504c63128627224e02e40a28130a25b188c5bc82d119b944ae3db868ea24f1c3c613912504ea449c894d0b119f1449e6b783071ada44160e68d78a013188c46e82d1129d356605b80fe979335645e48dbd8202353a5e4c6270c4a04bc0a28d590c6617042e88bc9086611b4149876c9793189c5e490731ab234cc31380d711dd19b633687629ab3189c59a88ef01e62f42387c2750e1e35646b88dcd051a0c1c31386350c6236fc88290971b12084c0c48aba9ab309d411182191ab2449c6cc8dbd0376361a6acc6230c4e4024177470f9ab209d42e085cf0c3218c4122829f0e1e1fb437d82570302063428a8b8aa1cf17943044d598c32092c6ac818121cd449e6b7821920b2425c00e8017211e066a882c6350c4a18c4313822b0266425c00e8017033601b41078d05038208746cd503b8fc21dda6accd59049609d430c829f0e1e1c643f6872d0df61fd412b818d0c3240f42e085cf0c6214543128ce10972334a804c2fd1ab7089c86d4d59849609d430c829f0e1e1fb437d85c10b9e188c31882570302063428a8cec94eb40ec38742758c4e28b413a8a410c462a3c16582f5220a1c9a13ac275143a35c417f8d6e943b18943138d1c84eb09d40768627145a18943118a8f0ba6171c16382d1143a0a0c1458307151a29d468ec169025d1f3e3e887ce94eb189c51682450c462a3c2f286350c3218c46b68a750c161f343f086fd0e22095c151818103d207541058a0894eb22e413a86330b821744226845f08c204245358a4d19f210c41a2806c8fe71a4404d464d9ae241cc6ad42758c4e28b43118a8f048a1fcc3b682590c9a41cc13a88b91ae2)) (q (ReplayFast.packedGroup 6 0x2f6414d911e8167057c03c80510436026c34787b70f0a046431286230c4e02cc1a9900b027214ac14d8bd722662f62295c0b502be04648ae413982be01e4028809b0d161f6c3a686dd0d62046424483bf20cd02ce08c86250b9e171c31186270a9637a4059852f17aa339414d8647016b08546db40b38d161f6c36e86b102be046403c86250c32188c3138e0309120a6c0b98bd717b2047c09081db17aa191405680b50166079c2be852b1fbe353409c906b1a610efe1df83c08e7f1cf4364c7db0e99131685e811900f2014431284c50e7e1b246ef8d9b1bb205848058ddb01361a2434587d90fb619cc3a683c1061644946f1473f8c4a0f5c1e990b88d93131408c821b1bd21894805807902be014404d868b0fb61d3408c86230c4e350c6f786c905362f6439f815f00f2046434587db0d620a6c09080a901fa457a6f7c37306160da239fd1510e7d1b2634787b70f0a1a2c3ed874d02be046403c86c9091137a631286230c4e37bc6f8864717b20a6c10a8dae9bcb014404d86890fb219cc033800520ed0f161e28daa9bc70144003912f00cd1cfe3238df48d9345741e08df4898b01e402883d5070213146ef81611aa1131610d838107aa046403c811500a218940af809b0d161a3434787db0f921edc358873f0f0a378c36483d1003e085407e84c48d931a343e4873f0d161f6c3a685c706a6173c2a583d5023201e46f286c91bd20f0486a4de98d1a1f2439f83d50232171c1a985cf0a9637943648da70a4e38126f2c6250c460c4c1ad8df51bf2191c6724de386a60d7c1b2830b06261b6c86a8df89b1b08546d54be1803e0f3a50ec09b215a03da08cd0bd02311bce2688ddc8db718941e846918b122eea32dc4d11b8915ae2688567842a36ca28fc6b10dba1d3428f452d871a0fa2294c0510a3a44f483b451f82be01e48ad4489842a36ea131c265210507b61ed916682ef09948764119a17e07b41318e031bea04640518dc70432377c10a8db70ada0a6c10b8e031b4605dc2918e0082ef173c2e386270a862f8208cc1ed04c6380c6fa83df02ee377c10f8db70ada04641118da28233098c10f8db700f2045431186270432371c0e08a8f0cb60464516417783da098c70183df00f201440af809b0d161f6c35886dd0e9a05dc10e915b1b6d05de0f682631c060f7c03c815f00a2026c34587db0dba368c0bb8db70ada0a6c0b981de82ef098c6d181ed1c060f7c03c815f00a2120424482151b8e070404d868d0f921b3430c862720de079c0f2816d02ee41dc0d68d8d0a5a14a413081f31fbd12168328de284c742fc131447b89ee067a133c0270109098e24381ed20d2058403c86911b62098c6ed822304321b6c28f4263890e1a446d881ed1bf211ec242906902c201e402886190c46189c14d864717ce159c2b58267042e370c051809b0d1e1edc38f82d904be098c50e426783da121c6fc86470d2236c414d906902c201e40288d9f02e6099c04d86f304be099450ec10122b11bce02886230c4e0b6438e87c911e21b3402e81ac84cf121c6cf86230c8e189c14d8be70ad6159c23d848502c2186434787b70e3e099c16c469183da41a403c816100a2121c10a8dc3014608746cf8df9043e376c32386910a4637da348c09b0d221e1c3dc85928db7028c8b6451f9b3e370c0e0865a83db18941e6851f22d201e40288df503da086c11282270442371c6d18ddf1b6e028c0b981c102be1b6c6f78a1d077a1bcc7f94a1d80a2026c83b86890a3a1f647f486731bd2444470046db87b641dc2938e0083db147c6fa8481091245a403c80510c3237ec05283d30436089411382211b8e368c6ef8db7038205cc0af809b0d161a343ed87c90dba1b3483781df20ea07b42b782668d9301441c083608a3f01e40b0821b044a089c28f8a1d1b7e366c55f8de08a3f44b423d8485090e05848b480790c4a0f3428f452581460274693451f8442089410d80510c3236c46e18d9f014605cc0e085971bee2afc6f68fe91bca00b41c980670ce61f6436486db218206b40ed85250a3e09848a64abf81460f842938abea25b089c2438625225a089410d847b090a121c0b0916900f218948b283cd22e1458e8b1809aa2e7070483b517180a218646f98dc31b3e02941eb81730382026c83b86890d161a343ec87db0f921bc436e86cd046e077c0d6857d09ca099a8b7c6310b4d45b610c8dc2a2d702a407e5169a2d2089c8b58ddea2d318941e69169090e089c6ed516b853608846db516985364596243862522c9459e1108db0a2cb08841e68db0a2c71a3433b8066a2c3380c2218d64878b15b41e2515f9aca378c058829b024144ce3239132a2bb191c26146938d26026a8adc56d077e0f0a8accd61090e357a892c37306d1419e3129066943b18946ec8ddf2016121c6ed44c5a14618943118627098a2f6409080b114391316892829b1aaa36dc32384430989455e08280f6a2ab35846a58d2f016204dc08d5153826243fe87f8d7aa2a315b41e350c58cee1d521dfc29b0022004c09083bf03bd2afe0e6838700a24312134c1e9157d098e13482631fbd453e8058df4a29b07b47ef50a5a14a37c41ed8df8a2971a2404d50b78c4a0f741f090b6a29318941ee83e11bb6451e8058dd8a17342e46fa51458c8e121c26151438c4a188c6d58db10c8e121c672426784ce) (ReplayFast.packedGroup 6 0x35222b4cd5d1b42351a294c17300f6014428e852921820f743688d611a961e1c13281052155047e3308dc31b8201f408f8370890734fc6d08d54823f36a408f81730a51098605986250c4635d46b484c9016608846b58173026215a42b7807d1ada070405180510c4a18643118627016a35dc85b9077013637ec34687c90d9a41bc83a81d90bea09845ec848308f23f7a672c22519ca41cc6c686610a4a18943138133017208844a18dc31b8b367c6af8d49038236861328105210536360598d7d8c4a188c699c4c90169149684b852492870c4c1ed807d0c4a189c09980b9015241cc028809b0d121a2c34687d90fb61f24339865d0d421b344a18d331af3354c69e90eb22ad34ce3128627026602e4054907300a205cc00a80291a8234cc0e0826520e9250e3128627026602e48398da91a7e35544a18d9099cb02cc6ba82250cc202cc6b686250c4613240598d6900fa02d46bb8abf1af1250e08290d68cc302cc09886250c4e086c3308d71090a04cc00f89430ada2aa61e88dda92873634330c2170166189431389430cc2402c1e88d73003e04ca330c943043618942e985c70c4635f48398289099208543139073016604c431180b50ad61a8c3308ce51b3e357c3238265166e076411d8aa88d4718943138133017202a483980b30262014403e83df0ada364469f8d55020a099407a86a30f6e1a3c04d809d0fd7425c692456b816602d43128627026602e4054907300a236ec70187eb00f641a435187b70d1e15ac04d49438c4a188c26490bf0b8e086c2e783530a9602cc09885d30c4642946be907305120854295807b1b4215b486a8df51abe191c4a14da18c4a189c09980a920e602cc05a8d6522c2369c13290ed0ad702742b54d7d842a2f560599152971f01ec876494388863362295c5c70b9e0d4c2a58db70ace14aa3f5c0511aca35343228da68de7058c6b28d5f0cb715b46aa464584ca43da2b5d0971a61159e6dd852f1b2114ae3118dbb1b2235543238265171d07b6221915682331cec33940b582c6059c6b090731aed02ce88080b3014a028c08c852b016a07b432d8de31b8d07b610b80b5023214ac31281ed090a366c85f8ddb0ada44bc53f44898e5a1cac17b41ed8c4e189408c81ed016b046405980a3014a14ac3128623016a196c6df8dcb1b52371c10e86471b262a0405980a31b9102d608c80b3014a14ac3128623091215ac6c680b5043a36dc323894300ba2a0205ac0b3223e02942b5852b091204643128623016a191c10a8a81038a36e2295c52b0b3602cc05186270c4a046437981ed1b7d14ae05980a50146046431286271b8a37742b381ed8536289c05981190c4a189c02e88e8816702cc83282270165047e6e183dd1b8d02ce08f81190c4a188c31381ed016641a43f5852b05362f5c5ec858d034914ae08f80b30c4a445c805852a8167089408f86250c4602cc8a4864481672f542688d7d0c4e189408c81ed053602cc6d181c1144d35f608f80b31b3a07040f6829b0c4e04643128a269a8707ac55a40b38166047c6be8df107ba350a610d131184135f608f80b307b63fca0f6c11f03da41a43f581a507c60f7c85e8ce58c4a42e23f5c11f19ca18946fe83df0a56402c6f941ed823e08840f6866107ba42f46db41eda17e07b2379c2211b51047e08f9065044e047e3798225023e1bce05990da82db05b40f281e720dd047e67286f30fd602cc03c80511c0237bc04d86890fb219cc6d0811f1bb2366c0e081730a523fa46eb91111bc1047e03c805101361a2c3ed86dd0d621fac08c86250c46189c14d8bd90242047c007813503b6079c0f581e91afa37ee028809b0d1a1f2436686890fb21bc40e0911a9b433394379807900a237bc04d868d0f921b3434487d90de21fac08c8da11bba070483a825f226208e26f7cdfb19ca1bcc3f582211bde36e41cd84d91b691bce0af86f30361380670087eb023201e4028809b0d161f6c35886dd20ce366c14d8121023e003c09a81db03ce07ac0f48d7d9a4643446be50678d1a1f2436686890fb21bc402881c120ea430412f8527047244c46f04e018fd608846d5815f1bde0e1c6dc4dfb99ca08846d947eb8166046431287eb1bf6372c1118d931c0237c410f8da90ada372453f4e018446364c6e586250b9e171c1a9852f0a96338c700856d1fe742fc6e14e01843e36a26fdc2270fd702cc86d80b31b7e057c11087eb1b5137de14d8265166137c631290ba9a8742f46e347eb80f20144059809b0d161f6c35881d502321fac09080a90162350a6f7c07900a2026c34687c90d9a1a2c3ed86b10d121f643788673023236446d581c100ce000c0028121035a0b2411c4de99b8e110c6ab4de39b7e13146e54d4381fa355a672c3e717ab45bc059c2170165131631286230c4e0a6c3238bd8878b0c4c8a841b182be05846ef40b3843202ca09cc1b1013502ce08c8625098a02cc6ee83c50b36445c09c9146878b02cc3128623078a19162648dde878b13140598ddd023201e4028862502c2166c242809b0d161f6c3a681391bb2402c6ed8215078904e62428d9b0c4a173c2e3862706a614bc2a58ce317aa08546d5823b03b22c3a059c1190c4a188c05984c9027114ae31283cd214904e6312821b20d2380c1f183df229e37a2059d0bd023218943118627043602cc6d18da70c8e))) (q (q (ReplayFast.packedGroup 6 0x191c440907903610b5e1de852b05e201540d89079016612f468986470c4a188c540909d21e506c61ef852b02be01e431a86310c4e0b5c7f5821303620792241c1f1013e41c216bc0b31a2643d4323809b0d1e1edc38f82d704be040424143bd8a560bc40af80790166345c7018feb20d20ef483c8d30877b363c04f81f1077914ae05986271a023fac2958569803200ec7ec81e48a5702cc0368d0083db022c098852b0ad207b2295c0b30ad233fa294c0b30ad234021decda71b1e01540dd907084670b2c5b241db8986026c8958784829b0a6c03c86dd0a3e076c0f58d308117088409880b30116342c6d8829b20f236c46e186350c62189c1078d2d03d62aba045c1310116134430c8645077a41e414d862509a2057c03c80b30c4e33f429484bd1a2601540b983dd029a1f6c34586cb0e36026c2958c211736097c11990748a570a6c0af80790c4a189c178913704be03ec05481210d6a1edc37081db045e289a1dec29b0262057c03c86350c4a18c4313820f0c9a14ac0f5809f156a20c455d8487077a368c04d8173224d193605986250c4e12f46a18cf28c8b0a6c31284d1016618d431886271a02371c2438feb0416360455a81ef2142349a30cc4d102be02cc67f8da91b2236dc02a83dd090e41e40598cff09a236dc03c8d25013e026c34787b70f0a13642608db5087a10ec6aa8daf01fa007c7f1456f8d1e026a045c131011642f42b4456b87a643a22b4d0790c6a18c41078569053615ac295c6350c62083c31286271a4e34bc243852b156915ae3128627155e2edc0f584871b8d15a631a8631041e18946d48db7090e2bac295cfeb1a41022e0af8079016633f46868cff1a02015405383d3053605cc04d868b0fb61ac436e81db03ce07ac0f48cf319f601148358cf5011602b409a811a8a4b0c1c1464483816618943118cfd19ee345c25e8d1304ca14aa098c215026106c600c806c826304c410d83bf217a06c2098c0b30a4a086c1df8131090634146e683070909120e2e985c7051218943118627053615a46cf8d5f1bf2099459b8647090515a614d85d30b8e0a2431286270ad215ac5eb856f0ada09946d3456b8ad2189431184c9090e45641328da28ad30a6c31286230c4e2cc459a84870ada415a2b3c627165914ae3238b868a53174c2e38289016618943138cfd19ee341425e8df68a4b04c410d83bf034a07b2242c94b02d50efe87f86fc83db02cc31286271a0a342c68b829b0ada2f5c85e84bc82db05b407d41a581fa05b600b806c829b1d3436e86b1090e02cc1df8d048263428c0598cff1b62364402a821b1b760f7c0d2809b026202cc67f8d6b0c6636dc0a68075075205b20d2c6250c461a3c3db878521be36c46dd83df1ad645146d5413189a204c46d9416d8756136a0a6cdbb0b9e171c6d7854b0ace450a098c0a120f2349208fc7b70d3502ce88080b30c4a189c08f8d710266007c55480b3023e04c40a68d9b043a36ac2b682250909053603e80b3023e19346b886250c4e04cc05c8d45020a422409a86610a4a44246df90d70cea1f6c3409097010634a208fd0bf016604c408f814d043a2f5483986f3023e053410e8bd50c4a189c09980b9003e1984292907303da0144311816d1bda357c6a48db10052041403d81a5013641a4241c4c91be9069602886890fb219cc0d2416d823e053410e8bd50c4a189c09980b9003e19842929073016604c429481ed00a2188c03e816d01360f741ef905682db02cc098821d0ade014434487d90ce605b42b68daf1a7e00a408281a5a24a01920b6c6890fb219cc0288d4d0052041403181cd1c09053605986250c4634cc330811f03da05b43128627026602e42929073029a37146f8414d823e19840b68483029a0f741ef83d3034a37f20a6d11503ce01f43128627026602e40549089026a1494839805101361a2434687d90f9219fc33986a10a5615a40a68d531a7a02040828d2300c607ec87e456980fa15a2295c0511aae35043228d9289071a8c85e856a82db02cc6bd8bd51ada35d46b4807d07be35f40e080a301660144313809b0d121a343ec87c90de21b342418d4f04ca05b40d644838382028c31380fd003a07940f3823683db047c33080b30262120c10e8bd520e6149437990bd17aa18943138133017202a48398353214a02cc09880510a5601f404d868d0f921a842b781ed0ada45848ab8d4c83db014469f81ed1b6d15be32d8d648a5701446d88d5f1a9237d403d810508862872294cdc31b5215b46e544839b1a189431184c9023e198424190730a4a18943138133015202e41a990a500a215bc04d868d0f921a846bc811f0cc2120c839856f0c4a189c09980a90ba6171c144852506a64294294852b222a15a60f385688adf171c1a985cf0a9601f46fc8d5f1bea435422188768ad30704028906e8a57370c8948d571bd201f48764529890641cc2928353214a01444a1852b0ad6370c03d817321aa45ca241c3530b8e173c2a580b31af635a429780b31ada070431190bd1aee191c545411f844a363431286230992047a130c9fb13f20b2c506411f8cc2098483985250c4a189c09980b90442014408f8d931b2205346a98d3d1b4601ec0828d9d0136369434481cd210d047e3308ce504c241cc29286250c4e04cc05c8221003e047c0e084830ad20dc42948d5f1b42) (ReplayFast.packedGroup 6 0x56432047a5808a1e923d3c04501191e96103808e8f4709ac3d0c7070df51e7e0f4817121ba07723cec68f203a4462143c04302a6023213fc27f0b9a0a1a3ccc05520ed04e602a81388ce3186c338479382ba358a333c0570ccd1c4603d87108a5b029429643c580fa0f123c8c05721f51e2e30d8fd68f13012480147878c4e4042133c07704cd1e1631090f08efb188488347738c36417a3b8c61b20791dae1cb8ffc8c2f177430b406780a2019a031c05100c501a6028806880cb0144032406b80a201aa2bbc61d0aed15d630e85748ae718742b945718c3a15c2248c61f0921123630f848c823701e408d41ad80aa06b2042c0770109021e03b808683bb01ec0ee411d80f20472090c07902410d8e02b836286c3015c1b0408180ee02021e1c07d07850d7e02b835e86cf015c1b3436580ae0d920d9c055036506be02a81ae81f3014c07c40f780a603da07ac05301e90f0603e83c0810701dc04141df80f6077a1e3c07d078d192630d8648853b188414e448f8c3e123a245c61f09150a8e31082a285431884150429f8c420a7a325c61b0c951d8e3e887c28eb31f443ce47578fa21daa385c7d10e151aae3e886aa8e9b1f443c846a18fc21a82374c7e10dd11af63f086bc8cbf1f2432f474b8f921e82362c7c90d891a663e486988e931f648a547478fb21eca396c7d90e951cae396872a8e331cb438c47058e5a1c12377c72d0ddd1b6639686d88d871cb436147398f161df2399c78b0ec51cbe3c587488d831e2c36047238f7a1eb2390c7bd0f3d1c7e3de87468e371ef43c946698fda19a218bc7ed062d1c363f687a68dfb1fb43cc46f38e461eea378c7230f491bb639187888dc31c8c3b946dd8e461d5a368c7230e711b363c387b88d8f1e1c3d146b58f0e1b1a202c7b708091ac63db87708cbb1f6c32e46af8fb61cca317c7e90c5d1a8e3f3862e8d431f7c317469b8fca18ba347c7e30c5d16f63e385bc8d1b1f142de46698f7e16f2202c75908090c5e3978316802b19a400a46658cca0052331c6630029197e32f80148cbb197400a468b8536057c16a468980aa41d2340c0b100a64262330c5fb20a9196e311870c8cb3012480745158bbe145232bc6230cb1195631186568ca7188c32942b18c4e0ac2328c6230ca11936311865488671784219449b8c4a126a24ec6250939127e312849e8933189424c45138bbe144a28dc5df0a35145e2ef85168a33177c28c44398bc210e221ac5e1086910c62f08430886f178421b46138bba184a30ac5dd0c290ade31382b68567189c15942af8c4e0aba250c625094119161dd81da8c3317ec8114611863e0da21d8c041076102ce0598d168ba702cc68845c18166342a2b5c0b31a1115a60598d068acf02cc680452b816633fa294c0b319f9147e0598cfa898b02cc67a44bd816633e2242c0b31a29120e38083bf8f7a1bb21dec2bf04150b5e85986dc84d306ec11b42618f0e1c82119d1130da1076e10c808a829b1f64357409b802a2f24368408b829a022c05986250c4e04cc00b806d1a16341403e9089028a04d484b90730166340467b90f519e633d40298163005e076c04086810fb61a2c2b5809b1a1a0f742688d1283b702cc0f381eb222a33fa0a6c2170c4a189c0458133002e41cc2e985c7051202cc0a6806d1a09053631286270266005c839814d00da067e0598d02829b0c1c03680b319fa33dc13281db167502d60c68fdc8117022c10e80b5044a0efa05ac0b50116085c6df80b31a0a08746d586350c623fac0368d89041600f401d90c903d235141308d28816b09a42428269033e0a6c045821d0466057c85186350c62189c17883091fd601d4036820b0032005c01e803b21920b5c07d848304be44dc390871b0f0e1f6c35b80b51b8635246968d21026e25c205ac3bd09a202d428f8dcb1b1e05c40a644838b82173c2e38293037218441d58540877b0a6c0af9155090e13148af40fb84ee03ea134c23301160874112826885af08940454269816618c468b90a70979098609b89748467085c045419f811608740598cff033e00f401f803b219241840208d3f1afe34946d681371b7214144e3419f816608740368cfe826305d40cf40b587a60f7c6fe408ba17a022c6ba807d026235c46b480b51ada02cc67c86350c4618c43138feb0a52359c6b5820b037607a413040b59ae202d46b680551aee42dc0598cf905e23fac6b381bb090641e468f408b8262022c6ed90bd1b36377c2438dbf016634147f58d89037614a46df8d890c6a18943188dab041607a450141ed8be23f7a0d8c03f00e1022e04581310c62429c0d841db8c4608cc2b341b1811604c405981b11a1637e46fa86470a5202cc6858feb04d106c60d8808b026202cc16b83bd03da076c68985298c4e3fac2b4806c83b70f7c0af84870c8e121403c80b303b605ac09a815319ea130c0568789023a1c8c35c41db8c4a188c44090f503b512f60598cff097a131468943bd8a5614a216bc15f00f202cc2e985c71a2e372c6d38e0300aa121c6108feb04be0a246c7816b02de06ec09a81ad0da21e1c35b916b023906c6045813102be01e405982f10362342c6cf8dc31bea3fac02a90691b1606ec24190791a5909a66c58dc30c6a188c31886271b62082c14d8268836304c4178808b0166189431181ed077a0b5c67e8da3090e)) (q (ReplayFast.packedGroup 6 0x454e8248fd89f733ee41cb83991f793ee67dc839b1f7545461cc8f06a29f1c0436b81d0a29b0de4737514b89c215ec285514989da145272cce591c951cbe39787d4a28f137c2844549a09209722a2c5490b9215128a2c5bb0b5e11126c4c5df1b11450e2f28648a27f0b2c827513d86260f0289cc7cd226f412412b5133831a44626b7cd6f0c1944c60c8857f0a2144be3c78768a25b1bfc88e4cfb8026001467d512b8b02144a894c6af0ce9417e2bf905ea24f1614320511f81ae10a288dc5fd2045445e3de8256a22706ec0de8e56a2233ff412b5109858e0a22883c1c102163b52881ce25020e384a87fc6af066943f60d9908501f143ee17990f78e561fd272cc1bb1cb143d68248258a1e3190425a834ca1d7070c71b50e9895e1902777ceef1c26071477050df9be6447286ec1c1037a3d02333c667035d436e12690d785760ac286ac30d06ee0d7a868c16f035d430625a84308f7f0fa43df8754a17b00ec03850bb8c02194a85cc15d016203e285bc497201542ce0b180f8845f01f42b68173045e06bc7ebcfd70da508be11790ad83ba1b947ebc6f30b1d08be1178fd70b1d42ae694860ca14b0c9c1e550a38d361c8c2b850a18e1a1bea84ec0fd051136ae15c8daa9db33b6445180d713a93b6606980d912553b1e76c8edd087e3b1a84cc7cd0f1e14223bac775027d42362fc9022a117189c15c8640a10f16542ff8650a107179c3034d8f8662363c21285b70b76143c7fe82589b1f1d843b2871b0e0a363a840c4e10a1137de2d685af1bed41de30082e30c9941d62f28606868f13b4289433f867e0d1c0115073859a0bd2837c047012541a67218f6706f63da2833cf5b1ed615b47ba5065a03a095a5c3cb8700cd418625480d51bf5196e2ff865aa0bf062c28850578bf2184a829c5fb0c254086317870520411a36346903d8e66108281cc0e702b540860c89118a0370964808c7050fae182a807c46b0861400e2858ffd8e361c027f9c24301a609627ecc24304b13f5e36687f29c0b412488c4e0389c2142a700c3f7084537f62fb902c9bf70fd422984229bf312a42fb80f308a603542239021084537de2118df584b237ce38287649be31a6c38d85089bdf17ac6f7466f8cde09b26f7c26d0c1619be33787d69bdb09148174725804e019439282669bd31e841364de38bd6092c16490389bc319b42114ddf8ec61fc26a1c3f71a861a3a6eecd7708411cfe03d87f2878f0f6c18983670e7e0f1a6edc3df062614bc1b34dd9839a3dca6ebc5ed0c95372e77a838d1de111ee0f3847a9b93440c3e54dc79fb618226e2c4e10a1d370e3878fcc9b833a9c0848e8e9b7f0a3430a411b82ba02c408d47c7806e1f1a2c8c56d0b211a5e1c8841d0d2e01926ddc0ab01623a4234bc69701b536e62c1808e9b6f197433a4a1d80a628726dac4f31b67180c2ed42d7846a0b5c13a4db187c614841b04daf8ae60b1c0ea82ae9b5b40743944dab85b6093415744bb897616343244da985a23f347ea90349b4f137c2854da58876108a37ec6fd0f19368e25886409b4312c42184d9f8bfa184a072c0eb002e03926cec5d50a25366e20384309b2711b46b84d918e9a1eaa6c7c25b1b1b16e42874d8b8b02169a6c4c5810c8136062ee83518586160c320434b8696006c1a84d7f8b9e19026bed0230b9214526bcc2430e0a095a6bbc7330d4535c62568407086535b62bd8d109acf12e42484d65880e10da150c2cb0541358e0c082569ac30d0c21c4d5f84860b3413645758d361c8c2ba431d8baa1454289804d063a0d32373c70d0dcd35766a98713203a44726abc5bb04b1355622890529aa701e403d8d129a9f0b1c1584d4d895e351a6a5c6c10d45352619484309a8f049c24d4d458686406a3bcc07900fa341c1fb87791a871d7c2114d418bca182a69ecd3d04b134fe27884ef004534f62d7860a9a67101c24c4d3185761902697c5990ca9341e2528d069a53309c17a4d2787f61242692c0d90281348e37781f69a4311446864d1fa1ca1aea68bc62f0b52182a68ac70f0c0d344e12282a29a2301f403d8d089a1b1c3c305464f8c9e0ac2685c7cf0c15342627085749a0f0fdc2474d0580aa1d0c861907b218e002c0d74d0380fa0f7c3a44d01802e066a67fc31907460da267ec047011933ee1b0811900cd33e601680a3039a0e4c0334cf7817e03fa67ac0bf025533ce0b1826501e9339605c8145025504be095812f018e1262610c047011d2f661d980748a77007c05d80bd06e214de29b853b0bb52f5625a864086470c8c19085da979301ec8464b87a10206ba2cec1570b392cde1828640966b080c0474aa982de44e484081ac95030eac0384483890607d24fcc01d01c125c612f81009297009c1c6806512871c940414881872e21de03288318cfa0fbe36e83ee8fdb137c287459d8b3a3fb23f4c04301191f9e0228201011d1f96186835e84fb01341a6427b84fa09ec2ed47e38a46163a3f0c24505391f7e025913e8fb703dc103cffb0cc5081610382050c811f6618c834c8fa317743204565835e1b2c36986af0e8a1bc419c836308a215923e4c44301f11f1e20e80da823f047c33147c5861a422a3e1c51d06e11efe33b80668f7b19a437d47bb861a0d823dcc03b011908361f885a68413083431e82088f6f3fe428747b38c5e1cac17a47ad82ae) (ReplayFast.packedGroup 6 0x4974317870524c9499e30e925d0d361c8c91d83bb15da2bd457990a324b6161c57790a5241d4946255925d24a21874317870524ce49a62f2862f0e0a0364686825d089a116c0c884db07e230c2933c0d924cb325c931c19104b9494657a861d24ba1a843e686a30e6618bc38280d915da439c12e82590a0a494292ec57b24b9496e27285890ae147861f8859ea073496c8ed91e120713f263e7901d095225d40c88fc9083609726bccd790c5d498615c824d05b60ac292fcc930afe2bc292ec57d15d940e615e81272071479e10a91e6a4b7007c1e5518fa3b60f2c01083270636463a92bc0d92411171615d85c503c2495a6b1c2431ac549662c3822b0b414876115820aa41337dc90e49ada41226b292bc23b0796083c00d808ca4ab082c3d3820ea4a706ec1795215859a4852928c5bb084d493e2bd8c948b5b18bc35186a11a1a1c1439987cd0b5a17943068fc9084214144f8524d8af6271a925c619089a478a825d04b0c0d488691083caa4930c6c1e55247881e04a424d5245831a369a921c54d0c11490638187050e6618bc2d98426a47f0ba4300864c9aaf355c213523d889a114422d84ab09b60fc4627523b863e0f2a91cc3b500820eda2e2c4af024e171289cc2432271428e30e84e10af6428a91bc117137148d67dc860a9a63189c69846718bde12e433851dd804603848ee4d0b8e2617946854d49889a3522919c2c923f148c616691f8a45f007c00d80e6a45b032c12c522b8486096a914c0d704b11dde3bb860a9a1315ec6844a8f8ab62a3a913c2971b0548962f882cd0c95488e2f58608a427187427285e70f82484a818d0310fc137b63108deca04b0b2c87390250fc14886193831b0a2547de8fb87f0a43f40cc325521d8c16486e3e690490eba478a90cc5bb0845485e89c860ca42b1bfc7ec51f38c3647ca909c7cd0c11469e2f291a70f55455e350868f0f9a40748ab86089a97352c0a14d779aee109a908c1bb0a65483e2fd8540a41b407412e520b8df6095a904c1ab04dd3ee62a487cc8ed73ee43b549eb81b227aa903c0d901ae225a05ac55b016947f61fa91fca40b006c0d04d5587ea3552689cd13206244626e4cdc90c15480e1ac8530a40313942c48576a3ff11c426d51fd81b235522e2c49b0b8a18946984d558bd235528fdc70504b145568aa8fcca3f334a47e651f78f9e439a8fac2430ec61eaa8f9c6a10f9a439a8f8c71905451e161658784a3df17947ee51eda03e09728f5c42923d337cc12e51e7844216828f2c5f90c9915d630e857b0ae9478e6ab84228aeb13842ba51d58c3646f62f28d0c8e1f1c3c30651af8bd234328d1c28f1b9d36a62f88da89793057c5e450998a9a42623c9c61b0f2545fe1f391aea2d302b48bf4fa980623ea28a6c38722993e9e8b48fa6a01f02840414df987ea37e26b3c3fb1acd252e050894a878b0f6c1e24dc58962403a6bdc4af23a9348e2568d2282fb05f48de4d7587a6468a6b9c57b1b8935ae05f80fc9ad30b343b84779894a1de2133c09d04cd152e03c862500fa35d48058d7300f635ac10e8d69044235ec2e785c70a9534460fe91e0900f01dc03d8817100e344440a51e1a3b6023a8efc3cd0796101c8eec31b086d351e1e683cb00420c946a381e4a3b7006c1e551d98c76194432a85cb055a126a8ebc52f0ccd4756093849ca3a718f431d91d1824e0ad624d85d90569473e31d91ca8a9714bc2a58862a39b06440fb466d8cda3f428e5c46b09b5469e3e786089a47049c8d348358b0220d44304d119a22064469187b0906b160c2bc807700f620d40c8886503ee1b9c68851c9849a0a026fdc0d71bf520760c6881ca38f172c81151c5880e3682171c2e32175470e2a8818b0afe369a8e0c78f0da946fe00e8017034146f613881b899f705d40dc4363861a0d8a333ccfb0ccd46ee0b981b2a373012407451b5894a46d28dbcf991f4615b47c051b5895227128d9c4b1086546c68d884a5123546c649484a7113946be1c08fa4a00b180c27685409f733ee4802476b9f723a1c3b58e88a2cb30fc06c89b89f7345947dc51ad866229128d5c16f035925464a88061152146a625591a7880e126a8d2c4f50045468e18783c0a34346840c4818d12f946864a9819112c9467e0a584ab02590d4625983509aa3029c6a8519d8eaa0fa28cdcfff02d5466600d8368a133179c26f90990c11465e1218fde8d8b14bc0d741958d061b140ca5195894a0fdc21051938c923f54305515d82de45728c8c4970259134e2698640a31f066c28c518d8eba10828c5c19f0c811ad635a8194a313059422180f6a30f46041e44fa59f4a0e341c98fbaa30b0b2c8b0518382d20a5a8c0cd71069945fe017813701b545f61818296a2f7408c2e58432a2f3175421b472f8c0e1cbc1cf514d86fe45327d4c1f101093e967d283991f5145de2c08346a2a31f4c3064e199e0a454470c517583b23f128b9c70504b945c670a8ef307023bd28b7c5e90c1545b68268608a2d70e0c1c78e6a9f7b0c0c3204fa79f7a3e9c1cd8fa89f7b0e441c98fbca2d30dec1c383851f69459e0b987988a2315fc0c8825d1ffa14428b2c385070e0e047e04aa9837a2aa28b0cdc921cd457e73d83771ce945760dd8798a2b743847ec46458c8a17028acc127049a0ac2700c4a51c014046808911ca2af16bc12c51558f9a)))) (q (q (q (ReplayFast.packedGroup 6 0x4852956c2170b410a9615283cc96272c4c9398b84a55706446bc52a98c0613d42ed52a78322063450552a581e6064478852a38bca333a525c55914954a860c88a02999f17a4667529f9fb6181a94ec04b069d469e2a991a724b54a6e0658fd8a39f0fc48e7529985be34ba8c7c581231d4a5e2f285e71939491e9408d72a3bb15ec2be897c854b0a946918407095a491c1e580210036477294ad00304b94a4e0268049086d353e82781151a9d4a362c0859ea51715ec638526d87f62bda335c66b0c11371e2bd8dc7210149ae1fd8caaa3ff1c6c8e151d98afe1a8281ed081207a1e52886c191031a27ea885c4a5190d3fe67fc9080a1470cc461a4fdf81ae108a27dc4fb1fbd3f1e3828fc6a08f1d343945039894a323a7a7c57d0d45351e2c485ed0c9132f61fb8ddc96db090c3e090468ae3062c7ee44898af6475215ac0d724110a961e682a50af218dc31d85830b020ad42449087247e3d3c6a38b6d0ae225dc4ea89d71316276c0c884e122152db657e8cb7197a2db466081910bea44322b8cc77210e31c45738c7316b217d48514489856a31d4152858320720ad44e091d9054a0ad42c08c710ae20644270857918ee12245fd929316b2090c8ff8c2b122e034c12c87010e36142c2ae8a528913138452981910af208b424487970a1615748ff8c2aa4d33b647ec524b8312299a8ecc2b5054a18ec2c085790ae231c463c85e52145474e1f885a4a14706442708fdd0ab230ac1f884db089a182c48b8f518f9a034c2a445718b062b9a15ac2a50b0618ec31b85711e9e351c15a89cb2146327a15ac2a50b0615c46a3863b0c6e3d3c15a91d9139a48fc84385791ea213840c8924a9a8f18ec6a391d2a497272488589889ea316047a889c6a3b3160c4ba8f51a3a616648ec4f4f8c4e17e48f283cb214a0c9424d82ab0bb50ad6254861d054a15c491f85810b0618f431d857907760364351868f0d82407415a92631e9d0ad606c84a9247e3d442ba81d5056915c61528583207215c44e585810b0615e42548c9301b249ac5784fc99bea10a269cc2432342095a2d6c6c70e8515c669c82a50b0640e49258581138e06442bc83bb24ca49a42b889cd0c3211346c791ff136115c61dd858124d2271c0c889cf0b5a16044e384e10b0615e41dd8fc924f21eac4c485710b0e4a2a934c581138e15e44e4926d0f561d348e1895ca4cb035c44d524b9a720a942c0863b0af24994925819101b212a430e9266a4970364254861d07761a6c351868f0e461ccc80e925b24d2492a932c5810b06036425492649a734a341528583207218f431d857912ea0364254861d077615d435181d50d820ad669c82b4a51b4a341525293849a36ac16d85fd05164a4610e8280a51f0634506528d8b02160c57650398c7640e28ffc63b23fd4a2e91d81b70a894a26226908ca50f090c2fa8668a40713942c49202a50b06340308e0ea507063450052819ffa097269dcd3b0b4d49fe0c08514a4fb1ca43558112a4f70af43e8527989c2187412185f124e21c0437d871b0cd210546b9527581ae2262921c191227344e47e6523d8c161f343c790491ae6107c12e5219a432096a907cdf51bf534e608a813c8b8b177484543278bf21942152c5c5054a463c69c8c7524ba48fc1dd920f18e213845738b59064e31da907d25d210e31c42708ae718e62d640c8910b8bea442a8e8c5f50a9a1db269cc5c5054a474469c89cb077648fc8e89087241e49744e384e112ea26244e683278322090c2fc832704ad483e4e3920f24f2179c4e4520fa4ba1874347901d24ea25d28e8c4af1e27351c8e84d39854a48fc2e28f1301b212a4649925f026a2d845788fd903221c141e5862f0042007c00d81a301d234e2851c0d9095248f49044f138b8a0a9491f83bb1e26428a193c3270e01428e92e861d01b212a43178705241e428c2c386510bf23f645b1520f81b23d3a8fac5f923cf11c48114f519fb22a827a7cfd916bd3c4e92e861d01b212a431787051fb22a64931920908a22dd2193c7230ca2161c2b842a78bce490a152c5c5231e483c2e291e723ea31e45738c75094648ec3138c71032249ec63b85dd0fa2422c5fd83cb0042006c19283270346126c63682a5054e176c2fe8b5919ee0b347898f5108863d3a93dcc710322138431686050bca401c7ee51f5a31e474425489cf1396128c315862d0c4e0eec4e384e124f627342ee87d107960c94193849b13860a9c1fa85ef0bb617f42fd898923ea49b293dc4a9138e179493cc4a912ea0644270862d1f921eac2b88fdd0b0e15642cf83f11361483e9078c750b8a463c90785c5077648ec92e861d18f21a6c391925b18e2428c2c385a1042e151463952778b0e494611585a4a41f479c8e89251139617148c7920ea4db273c92d89c8a41f17148f391d124a249b490741ed848607b2907c61d249a1a6c391923b077627344e389cf2146496c1e5858713920c9c907526da3a216b49365275938e2624939c19124e3090c12b45ad8c3a4934347874d0c5e1c144e3819124c616b4937c41d1ae549b64ba91d1895e0af48e852518b8a463c2e2925101b22bc492f8c9324d732840c8861b24cf45cc31752518b8a463c2e29250a3ff0fc48ff5251a4a2499c06c861d24ba1a6c39186a30e6618bc38283bb24ca496c931924b992a492c64852658c3a) (ReplayFast.packedGroup 6 0x122e3f8922487db40241f64477832217c46bc92732686090c38284770b79111e22393290ce20af42458787191a4c3c651926b1905122e98782bd195633143c390a3091632d23c3c2bd024e1e1a338d329057a4d4c09391970ce2322c63a8ca124d63202338d353024e465c994920d0ce231b42528c8515d2064465e927906622d6c81e8c2c8ce34d4c0939197057a40e49358670a07b17f48f34671897217bc1fd903d0bfa4b348f382c7206a2b9c61581910ce140f61fd84e116b21ef4573503987f613849a98127232e31e481c8af50f7a2d942fe8a6123ce30e4198903ca41b31ec270919718de49bc2fe819d23ce0d2c9068a57185e4a842ae8f52a4df0fd457587bd16b949b699087dca4d712942454ce999d21294661512fa1ee192a3a9c6c90ea514062fd91e6888f2e0c2808447214732342528c76888f2e0c2fc91e7262218b485184a518ea2b9c5ac8c6d185617dc8d283fb096e245c52980f303161574223912f1c05428e988862b18de322c5ae8c7b15d613841fa87bc9e2713843de4d7b866230da5c2c2eb162716643294657970a4d445894501a65214042fc8af3170617e467385ff19361a6c38d91c314bd1406935850115e649ac2808d7b0c3e4ca415e8c9f09c218bc382935b25964b2417486568a03187c994931123ce49b4789850121462bf2280cf130c3e13849378ae9153217dc2809354a4df2a6c9a58af6a4db4c44994861f0c5e1c140c8825d264e49cc06b8b58a4d72e0c6468b8319164c4498b520d866230ba8d2c5990ca13c4e1fb926c9af70fdc9354d1785d64b941574b838966131c7898d7a940312d4219448b8972122a3e2cb8324862c423abcd170e0a095c0c8933d26e902d62f280b5140112ee960850a846312e41fd81910bca138430e860b246a1f343e587cf0f1e1f047e98767241a35cc12382490976413c2228231006e0b3c02b87c48d4713cc8d246718af61fbc3f8878f0eae380c9b58d7289170fec35186710e720b1c96c848a8e9b1a3c80e874d24dd44260c8923c81db03b48844d4f8972353a9bbc5bb09154dd66e18aa4a6e7187c9b8d1af1b862a726a7c7cd0f9640ec7e98d4f091515c6270857b0ae137262f28dc8a2a34544285536f95f22a7c58183f516d935260c8857f222e0fcc0c885eb0486095c38087050e361f5c2878d490c154db68888d72a68b1d3480e825d04ae032c2dc9345086d1ef60c882430f794dae1bc84449fb715ec7ed53698bd217ac5b952bb8af64aea2b8c55b0ae149e693c8d788ec7090c2f88762a6cf15fc2bd8b22a6cb153483e8da6a4df15fc0c8926324de4ba27a7d00907d1195e08a81d51e9e1f7439c870d0916195c2b95363814e0faa9b0c57f26bf0644974535d8b2a418a9add27316c5454638d91508caf12dc2c3865696db17ac5b6535988a244e291ed23d0832106c92353578afe15ec57e41f5877e07540fa4fdb8c0e3f6c7015355848613841fa87bca58709649618446a22f090c88b52ed857a4bb29a9c2bd0f0d1ef62fb87bd24e14d2e9a5868ea6a317dc12187bca69f0a3482b5229848648a2947c191251d4a860c692a0a69b0fec9a5c2430bee1d8a9a4ccf701fe09543c35347832208b40fa4f1b820a3c6a9a2c3290a1d4d0e6b49033a06649c29a0c58915994cfe27085728dd7064437581f69ff318747fc533d8c3e187458851c1a382074a81ec55d20794cee6d68258a67341243545337835614ca851d0a31bb94cd62a78da6a6673ff4287533195e249cc5b0532f958649cc59d532d8dda0052995c8cb01e62c1298bd3290c3a4c5a994d25d24bd4c9e48e88c324e62352992c32306e137d606b8df49e9f18747a752d38c163f5432551a7a5a6469a991d07f0e794c86813848a81cf0f2c00d80e726014c7e30f861d19154c762dd92d6a6374c0498cc04702b54c5e317870515d62d7493893158312295a82dc04d20b60d32989c273055d483e06b920ea6230ba496652e785be4b9a987c61b0c3a33c2986c45f056934862f48d20a61716048a45309896e421a983c329260b160428d530398ea15f45735301811e056a97fc01900420d326d9c5df09da36ca8cbc61d232d4ba668b870525d2095a97ec4b71a8d29a653485530aaa291a534cc410abe29a297dc61f0c3a32ca5b5c5eb0bce2daa97cc2430bd609aa97bc22d05e54bae97582aea5eb0da42a252f381fa09fa978d2eb05614bbe2f585e916b54bb60918786a5d7094c12a8022967f17ac2f48b3ea5cf0ac42e692e699cf187c30e8ce69a2f1f5c68b52e98b6a16bc68652e785be0acc972c2210ca54b8e650857d15e936be27285891b5e375a970cc9f0afa2bca96fc21d21394b762268438a45b0fcc2dd922ca5b716043e852d9822a0ac287dd0fb0c95427616d824d21394b5e0c48256a5ab12e48a152d38aa6439c8f987cb1fa611e623c8d46a5a30da42a3522da45a10da967c18121c54b362fe824d258b0af4962520d8e520bda375d20d0dd5465e30d861f19d114066ee8501232d4b2e12682e905614b2612682e9055d4b1e0c49270997b187c65e52c585620abc091821d21394b0e8248768a26f439c7eecfdd0f9a16e489b52c18b5e444295fcfb90c194af60699234a5772c942bf8ceca573160c69852b78b02488295acffd1b4d4ace2bf92aa930327bc2bf8980a56315243f752af81a6)) (q (ReplayFast.packedGroup 6 0x1e846af50338b0213bc1008512a06338143935009984227f2803c5550abe2fd27cbc55515bd19be2f2866f1a81302e0ec8c0a9e934ac43254f478c062d1c2ed4f3d85962caa795c2cb0ee53c4e2af855517553afe014806494a331942aa8a509aa335448a08a10996b32d471c90dd1e6d394e2038c0c998306246604e03831244626a4c2850186176a678ccf103b22fa2610cd490abe380a100c2011841380e2a98a069b872b8c6a4cb1f0aae282a673cce719b92d1e1278b469a47348c3204ce799ce461455c85891575339e9a08ace996b339c65a4201a49208025a3c251004508065a38201058616042ef8d489af329dc524855314e5354616682d1144135265ae85a11a47089c0454ce98bca4b4a66ec5e523252f9614b819e968f011c66e4aa9814a2aa25a2cb470b122d12348c69117792f8e5f2858917c5339e0e381bb1c85337616185810bbe14542e784ef21e1234648188d099b739947c281c11ee5333e1fd84b92085333625a8fcb004603742194cc19782328c1229216996b3d7486e8e5297332e641688b3c99571c2c3f84c1b89661f4205dc0bb017a176a609c25105012e0e5c18f5d038a394a606c4af0931302e88c82cb20612fb68199224972317a46424b83838607347214b5d8966190256bd1f7228523265818adb08ae232249ac93515ae1174227893e926b32b44998457188d23464688c129207240c228890308be23e2154c2a908a2117c49a4ad798a6114c48a440d881a0f2a525c1912529240e605845911ed0aa64948459194908c6154823108ba114c62848d19836114c48148c798d2115466e47c588b6118449347878bd635223abc75708a2117c463475795ee116446246b98d72116c2288ad88d732bdc22a8ad687df2fb422a8c0a85cf303422d8bf0855332ac4988457188908c6489844f1279039e57f8b0b08a6234205ac169016a12cc07382310bb2093415484330862037c99482e7069e0c6c27f875685cf02d40738231096617641548431086618141268291026a0a641b9833d07963e5c1f88f9b028a054c6ac83d31e563afc790811b01420fbc35c42a98462093407380b508d64ca4154875684a72fbc59c80f311e508c612980b52652039c2f087870c4e12cc15e864105ce08c2156c3b7247201b2129c2ad01ce3334302829125da040c79087871f3e014c30282910ab2094c1f88f9b079a3e5c03e92ef07a6182c3e687d720921cac99782f705ea058c6a842ad816a4ca4073846b055a08c63c3875704621f1465a8af08f8b18343e58fd30f9a1ea43c782bd1c06064457a85e51b5e2bbc30192c5058e40d457584b915d108c62ac8c350ab217843c3862709660af432087c518722fac56a8c2d106a08c23e2c55b14951d5e12985590ead0ab615680e7199a1e1c99487578c1a1f343c79049266218742708e0303222bac5748a9907f62db2156c0e70ab2333405a846b01ce094e56a92431691068e0c8913681cf02d425980e7055a17642e68253049a10cc06f8dbf03460a449538f4889ff049c24f42ad89fe02d499484b301ce0ab464f84e1254e1d5c3e291b30872172c19492c50a1e0b1c3cb872b05ea301a3abc5e10f0e189c25982bd0c821f1414891b308723d24204804d069e0b9e26491ce855b039c05a84b30f8a45ea073c4ff016a12cc15e846d26ce039c1268c9f254e0ab496285cb0c064d143d587f1194636bc64d42ad85ce039a0f6c3cb093d039e25980b508da07b42ec824101ce10dc19492a726da327a073c0e7057a051426c82ad05650aa62678d2281cf07b412985d9016a11b414882bd269212cc15482ab099e0a941138b5d01be068c3ab80e683db0af405a846d26a64a9c64f81ed055e1364156c221042a16920f6c12705220ab411383cd033a07b25aec15b184210da3abd2a703d913fe05a84ff0eae12cc15e82eb05622e142e5814508651f160a293528eaf17345c244ff85d6133c69741ed9e7a3d342b68f4681cf2c8c5c88cdb254a253205ac4ff016a093412081ed01ce497c3e28757162b129463a44ff89fe15ec30e80b5049a07b40738b1503222bac2529370962b4ba489c874d894a2d7232bc0f31e4113fe05a824d198102d60f684ff016a31d43c386570e9a1294645474da652475232bd2bb19d2195a05ac4ff03da15ec05a87870e9a2c5425291d515e92c562bd8b150bca4754950923c8e9b07b405a857b0c3a2e0c252874c970707b427f80b50f0e15ec30e8b830bca44248de4b838af606449748ccf247902d6270857b09fe07b45c180b516012e0e270857b03da18140c8900722a113fe0f68b83199a339c6bc87c50c3e12941fb9361154a44e45b684ff1b8535e66668b830af635e42529373094a15ec30e874c9af3138430e936f26c206449b4923c99cf3334660ccc115cd333630082e9258933060f6819122722d6265ac191242e16e48a84aa78c06150a32bd35f164911de30d861d1985111e16682f283db111c6bc816926ce09342ec8657261e039c8518cb5193e138464683f708ee2c9c0f68aa688ef13845b18ca308ee301a65acaff25562dba32bc67119ce32d464f84e10cae2bcc1fb84e116c61ef46414657999a0fd432b4cb599ce32ac57f8cc116de32d41fd8f129af305a412685cd04ab0a3430940e784aa176425982bd024e039c24f4cbd83224a0a338c4c71a99) (ReplayFast.packedGroup 6 0x58c07b47579bbe40d2073c75701cd1e06260811d21221e028c9cfcb0861063e0c79118a0870134821518b8b06422a75ec4511d7a35023d0c5f10f41461629785231f25458e02891628df30fac36e86f8879f04741e7806484f305f41b89325004209e40dc517b87c243528bcc3db06260d7a8b0c3a11b79441e05f91908d2f00a434b42fb85f619023e4c1650f91416e82d8726a003160c80051018146019a854c5e92021428639a83369a9b049c2ec82b08c9f17342e581271a9a0af4327501f8592407a840c2bd0561416e69a901ea07303647ec501f848a0a7a804c3f50889401e1bd8fb29f5312a42144caba44a32ac80c4f3f8c4209143344f21a092188412286690d42128c9164db79b6e019a6f0cde10c0d3c4e12582c904d53bde2c1823f0b413af63e6875d202d3aee2c28e63a2f214621a3c58106860d1a04dc16f013646aa27fc4af09fd394e2bd933e9beb188c6c44d9b8af642026bcc09f1f51065e2c2819697cf186c5f34d5f80a642a2694c1bd220d345e01a8383061a141420e833899cf0e34016806499bf37ec1228df481c7012c80a80e299bb160466cd35d0cb5330606c911c869b012c1a64653a03e4472159c6530442345c15980c502593196694860898530914610c0d32035303699d856a97eb3bdc73181051e412f967d38e7120723a2258fc5970b49288e2e585cd019123c627783410a25113e66f8c6b089e3312463cbe517fd1e460ec87e08d23357c28d43cfa12219d2173c3cf0115065e27881970a29052610e8790816705a414b8149058602cc2c085df09660b9c0cc806f2315120e1e6808a85cf1604108420189e242f2091c02302464bc20a4c14922ee0b9c1a08581229201342768201089a05a42ef819b02ea288c96885cb02aa46ca173d0cf0291053e165921f223105262ef858102d2052420792e1163e120a0a4c169040205240a785df0b02103c2268a23118e055417391b3048a0fcc34892130aa630e2348cc6508aa3362173cbb108c223c20a7c149126a08020a4c201089a12cc0b485810bbe052451182e7080e35c46cd814f068207b2173c5df0b0205a4100844d0292288c20782e717ea1a4475e844d02aa15ac8d987270baa412479f4bf598422abc56bd0e715930b2c6944a2396ba2b242e88da085cf2b0c51a8189200e0b9a35cc55517e90b9e87387cd1c0a2e5a0a4c5df0b02103c10084b302d205242ef8581081e08040b482e715ae1ae4348d0e70fae1cac2b58a22829318945ae918f07de2b5c34884b70292127256bca6908a2116c6bc855518991a468b08ad705961a421f7c3ef08a2116c5f742e78c360b9c5618a351d762f948f9868f1d7a40747014be5894a2fea564c07317c9080610091770b02452482d8341009a066c0ba859725e91e462cb85428403177c2c0840f04024b8c0b48ac909050e7e030839e890730a45938a9117d21e4411681890906380a564caf5193a30e42a98cc0840305a42ef8581081e080458f4ab583b2380c295d0a10ae508060b4918f159208042ef8581081e12cc2958ab5080e394c24f84b7029e33746b88587099a167a55acd410fae1cac8808ab51a821f5c3958a238806288a295cd410fae1cac60642018bbe160420781690402339c2958af299cf35043eb872b181a44046a087d70e561f3469a90491e2617947bf91d5144a062491a841f17653036557856b158508060b485810bbe103c1008b1f963e14ae6038bbf059614ac52f4ab5859633a492c82f28403179430587cb1fa61f3482485df0b02103c2598169231e0804610831d156a303425b8cdd206a1a441659008956b179430587cd0eba29a48ca90491d7a4c5488c4201a31e177c2c0840f156a179430587d70e561f3482482010bca182c3e68d3519ce2b0c25b849d022a2abc8a1c24521e12ad62ef8581081e2ad2564c5810bbe450a55ac5e50c161f5c39587cd20922ad4100d1010402100c5124ab58bca182c3eb872b0f9a1d74564856b1562465455a5143a1ba2d72207c627081d45062c08d3aa26f045425b91a895932b148ca8ac88a57062429542018596080488c510983d20bca880cd410f9a41245cb90099c0628d25f3c6210c3a2f9a3cec6210f3933066608a609f2f0d0420484369eff15f45de4f3fa4fe4462789c2cb05e644640f487e09d7b3c4c511ca2d1456288c513857d234d3aee2be8c049b8707543f04b1f9b862c7a591c2cb0a552c7e55e8ad114162c7c59182cb0bda13942c4864b0fde1fc43fa90490eb21cac88c92530a6530866108f9720113ad675a8f7f1d7a07bc7a14eb59d6a07a40f88eba9d6b3ad40f58f3ea1e30b2c14f50dda202022a545c55f0aa62a2a867c58122ee416c8a450bd8b021452807c033201d428e0ec8d129a03007468050438636008a819c3cf09de0c6c28c5031815603da812c23f0425357e1a684ef0a2902ce0b480b28db71b6c0454cf18ba21902059ccf10165348e37f825699e3189c2c085df081f0af45ae420185e607a481240b3816608042c0840f008a066c27885128f2333c459345c18be2357a2b5c2cb05e914ae81892f6816708048bb90bd0b02177c0f382c3206612cc5ae85cf0c4a14641e781fb1a461704045852b01660bbc111836b0ada097c294856b02e61e4486781dca0730de473c440f84024c12092c4af081e04940f647a1a4e2))) (q (q (ReplayFast.packedGroup 6 0xed49af4dbb86e60e4c1b583191d3d191e29182271d59029e28e800b1d4a087474b82251d5a014c39f86cd0b26191c007c4d11d51002e10e8e9700f6085c74c82251d5a014c05383d90d26424c37990910b1e164c2b686430c8e3a8c75484c908ea125c7488dbb05360482004c16300a6099400490c721da43e400781b28013002400590fca6fb085c10c8e951d3a05cc13290b98366421485c422f87be08ba0f4c1e9046d4dee75187991d414de61ec8ea4a6eb3f8c752537387020e1475284cd1d4d4dc603d90c6a6df0f541e983d91d423a8c75685970f314dae18f8fe2a6c335ac7484db18a4e3aaa3a1ce971d263a6410481e9039228122b0c01700dd04c6186936107aa04c428285610a4e089474a45ad814a019a2b0c5ad06c104c61da8ea707623a7c18693611d5a04c42908db11d321d0c7f586c71c9e15843028fef1d350ed61a983e7089a4da41da8074a6d30104036536187020df41ba8e0726bf3a9c1d88e9e84d307a4134535d8a423a7c72783791b6216b62d68562a6b718447505355874a01ca8b3c07b22cd4c9e0e18eaa9fe3148c0009326970f059c0af8ea9092e3a423a5cea50a3a00046f283d90df3165c75640018002002c5c342639d1e37041314131826207340e493491c0d04c6290837f014e0f540988ff106c104c6053837f07aa46741868e9f0026001c05386f9046e079c290837f0cee43e43a58067035e158c7038e9509ee01040988e9303d24d4610e8e968df30dfc05383d50df14d2e75581bf26933fac74952f78a5e0c341f183669e1f4bdc6d692d697af18745eb4eb38afe2bd2757cb8d184a0b245ef48c5918a2d0c1688b9c918b0b341658b3283df23140f781e91d65231675781eb1e1d224644880d301ae25da448c8c501b222425ebc61f0c422f5a392c09d0e49373e26c8dcea683010c07452278bba489a993c1c51bc9468e2ee91a29e7b22cc06c888e910302944404eef88a2312a773c37300e93966008835e9c7338e47a58f73037a399271cce59038a06fc71c4e599e6e072c72149d7914a035c4eb4cdb9706336a71bceef1c6e387c0e08ee69c8303140954e37a64e070c7084e339cb2390471b8e32982b0b3479e4bcd96e22f341648c14a67f443451e4e419cb207240e581bf1c814cf61c083751ce94cee2548c72a22f13842f59116a66f0fd42288422a58b03649624d9d868636746e2533189664c5a997c4b108d63582839c46b236535a68398d68a64f07140e68ee0a1d707bc0f58ed49f4b17342eb85409bd317dc0798de8981b09146064f35870e3e9273ec4d30b4d38de0e281cd03963cd2706c4d92045382e2938e7c9c13382c71b8e0903d2383271bc1eb03de38da727ce930a0a3a7a71ac4ab093d38ce8758e329c17382c71a81f11c9d453e8a7825aa64b160c3e851fb9b36371c3cb85af23f54a7e94f8d9aa64318b479dc55b1e754c5e3118640a5e3008c09492f0a25f0b2c897856a819f092406782589127235c06c8892a1c317ac8709270a62b16e412b53118e761dba97ac12724c1046608c9178929b16244a652ef8afe3d8a83ed07d0a111cc639d8730a5db0f547f89178a5cb137c94352e182c640c2673c0a519cd3fe62bd8ff898cb17ac63252d981ae276a969c45f126d4b4644f80d9124d4b363018288854709140ec82a2a597063488752c98bea4cda956c225255948761648fc505e6075490e52c5895240ba960c5e105862f5224ac18b22950c96192849507a135261428d4901f94aee16f83089ec7064425d4f3b831a12ea72ccf3b1cb238fa79dcf3b038206f47a24f3b9e76071c7b152b1848e09620d1c5e50afe068a955c5e10c4a12b432052a584323942941c63b0c7e083a8c9c4b5232549fe0258430a4f30b44125829c8cb3012432c80e102520ac2937c4b5086d475e1f191d6a4d702740334f138bea06ac7894f419e823d2c7c281bb1ee53d067a081c9037e3d727a0cf4103863cda87bc5bb089141ce87b9072a4bf12a4350525388da408a0cac18d03122a82018c03103e206546bc5239839a01aa040c027010103de05880f69e1302c408e4f079e120e04783513588ea04b211ad1350469487e1a7801f01c112f684484bca42f10fc231520d804e0192904cd0d23ef17ac2f48b4ca1a3005c86850f584960a7a16bc17103d20b5a868c01f069d41c603d81e920e11a1e36886868f330c7c1b846f18a46434436986f10ac5003600680130f3140660e58e109bbf014c02a826e877b160c1de420784de377c0298206a01b12ac263849a9fbb035c87a44bb9fba16ac25d4fdd9fba182275ec0d90952482266cd01915d2403457989ff0aaa156c2af8aef15da2b542ef91770b024c2c194834319b206045738af51d7a350425487cd12ea41242079119155d4066574900d15e611542288ad515ce27fc2aa855b15de0d1c57643eb87a60faa806cae913fe47dc80c900d207a2a62806d1f7203211c48f3908d201a2bd280ccad50aae157457790cf15d940362fb91f715ce0fd42e385c90bf62bbc2a881ab15da160489585150652060480680d711854036121825b0df61c0c3838733203209ac2138ac305a2128c80687d0a3ef11b481185fb15de27fc2ab8ad508de186482a8aef0b9617242a88d4515d9473e02692d1036a066a8dec5e70b1219228d5c5d5214a127a6efc26b04de) (ReplayFast.packedGroup 6 0x1fcc83d800b1d2a14bc0548d5f027206cc009816f06c23a4c1b980610362381a005c00b01df1f8c3a1400b801603bc00e86c5019103be0028ea107c6089475640c9800a3a8402e8e8f00f2057405490ed087e3a9c22184cf1d51002e08a800500ba08945118fa50a82175406440058262381c727851d000a0174747801f03be3a541328e9d00160254077821f04323a5c74c8173038206bc84a86730ac5002e0ef8e9500ba3a3c00282651d3a393c28e800b0262381c29cc219043e3a6474b87e30382459a0efc1311c0e002c002805d1d1e014c10b821d1d563a6474b82230fc6073474e816303be1cfc16486f70471002e005853d1d39002e29c8e070132393c28e800500ba3a3c00f82651d2a002c9ba453d8a72381c00f82271d5a3f8c9bc4539800a0174747853d0a7237043238ead044a3a54132853f844e3a7229eceab039a07141c18e988a7314e404b801f0ac514e60028eab018a3a640e6867b0dee19cc84a8097000a14e474a8223043a3a7474b82390592077a29cce4f0a3a001402e8e8f04ca432c15bce9d04ef087c74b40c580ba3a3c10c8e9d042e099474a4005803e0da402e8373018a3fec33c81311c0e001474a82171d3209dc6e083a3056e3a7a13bc7e324723aaa0d6c3a70742370475590b51d3d00160988e07018a3fec33c86a520f60dcc06380051d32025c13b400586e643f40028066818f07048808005800a06b2062c05d1d1e007c68d8d190a7a3a7429c809902ba09dc7488e99026203140638e0704463a540e083710a6e4e4475645398a7a3a741b9805d1d1e02a400f80f502620dc4703851d1b820e9c7528eab04323fc49b785388a7b0dcc02e8e8f0152007c0b180f506e214740988e071b820e9c7528eab26de3fc413b853988f63a5429e85a488f70714000813884ef017474780530152007c10d8217043208547568e951d3a3a5c0b1807b04ee431c7f88ea506d20e9c7558523237641ec1d486a51c0e3704679422fa10a46ea0efc22f1d32077c1c1c2171d29077e02e8e8f04ca05cc1178e9902c601ec029801f04ee1b7c38e90c703be0b642c682d584363ab2117c05d1d1e058c03d8053003e0b54751822f1d2a099413b90c707a60f740078ea4845f346468d822f1d22031406385391c9d0b561178e91018e031400f8d1b1a320b5423d8e9485ab08bc748805d1d1e058c03d80530152007c0b9826504ee1b7c38e90c704ea0b5416c822d216e1a2475486cf097e3fec8594277a1f21f0c8dd422f80ba3a3c0b180a904ee048423a853f01520174747816304ee048423a83831d2a014c00f83710a3a08bc37c438380ba3a3c0b1805307061cfc366801f0d163ab4727851d20163a8c2b6858e8e2343b4362c25f03710e0e00f83830d1714f41b843839d5a0f7c29f427780ba3a3c0b1807b00a61acc84f86770ade08cc13b8e94856f33e47554277844a3ab41ec8ea50c8e017400f8eab1fc60da470383731b8248e2119c6b704c21b8c35990f902e6099438881ad045a1a2a02ec01f04664e1402e8ead044a3a5413b82211d2e005c10d8e99056e25c434442b783820e0a13bc05d1d5a089474a8055017e3a441138e9d04423a5c14d821b1d321f8c8eb80790152007c36590f921224e24863423380ba3ab41128e9504423a5c0b9821b1d321f8c1138e9d017e3a4406180c11a36346428e85371d423aac0e1938b046606ba02ec2771d32085410b8e971d2a3794365805d0a3a432c9a590fd1c0d01766f286cb04ee3a6410b8e9500aa02fc74882191d3a085474b829b02e6030415b91d700f24dec8498e4f1d4214bc362934b1c0e01744764e4f803e0dc26f2c0bf1d2209dc74c82191d3a085474b829b042e3a540b991d70152007c866909103be04842b6938688f714e41b8427788f63a5474d8277020111ee993847a8de31f8c297915d26911b1e7278eaa8ac74494035447b8fc6007c00b801d1bca0f641f183df26f63a947508ea30a3a0da48b0936b06e63a7c7038eab19f21bc433d86f70d8e08dc23d85629bcb1f8c37991d7017e3a4403c801f1bca3a842978971027137961b883690a3a0dcc6f251d7817e3a4404a809902c2057c7548e9d044e04c410c82231d5a381c74c8e9503824e44750937323ad4e461da8eaaa71f3a8c28e8798a71b11d41e8538b82be02a400f829b22ce4e2609083db270f11d41e88ea2a70b0dc475053838a463aaa9bdc3e307be4dea29fd00b1d4514e629c853f0bb54e0610e82b6a6ff03f474750b9888614bc85c536187b2431a9afce9d02c63a3c0af9360a203070488040078da642543a2867306c2001c034535da0f646ea87ec1c51d553fc605286f29c9f07147f847e381461bce0988e068c8f0f8c1ec83df1d423a947518565874e18421dac21f04463a5c74a81730c8e06bc36986f30fc615b491d8ea2870701b470341319c9e159475083831d5604c475383b51d4a3f9474f830d1fd608949ae8eac9c9f0e0c7558feb1d2607243a1c2171d3115961c18225042e01d41d485a487073a5475583831d5a3fac03a806d1d260dcc02081bf0ac91bc674985659c9e1bc21c1ce951d56086c74c83831d42088403a8feb074a393c982874287073aac0e181311d4e0ed47528fe51d3e0c341c1852700da3fac0128e931c9e05bc2b241319d562f6403a8feb1d4a0eac7498ea10262)) (q (ReplayFast.packedGroup 6 0x3a540988e0703821f8c028831900c6431c03e8ea304423ab4063851d000203be1b98610818f002474a938310c5018e0078ea100c60da2053c0051d4a001c0078ea10006002474a81311c0e07043f1805100f6459c863851d0cee003474f831906d6018e0988e070006002474a81c1000a3a9433b800d1d3e003c75083730746029a006c02d071a16b2002c007001e3a8400180091d2a04c470381c10fc601440028eab04423a5c03d800d218e459c33b851d19f23fa474f400d800a089c9af400580c6003c75080ef001a3a8c7568005018e087c74b856d00123a5400380030262381c0e08fd7219500160068ea300fa001c00180091d2a04c470381c10fc603d48b38005056d03d60078ea100c603be28e836e800b001c00180091d2a04c470381c10fc600140778138818f05d474e40639d5a003c75080070006002474a81311c0e07043f18373074e029c3638eab0dea1ed429183b50472164c1678e9c801b00240078ea100063ab40068e9d000e3a540988e070fc6018c1b986c7170e402a031c00f26b500360078ea1000e04c4703800300123a540e09390800f003c750800300123a540988e0703821f8c02e800d000e370474e821f1d2e4dbc75280c701ea3ab47f48e9f005a018c3398eab212a148c86540f5801e3a840638ead07be3a8c00180091d2a1f8c0988e070382017400680071d3a087c74b851d2196184484a86730359031e00180091d2a1f8c0988e070382017400680070a7d00363238ead001e3a8467f8e9f001a3a941d3859706dd00360988e070132003c750800300123a541e9838d1d4600343cc400f818e026400740c780123a546d881311c0e000c0e087e3018e3aaa007c0f51d4a000c0048e950262381c0e087e301f6147475580c707c2003a07dc0f51d4a000c0048e950262381c755852710c62afc00740f58006002474a81311c0e07043f1838107aa36c433340ef84ca4dfa004c2250006494400181311c0e0024077821d1d2e088c74e83730fc604c4703800501ea05dc339806b1d36136407d8dc082ef01ec3f181311c0e01443a4817582ce003a07ac2251d5a0f940074009843a3a5c1128ead00061f8c0988e071d5607340048e930f3e07a42b686f51d4619dc9248cf91d3d00260018eab0262381c0e687e3000a05d400490431d3e33e433d86f7046e079c82e83ca801305d400181311c0e073410e8e97044a3ab40028ea30ada002467c8e9f009a008c18c8ea1070e2932077c1cd1d55000e74c80031d5503161c085ac80170e5c3df40038706000c29182d4800704c470380c504363ab40988e0701de085c74a8545042a3a5c001821921963a7484a8673001601ac02e8e8f1b82058c132864708f5002e098800b1c0d03be1c1821b1d5a04c470382151d2e000c86590950ce603bc75083e3018d03be0988e071b7604c4703806b00ce00b402e8e9f1b820c641d1836a818f0e1c33340c5838a0e0a054c3d506ea1eea053c1c10fc6001433b90f900d6031c6e0825f020500361f381c10fc61d2a003ce8f02c6098a001ce070fc63a647f88ea5012e001410d8217042a3ab474a8e970a46071486580031d420e1c00380fd0019000e703800300bb001407e40039fe23a947478003001b13646e040038fc63a6410b8e9504323a7413281c504363ab429182151d2e432c84a86730d9e3fec04a80f5000601a4005c373072636f474f4009843a3a5c33d86f70ce61d1c0288217044a088c74c8ead1d3a1f8c0e683df1a0608e41678590800b007c0028ea100163a4400483e107b603bc75440098366029c74a80051d420174747800d015205dc756852f00123a7410c821f1d323a5c99390cb0da61d146ed92f71d460f2474f40a98366029c74a80051d42017474780a9012a1f8c74c80c50436085407c8ead1d2e1a94297935c82ef06cc0538e9500ba3a3c054822704423a7474b816304ca2e3a006c1b3014e3a540068ea900163a4402e8e8f0152125c751807d03be08bc75682271d3a058c0bb422f83be002c748800d1d52125c75184750366029c74a80051d420174747852f00120f1c74e856d04ed077e0d9800d1d52017474780a9012a1f8c74c80c50436085407c8ead1d2e1a7c36481de81df032475140a781de085c74c87e300ba3a3c1118e9d02c6029a0efc00b1d2200147508475092e0f1475140ef80ba3a3c0068ea9000a3a8407782171d321f8c02e8e8f04463a740b1821d1d2e01ec054801d0e2106ce0068ea9000a3a8402e8e8f01df10fc2678ea68193125c1e8400d801a3a54111800d1d2a03bc74e80051d4202a402e8e8f01921f24857800d1d2a0594029937126a103260068e95042e3a643f1825f00ba3a3c0b2801d014e06e2006c00d1d32001475080c91d5a14bc0028ea100ba3a3c054821504323a5c74e8265045e1f22064c00d04363a62006c6f30fc601747478165000a3a8422181c11b62341400683668017002c0d982d480173a643f181b31d5a002c74a805d1d1e05740028ea10152007c11382211d3a3a5c132829b04664e2406441b380163a5402e8e8f02ba01e40028ea10a5e0f8c0ef8e990fc61bc40d98e0704ca14e474e41df800a3a840058e950a5e0174747821504323a5c74e817326fa099485c843f03663aa47538ff1099a3a920d9c0051d420f8c02e8e8f02ba01e402986930e8a) (q (ReplayFast.packedGroup 6 0x3fa61a8808e9fbb03cc12192c29acb12b46b24f1b9e363bb2710ce23037638827ebd25308da172c8d94fd5857a45627ddc243241d3ea616491091f893e96161820a9f07137c1344ddd812a019227dc4fb1bb93c6625891ca9e1b12c426d4eb9822a4032758c0cb08713abe0e38e489d5b012c98c4cf599ea02fc84e8cf697ab2f5474390071f752f568bf8bd51cf53aae3bb80a3022535de92082590b6a16ec6bb4ea98c5a47aa0e7c551039d351625a843888df17242e5846f1a892fc64d0811717e11cc636f80d904b502a60198375061a02a4398833687c70f8c1b24ea785760aba5bec5e916f93a9603d807700fa3ae2751c58304193a8625884389d3f3f2c21b4339883a00dc19c4d21938227344e191b51a413a76113864c83bb186c3108be882e705cc0ee4e41887a03da155c2ab1c813a6e6198c73066232426ecc4df031a376274cd1050c0d3a5e15c82ae96f73f347ea9224854b0a944d24b6f95b2230454b869712e5237e63b84a91399235e46b8b6f11be114446c4b6f88a6117c5bd48d791ae2d9c22c8b6e9d2b43ac0004e93a48209626a7c1910a810cfe2c28d4f032e0cfa748c5cd0bae150a675d367163615f46754e8f8afe3362727c18d2266154495a4e078466477a6f9c2c31399379626390869bb70bb432d4dd98aa21432344c68905e929d61648a75203d375e825911c9b8330545d84dbb9342034c47949bb937615544ad4db1a0b60bd26d1c99101a62382363ccfd0d8d309e17a8c2721cd353e6a785129abf007c00d80e89a9f34fc0cc851a853f045c253829e9a7b08bc06c89289a67129c08b80d30ca7194c09e4d2585ea1c9c39490490f9e34f2498d0df1c0122a645480d325b122a649880d91151346e16487b29a333f4c6eb4d0b8bae0a0a682cebd1325340e5fd8ebd134533fe685914299f32b246a04cf39d7a2cf2664d0d1086d30ee852849884b737cc12d48c5918a3aba14ed0f5053a03dc84290ca8293175c2e6814897eb04ac24f4b7d8bd617945be46cd8bda1b3214dc25105352f561bf933c971f156c9654b8787b24d8a05ac4f701691d8e30d8762957f12a46924a8183823762526c3db22791c76258871c83f707ec81f4a23813a48321dec23f0779275e013926a936f10ec8bd47f38b061fca4d2c4ad1a650ece1d990d892e305141c142eb8c624782159c2eb0565048e15e81228423160c10848ed8afe4732375c57f0dd51fce15f9024846307bc11847e385724b9a3e4c24f255105e602481788f8b0384072804b238903de0ae80f6810307ac04047c381be037435147bb8446196a3dac58325811cfe164873e8f3f1c2c135474b8b42167c10b91610a891d262ca82e28e8f160c11f858d20491d0e8e1904708051cfe1258dfc8e3b11b42194711894e045c93646f989be4b2237bc5df224d195e22c86568deb160c7ff466d8952035433693368de717846d146f18aae06ac7be41ad857e06b236fc0d91f511b4e7c18ec303d63e1a081d2f302051b3e2bd857f159d1b3627285890a6512be15e84af024e4c02363c22104111b161f884728d4b32b422f893e83df07bc22a87c483df07bc22c845f187507be4838451121101fe03f81ef1d611a6e0d5869981e609ba34bc0f306d51a4e9408da6850b17f492942838506088c142468b88da3fd2344d03704d51a1e2f5876c83a31b540e8467b831a164a337c2b92575199e310824b0f81191e3ac92c88be700cc19a86870105164e34d862f0e361c142c945b18afe06443c790490b274c54285411180a601440884591a20a35022c7c0d715f5001600285428b1b06740d08583224115b606980d71349158e26f85f30b7915062a685e721c50a7e82787ef1a6a40ec9bb829e8a7f14fc52c407f80fe07bc78681f11e310c8e19183688a7f46b4529453d93ae0364069892c8a730f8421d835f08f74c4423140978e7a19d41af809700c90f1e16482d117f1072e0e5850500d244a419c43c5815a1a5a1dac049008a056a1d6c68f0b621422004c2bf00110e0e05c812c86d7034c08693391fb10d9e0c6855b252909a60c6826904b90d863108d0c85ab063412290e2856f15ec645429ba4c236ac16d80bf043a0a2213bc583047e169a11cd2a30bd2179c664823919ba331a11cc5e904723cec2bd8cca84d33ff428642659ad6087496642638b06169a11cc5e914dd08de25489b68467007c00d80e0845f035c06989d283d318f418441df9e3e3bd40828e6083672fd40d98ecb0216389a0d9c109020e38520d6c23f061105de6b5828282eb101c2f28d71086e1134194929e8273090c61041318baa44aa07dc5850a3103d61fd8d4e81b71a6406d40c79fee4b1a053c5871ded01ae168824b01e61164337406383b249e202ec4b508660eb4937400f9ac64c2a006c2431fba1f347e840098b064aaa003c2bd0c4e17845ea40058bae17241404003807a2a02000c0010262381c02e8e8f02ca3aa400184cf1b81000e0078ea10262381c00180091d2a0704000805d1d1e058c74e821f1d2e1f8c00286730cf6425437b90cb046e09a428e81e71d2641741b84005800a3a940078ea10262381c00180091d2a07043f1800d00d63a7c1b98dbc800300147528007001e3a8400180091d2a04c470381c10fc6018c74f802d071a458c000807d271d018e0538e97000e003c75080030012) (ReplayFast.packedGroup 6 0xe0e6e082c9182a2d5a151ce070795056e281815b0bf2494a0adcc3702b6140c15184b10db21f8c0b48fcf025a0e0c66445638b061bca151c9bf20f626fc0ad88d315ba158c56085030e2226f4125819104ae150437d90e5054617fc2ca865b209e0b1c3c88c588547318462b82a3080e3ae24ded1f7169e06442638ce5210e11345a9854d1d311c468fb85e1096240044b98adb098e3394843844d15be23042a685bd81a6375a2b1c15b158226fc4698add0a0617840ad84b1200247dc2b18ae3137a045c2de83fb189e064485145bd822e092c48887110b7a353c63049bd922226d482d89bd07f6445a571d1f71222261c5a6824503220fec3888b5309be4d922b1d1f7122225cc56c8a9707f61c4456f84df0a9a158c943844d15c516f627081d90b792b8e3e5860695bb140c2f0815b096240044df8aad03222b745d384c7210e41dc5d58b2b0486150256ec5030bc2056c25889bf08ea40045608911174a2ab45d38bad16560fec0c891169583166417149bf9752234c4dc8c4b0bd2091448690a51841234e0b4815a8ca741ec61845638bd2091426f854d0ac5056e482815b0a06194c25388d3137e0a9462d49bf8a06178425888d32572056c32984a7054a315456d82391892064495e42a5898e0a92469cadd186d194e28184b102b617844698653257230dc4df8bef158211642f4819101a6097438287d70c0e156c51949bf9f6e26fa329c15b0a062b745d780d32152194a56ec15b174230b40698de08eeb1dd424749bf92221a843d987cd058e3f44153865b189916f68f885bc91a7140c258815b026a17844888bf318ba429462585e91fa234343bb87cd209242cc0698ba904ba4ae40f98adc82b72c4c0ad89bf21be26e20adc5030bc2188c618815b0cda3f7461b415b91a6097c61885030bc2188c1a88b5515c6056c6289273048637a25aac8d31862140c2f0862306a2128c4888b5508b22b64627878789c21e1a5aac8d304be30c428185e10c460d447e6909d0f9a1f2c69a870716aa490c5604b558e7e3f1456c81d9189d234e61885030bc2188c1a88b5511a61f742638b8515c642545d78c6718b644640ec87011a261c8c2408d08970b140c2f0862306a22fdc5c24eb188b22e925fbcbf7186a076475887cd1fa230b2758cd350f52394c2c390bb058e1f825fbc62d1ec615346ed8baa970b244456c8ae1155a1f742f48fd109c2091426387cb0cd20fec56d48d3952e2cac469819122092c4e58989b10a061784311835118622fdc7db8b8497ef178431183511222090c810845917ee2b8c93986fb0e0e1cfc6fe8baf058e3ac432d8c49219a318a810c91125662b625c2c62306a2097c33690eb204224449048c50962726c428185e10c460d446188fb716252d56311866d16aa18045c24b5596aa11645a64b1385da2d545a6845921d90bb630082ed162540864889021122246bc57150ed922248245aa50eb92222ebc8d78ba4a1bf4c844ad50a9822a045c8548c5aa1a30ca406592dca19b0fec97248d396aa234c7e88b4ca17309148b64ce5880e35c4672900ca16b129c61750b398ba26e4625890d0bd230a2854c407201910264c884a7174d056e5d78bf705922d52099c13302b50d3e25a8d71086610e4205840902660d3a852cc5d121a1164625507d865248b45b64fdd88b230b2624cc5b121611646244eb1880e19c22b1c56320fa1c141948eb122393ab60c889fc9d3b17dc7ee43278bf23a74193434f9d5a0d3a84ecb2b24862ab284ac19115c5424e06c9274a10b1b643009261053604b26aac5831fda09da6a6c9bf08a226d236cc4c72531140e2818c2a839f062c8e1822d0f2e1b640e749138aa24912281c50301b212a46188905185a40fc327c18d1489140e61885030c9e244c34689b51132035c81f818d12b5244e2ee862318624a24336c3510169193e327868d0cda244c44c80d91aaa2422336c66d0c9f140c3278905186e3534986464f898e193c8d2466d986e26c43368c2ca0bb131c91f503fa3d237ea6a6c4a5185d1036263900d081a1272281c503207e3532281cc2b0a0635347d6c4c705ca34ba281c5030d1a3eb482e907b8af630d282ec5031742091448892c513613eb662e8c4b22ca3552346c4a91361140e5d08d4d0c46131c8438c310d1a0d443ee93290a0630dc6168c35186617a42a68fac8fbb18048d2468d898e16fc8d245038a0624443ee90e517d630d40ec8fc51691140e4888ae315be474454b44fd81a644b227dc12f093913e62f483f5049613f427d84f90a061a3227ec5e907ea345430387cd0eba199c27e9016a06f063426f8243250e482a388d3090e213ede2bf8ad4846f129411b4fad848a371c20f916c9e5f11445a64d4d985e2e846158c31186a29142bd84a512221a3c80e913298d33edc7d684871e5d244630d861d122231a227fc2bd1a9a13fa6bdc45118a5244681b861d188618ac2da8c4f241e2442622cc451af6317282dc1911371410e25b82a4a07f17e482d5037a07e101c82190370ce205aa82dc4c71d3a413e2638650a087187430f9043098e3162823c2df0cb5410e94c9036a07f187430f8c58a06f188430e8baca04b05140b54aa7836a2a9a6f0c459215116ce2d485b31bc1404615f86f6a00f035c8084ff788be495a770c0d322d9384e7708e13037a3b527f8c4b1262d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e0c9568071252e008c14b819f0de608ec2d08cdb0a3606040fc8227079609fc75280b7236611342c885531376292441182cf0d71164695e89668aab1604258831d032e3f2c4788b471b661b6c847859b06d24012289c23f1ffe423c36d431d802e0d2418e87c28983129c644427d82fe066c13e842906db1554522431d91e2177c28985d50b9e1724260427d8b0223c43019177261613b48e7420f870e0dfc70d419b833618140bf80b304fa29a41b68581255a0c742e985a10a3606040cc87a70d8e0ca480a92490f0617943488a690442083c94182bb17ea164439846c78b02144c2e48d3f044e0a5c609451b8d8e146a2e9c23b03350db60bf85810bbe09dc15f87a10f26117c6aa84d90ba509f60bf917709da09f418c85972009066e0bf858103360db2214c55f0aa6296a1b6c17f0c0a02cc86786910f060db4194859108511a4611b855f0aa64cec4b344298c364a5c68687e108524c0c1fa80d912f215f44f1436d82fe181405990cf06da1e0c98281810362164423986908b2322bc2c885558aaa30ca457c55f0aa61154539469197ca08dc8ea88af21264c0a0cdc0210036066c348442988521f343058d410b5e4b8c81748af8bca48d2214c75d0d4210a49814731915e16ec1fb83f50e622772457d051084122663018597036e150a3f0cd4123aa1f348c6930284fb1604895827d0a291ae635c8a328f87146c28a83491a7d1e860d880730a351e4e3c985550abe243a3c9c8af0aa622da0d6cef7044e06b23c1ca8b14a119b65e7845911d515ce313866c888b4ca46488aed192616242728daf0ae607645dc43c7878e4b4c653435b8b0e42ea167cfd10fae1cac17a82cf0faa1ab43e587670f9a412422c85e701a6308406781131d5648d495885bb005636dc8b1835b097e11122e1c33d19990a06255864082ff05fc132c2650a9a156c52d42659922155452c417f8b8609942e18281033a05fa372c3cb05c3101c256822997ea02e424f417f850208f42cb82e1036e08a4748817f03c9099612682db24c209946d543e58dca1a343c183e5192d1e469308dab02524b7a27ac23d163d05fe27a817e8e8f0afc3a342818b2e3bda0dac603036e0a020bfc1b5154e08840bf4783917a156c4a4477d8bc2189420385da80bb17543e1805c8ddb17847e58f468dcb29b42ad8cba8db318dc2d345c38b2e170a352ca430ab630922e1c1b70b851a3666a855b14f1170e2e18605052e0fc400285a48d1311642308ba48ccf12d42ea87c30865170e2cb8603036e151a0bbc24d239205dc9c045919492114452345478a8a3a442a185cf0b860c8a281d0d9033d13e693f8432898305e421b449b88c2314a244c6a50813114422c8932880312a498643e588b20f921f7c4b9227d0f961fa80d70bd245bc3e6875d084a141491a43c788b2114449543838baa150a1b0c4a923f90a7e25484a513cd00163018004817712ac31285e108d635c43e280b9235602ea002c2190436001214ed1191b5a1002144cd6b051109ae06e8e9e84b7186c30e8cec84a70fd406c825b0845092e85a89b0846f1a34615417384864b3a035c2370f42094c36c87e302e601ac125844d04d61c446b886fb253509ae62482d1053e12e4616424b9d62238211bc7a10fc626e44c88b8f12b501ae6a087cd0f9634d4035823705a243d438881170b220f1a11bcba9046e002484e4237881212245d6406b9322226403589b482e71f8c36c82530f4205cc2818ba1134208dc2548c2a846f30ac488845f08a208dc8249038846f092c16885eb0e121f343f7826d04d6439c153864b0ab6161c14e8ef70e323a3c31741738fc61b6412987a107060fbc6a087cd1a6a49e43be8117022a092c3e587070bd60b4413581a71b5233a41f28def02ca12dc34481730956127424d861107e6172c2ea86670a8e137c2708c6082e717ac4888237187a0d848ec84f90af605cc26086ed0dc91a268249039187d0fbe3d082530db21f8c1c18d410f9a412481c8ba2870735043e689b913220b4467485871dee26cc48889730d1a4762129c7a104a61f8c5a4815b07060fbc5d08beb0f061a246b48de3087a26d23c1ca750f220f1a1f7cd410f9a1f2c69a88c10e2243d49188bf084a71e8412987e111e6056c1c18ba1121226841f78689849617ac17a8c271ad244bc6f18a750d121c9c2a6855b07ca10f43c981171a6a130493c878321f2432a4d0ceef187d24264d989b91342117c228824b0bd60bd46138de30d121c9c2a6855b1a6a0a72479c25302b6234e6bd8c468fc3094c7978b4a84a72d240ad85eb07061f846a087cb0e0e2304125826d2462094a460d23117291f868fc8bf88b230b446a087cd1a6a164492187e10302230456d47a182d21e82460c1d507791b660ad8b5716a21b6459547a1969226fc0ad838311a626f417787a111e601ac5f747a1942633e41488dcd0f6a2b04460890903221e8421e93429583092c0358ad90322348a509c90d00d6312a4dfcb49137a2e544708eb111c23f343e58707174a03cc2e049bd82b62fe45d889152466116462948d397421f8c5f5823119f11f8e0ad8c388ee3117c803471185a23f4c8728771096e1c4487a47919ad244dc53a4711822a46a236ccb8f14250f1e91b8c54846f08dc1e389b28a0735344d943c78952129c61e438387062ce41c183c71729) (ReplayFast.packedGroup 6 0x1c0064383a34637441a8400d870644348a540078b0601742f586070f961c1c3718c1911fa0034079824311c2001c462826c8dc7017430387cd0f1e452c0c68a348b671bcc2e8819f086e371486c400d801a306223fc0d71add035606a84a90b66497a23ec8cf24522bf213ac57b1f9a1f2c30e85eb04861e846864039807235b4270861d0bd6090c7ec818716da377c18880af0cca198c371840508fa11fc684901f04e923967f989aa91af32dc914894689d70cc421244c38afa2a62225caf71fe645d497789d11786329c2c0840e889312a444d43ff8c3a235c47f400d801a303a0b3c0f309d6112422583ff07f6059c99684c291af1394943463391f23fcc4d3458b93be3fcc49b435d89ca162c1ae853080d71f2c383806b016a23941218633121a0b346fe480789ca187425a87cd20921f2c15e8fd9250e201c06583fb2636235c09380f31281239663e84b500ba22da066c0cd2271238631187b491af12d43e587670f9a4124224922d1fce040478e48d38272247a403c7cd20921f2c9169286819b03348aa47579146277c4d5873f133118d64908139139517364f78ff3128d001610b800480d718140354081813a0202155c5cd0555049600f81248c67056c62f409ba192005c84486350c66189c312803b007a04ca02ac0550135156e30d8756839700ac0e542d58ab60b52005c0a500151e060b087808db71b6c40341398bd604e21e2c10b0789231e2bf934689c7017430687cb0e0e4bbc2718ace8a13090c383851d01e637f406685c1058e196c44440cd806a1c1c1218ddf0c3a0332271c8cf016a2a94584873f15750cb619684e30a1123061648aba917b034c46a48b78c1a1f34824878f0c3a138483e8d9a915f22bc228845f11cd22be47284591785208e230845512751f8666980f519c11f0e02e870f0b664bea155c5d9055640323ddc331122d1ece5af8c7d01e624723d0c4e11b8e10543344793820a3c9a365c8d308aa116c656465793a2129c65244eb81e643dc6fe41af9396129c645416f88d6102c32b40cd819a1c1c079826f02de06bc365865d09d60ff433446ed922e116463646c78b122dea205c0ff1ab2102c8d9451b8a36271a2a6d1b50a9a1a962538c6e8d1b4cec4e445ff939612a463a454d8c5634822a2c0b90f89150e12186b8888f17a42f58b7488530d0c98244098bc219321f2c5eb0bce2e2218ec23f1d45017618e805d0b0607e21dcc583047616642d0436d8a9a24da132d10b18e1096e3768c70818f179c1b6405d863a0bcc132831d018e096c1dc865b0b2a17fc3dd8543043201742d243b9863a031c12d83f11e3211ac363814508d60ab4858923b077213242168e3484b70c7412d85950cb60fc4398425b863a096c179c58103f1096e12d84a3018e0c74179844d07e2136c0b484b702fe181446b88d11ad21022179c3e502fe0c74063816907e235043e6904905e61a9405a8b5f088e0e0e51a92c715950bce6a087d70e561f2c7e985e5063a0fc412d84a30c9637242c384b70b4a08ac1798217118e151491d838284b70c741f8825b0b2a1cc432d425b863a0fc48a080c7085205a4994817f0c0a096c46b88d10b221026204868c8853096c9948428870712642e583828f07273c2548c788e972fec25489a28e6308642d246ed8952271a223cfcd0fae1cac5bd9277088d1a960bf88c50e62156c35286ed0592287a398c17f1aa2156c46246ed9462156c5ef46dba3ba2602363cd71068f0fc42648f18851f4d5c57d857d196d031e18e80c70bbe16041a38cdd22ee4c2c1948181051e05fc27a91e10b0e083436389c10946129c6378c790c4a2fb4320830517f51b1e2549359138513d65ac84a9131111de52984a912b90a3e66c828f09ea090c96391390e0a407423b84510db61b1c4f14477a60611dc31746db81b21144749857d190113d60bf898916b2036412e92410afa2d82147c17f142a49c4382901d09ea0a3c4b486c78c3a15f434744f5a60629ac30e862e851f0364920857d14b9031e063828f13fe156c576428f863a0a3c2ad86c7258e0fc48248727080613d460046c782fe2d7a147c28f14b229742f584a30c5606443c3923d14a50a3e0bf8a14818f4ca466c860502fe031c147819d0d8e1b6c96381890e0a361431746db8d8e1b6c4b28a850486187481780d311691b6e0bf80c70c0a0a3c363819d256606446c2442982fe475468685eb0852287a063c6c70dda156c36d80c68ddb1bb434792b3203a25947f988b48db7188430e86db04b51bb6310861d04b6411c51646dba08e2f72363c17f142a156c5af442982fe0654974425b8c361874547825a86db17a42f58b76863b10a418e836c859f12ac16746b9895203647e446919bea02ca214c31d0851193631383508aa7160c31382bb0de50c762a9831c85c30b846b845d395aa15f461a4591859a1eca18ec31d1862156c52242ab898e0aac32645559e6a4534735838b1ced0c7618e85538b0245dc2cb874a8a37129c64342a38546127a289c2e50cb50c762ac855f14b10b3e2ea84c7187505fe176817e83370d040cd4283849a36ba13fc5c90bae448c141427d8bce2c820cdc4ed06921bb20bfc17f0b02066c0fcc3f11a75066e0bf858104fa066c11d85a6833705fc0cd827d0b0212c418e8605016602342aa85df11e2144c0cb8fcb0f26)) (q (ReplayFast.packedGroup 6 0x1c30288d1001e00e62f088e106a20bbc3128482801f001c302840911a1003630487cd0c3a13846e387c10652003a003c00716c2001c02e85eb0c0e1f34824800d117200e496388ce8073001c0068901117201742f586070f961c1c3e69049007223bc16481668073001c0068901117200e4453805d0bd6181c3e6904900d640e4497406b85761784003800d120222e401c805d0bd6181c3e587070f9a41240b3816f059a17344a785851fe100e601c923311dd00e602e85eb0c0e1f2c38387cd209200e4161805d0bd6181c3e587070f9a41240b3816f11ae0b342ef85852662253a01cc2c300ba12d49388fd902ce05bc0c080cb058e251c75d8f970692048c0f192ea801b00340038634801b003401c805d0bd6181c3eb872b0f961c1c3e68d352092001c914818f00d611f49638a6a831f49c402e818f02ce4b1c460418f94123ea4516406b80ba17ac30387cd209201ac7ec80cb096a18140c7406b801a01742f586070f9a412400384e3150a4b1c58c400d80ba1814035805d0bd6181c3e690492452001c3028295001a32dc0b78a6a807301742f586070f9a41240038a4100724b1c5674039800e01742f586070f9a4124302826d184600e49148c1084db001c520805d0bd6181c3e68185a09205be0c69270800f001c46a805d04da001c0c2816f142a18343eb872b0faa1ab43e6904904d625bc13ac2f7032f034c0cb825c84db05bc0c2800700ba26145088a9501a6062495f416f830a001c261816e84d71834103c7d70e56100a0b7c20700ba05bc2ef8581081e09ac136860d0fae1cac2018a9b08fe2a4a136ca0f08fe285a135c05d02de177c2c0840f040e285430687d70e561f34824826b2232100c549426b8c1a1f2c3e68181031210a49858aa315262a5c2f384e500c23c8454e832906b21cba103c05d02de18745088a950afa2a540c4805d0c0a183495f870f0f9a032c06b84a320922cf47018b29031f0af4997869082df05bc30687cd0fae1e3c395818f032a452c2018aa0831f286c97789f682df28440b78b42830b09ac02e818f0c1a1f5c39587d50d5a0614003826d0c5a4c344c58a1705ee034c103426d80ba0614003861d09ea1c3a135c007030a12c42f092b900ba262445e8d6f1659081e95f8197838e044a0c7c185000e01744c28cf3142205bc5a185df130a034c25892b916522cfc6eb4185830a0174302806b852a01aa0c2c00700ba28540b78b5e801b160c161800c82df13842bd818d22a1059e2f592710cd606ec97c40cda58e28da007c3f31b89001e066800700ba059c007816f0bd6181c3e987210f9a41243e58605052a49c40c0930b031e4b1c5b781851fe6230a0c2c97f030a25e20c7d04924e206049858581116218747f9818f12ce003427292870d8e0b144b083fb12da0a944b1418589ca065a0b7c00f0b0217ac30387cb0e0e1f4c39087cd2092187412192711fb2060401a930b02de060c103853d09ca06ac943826f0a6a02bc18a8441030a3fcc91489d0840f41242ef84b11a62081c13588e31e26234a135c8a51e262252103c2430bd63fcc10380f324662652103c26d04de0b240d5899a82df41240b7818f111e40e4459418f9fe648a44af416fa092177c2588d3111623fcc4ab873f12c1003e2f586070f961f4c39087cd209205bc007818e8333481c2b688f6831f1c1c7ec86331b76063c1ff88ff0b6e065e0d583590a69063e1218ff301e626b20c2c7ff040d05be4568ff312b1059e1798006819b17ac02e86070f9a41246b18605000e017414a85df0b02103c03582f30166190c98585eb0c0e1f2c38387d30e421f3482480cd02ce4b1c0b788cd15721cfc583416f89ca06ac7898535155a0d645594167800e177c2c0840f0c0a017414a806b26160bcc0598643019a177c2c0840f24662892066c05d0bd6181c3e587070f9a41240668243258e2b1c45f869b159903362f586070f961d9c38387d30e421f34824861d115a207c4108a2113f628fc5198a3924e206140c784e5250e0d641ae83fd02cd01ae2ef8dd506a100e616184b50d2210a419f8343032e0664135400d89621bcc2d980391ba1001e2f5805d0c0e1f348248007001a01ac93485eb0c0e1f348249271019a46847f988cb258e22d2066c5eb0c0e1f3482485e10f961c1c25892b90eae3fcc91988ea80d70174003806b001a033402e85eb0c0e1f348248fd90196090c3e587070c3a497468682650f6609b416382c9177212bc8ed84fe819b181414a8dd51ba60d42035c00d000e01742f586070f961c1c3e69049048609d403592d7160a232c9958dfd0b8209bc1638b1d0356196c58b406b800e003402e82750bd6181c3e690491fb249c469a87cb0c0a0a544148a05116a29c4066850922ea05bc0358a2906b2201a13ac605052a0b0c2c188b707061bcc01cc3b1033d003602e8039001a01742f586070f9a41243c7914b031a09d44598ff312bd00e6003805d0dc617ac30387cd0f1e452c6cd87a909c215ec3e587071a6a412430e8d0d031a49cc5b68275007222cc91883f307f61cfc5368a650ce2289245bc4b50586160c2d9400780ba17ac30387cd2092001c45b88e511f922de02e85eb0c0e1f3482480070f1e452c371818d1fb215b445646e380ba003600684a3116d003602e857b0c3a1c3a003c05d0bd6181c3e6878f2092) (ReplayFast.packedGroup 6 0x3d2a100c4b508521a420f7c5810bbe2d742e790bc818f031c22d8b5905e6080406381ee8403031c22d8201000e13d43f987b90dee4c2c00386df12bd1bde02e930b018e116c5b586070f9a41247f989168dbf08fc0dc86050ded13d602e80c708b6294c27d8ae688b713d4228845b0dfa0bcc5a644f5818e1bf427a930b040206e4003805d0c0a1b7c11f87f30f721cfc37b89548e7f036439f46df818e1bf427a930b00ba4c1c36f473f9bee486c30346df8dbe1f3430385af0bce1ae44c746dfa0921d7436f842112aa4c744b746fda61608040dc800700ba17ac30487cd2092090c8b680d912ba4b1c4ba823f0fe61ee471946f7852632d227dc5eb20964b1a063c4290962001c06382bf0b0a1bdc2e78514818f01d406380070b02177c25886050526067c59b40c7a6160174302829300ea031c83786fd1b1613647cf40c78962001c302829300ea067c6c485810bbe422c02e84fb019a145c0dc80c70196175465a8431089a181c6eb87cd22a6283a37ecec11e963e1473281f1038e22ac23089fc8dc708cc37246d59766405c5da46d183124382363c21d2625031683a87cb1fa617948f980c50bfe1a3497e84988d4b0fd44b04015802a233a1cfcc0317fa2fac47a8359073d1a6e2bf8a988d133dfc55746878b0208321dac3b5260119c69278c9e8cd727342538c8c8cc7198c4e883fb13a5198e1fb83f513b91536465845916090a9615284a709522992114c3cb0451142e1ac850a878f153462240c59a2a46d41e3402b8056031231ace951da518ce7598c96870718141c190a48be317a42f38cd08b9b053409045c19e0e387a03fc07f020a38222d9c4a5095227722c5cbe317d1142e26f85310dfa142a2b8c62521d115562f8864b0f3e1fc22a6c54d0aaa32e22b6cbcd17320b2c1668b2e8aab0cc464a454d866231da140c625050114a622f86ec8a4f187c6a145239e161e4c7444521890e3a02284c76b0fb211f6284847d07360e3c1ca8e6e88172f947d3916b081506ee70781bb1c21142623e850907220e2474345099cea0e5c7d9447d88fa14241c5838d1d11142674183931f8113fe879852889f71604278851888ff11fc72144e389623ffa261cf6f02123c52260ce4706ee3912257c4af0a46149c7ca44af9ed214847ba4427884e391c2908e4c88ff3da41c08f6c88fb3ed47d783991ce1112e22591131c7a07047a1444b9ec23abc79c44418882070478d44419dca041478b44278a46382a209ce491ef20dec7bd440d8aaa2f52205cfa722bd10262218f94821f01840874405942e03cc53143ff8daa074a1fec24b06220ffc16483fd2406129c4e742c9859231ea1ffc4c113910ff66478c2f240632221e3c6a513810eb666a845912910e0e2308455126d0d7663e845912390cfe4ba84a715d50c565db84a713250c462f482390593129c4e142ab8956417426384fb0796103400f812a854b258c252895e852b329c25489de84df101c006831b093d09b66da86a31e8d002e1eb800a83db1d345ac41e3a2322cc20c7c57b16bd059e30487cd0f9e1e3c1d641318b6e109a073c62d0a99033631f863d1cc502be1fd928680d70aac2ed400d880e07b2003c007001a01ac46e845916f101ae0068921000e117c22c800d0bd6113402e86051952102c30487cd20920a447ec81071e450036035800d11a901ae003800d08b22d6a007cd71238a032c19491fa801b17ac02e86090f9a4124006800f0c3a001c30280e70afa1a1c035841b1fb101ae006800700ba003c30280e700d617ac30487cd20924b1c459406b815e177c007800d000e0174035845f08b217ac30487cd1a6a412422540af800e17ac007800d08b2117c57b83c70ae2298a035c00708be003400785eb00ba2b1430487cd2092033200ac57d1185003600a800d0bd6001c02e86090f9a41240358122802b0034003805d002a2472006c00708b2118400680af00ba059c2f586090f9a412430281310d12063c25882bd0d2104c6003800d089a0d0c0988da0815f0034003846108b201742f58bef265e032c8ad400d8962001c2308459001e18740068ad90f0e312a006c05d000e116463e85eb0486003201cc89d08a2227a007c00f000e017401c81e30bd618243e69049048643847ec8181002a3b642c280af2072245a057c89d2292104c90988a4802b17ac30487cd20923f6487080350f961c1c1218ddf0f5218742bd84e11ada371c0c380af24be1a1c3e080cf094e0c443318015080a1b4422a833483c717ac02e86090f9a1e3c258844d048645b406584390652366c48e932f0247246422a8904823f15ec48e4039801e001c02e811f08b2117c2f5803913a1047e003846108b2003c2f5844d00ba18243e69049023e048c0c7cff31369048e2c28d9c823f017425885eb0c121f34824858b1b8e0ca494d84388073090c770400f80ba001c00780390bd618243eb872b0f961c1c3e68d3520920b0c09a824324e23f646ef8181015e24742c2921d11c6017400380390bd618243e690491fb204d412192710f961c1c6ef80af123a177c32640af806a18243e687a90c3a13846b68dc7030e1f040578311023e1f1a01cc05d000e003c01c812282cf0b24632412388be11642f586090fae1cac3e587070f9a412412192711fb2041c13782f70376298a035d29b265d00e62048038801f))) (q (q (ReplayFast.packedGroup 6 0x78417682b505120ac40c889fe856b0a240c682b18c0a0bca144c1e105da07842898605001a07841448a5907ca0ac415a818906ba3a6215ac97d0a9a16f446542b1956e2ccc33684fa8513421411e82930cdd078602e81e084ff1f343e5824b86523c820f0c16903c22984125827f0512078453089cf18f2328406c84e10af60d9a144c1e1001a325a0f0c16921ce1f34824824b057e160c1de87f30f72078414482b10de6002413f84bd144a295c08b895c8563179415882b508be035c3b89235031a289215acbb3171e294a158c89b11c6330448b429b9e7611dc8f9428984960ef43f981e10f72160c15f800d05121bcc004827f097a28a453d811712c90a2612d8ed921de23ac4cc8ff7178d09fe15f8583047e0ef43f986f3043a1ee427f856684970034125827f051218cc0bf92ef1e762832144c27f049600340bf81a313fe4ca479d427f801a325c125800d04fe05a4576860302fe439c3e690490bca186c994876d14b2146c7018791177109fe006824b15da05fc87387cb1fa61f343d4904914b24b5c701824117720ae4222424b80ba092c006828902d209fa13acffd2261092e302824b031a0bca125c24b001a2e343688b1c849705a4125800d034609d2125d0e70f9a4124006824b15d90a2650692ef151109fe87387cd209209d42d888ab12a63fcc4fb424b84963cea13ed1c5068d09d687387cd20922d7c48e826f9fe634e2125c16f0d35080676c81911121069e15c823d05ba0c22066c18d0322281a063c5df0c4a101c8e287c90335031631284071e8d0036985800d05da031a00ac24d05120ac2006c00d0c0a16040fc80b2801b031c176800d018a10a4091400d801a03142148581002a031c12f805d0c0a069c1008519019a173c3794201a52e181c3e987210e3e1f34824832919422f046428c9d139e30e488c911d09ca0e741ac80d30a6a2aa439741a7818a12c4006805d252e181c3e987210852160400a80c70bbe181431392b90de64b8c06681a7232e32841fe8d0c834f03141a484b1042234fc85e400d834e173c0628581002a031c302800d0de6033614b80cc834f1604006851881eb12b4108400d818a03d494b85df09624ae406283410652017430387d70e561f2c3b38fd30fa61c8438f8429002a003412581a7040209bc2c4920325aa30ba137cbbb07de32220d3c1a7186908062b58bb4801b12c430387d30e421c7c00681150402092c67f8bb51776480c5d0424b873e28d2100c6070fae1cac3ea86ad0f9a41241008cff145a267413a88ee840324045cf8c29135d03d6063801500ba031421490bd0b9218142588201235635ac07a4201a52e181c3e587670fa61c84100824b23e508062e98201034d092e1fe81a704950846094826e840315f4574920315dd069e64c8c8b199e320207ac2971a15039e073845908aa2452073c49b127d035615580e6818b031c1769297018a161400a80c700ba177c06a86090fae1cac0d380f50912240c2b588ae81eb4a5c304824d05764ae414084a301e9069e06a8451252e017400a86090fae1cac0d38bfd115e15ac24441a7a60a03142c282bb04761a4206ac0c5252e161400a8201057603540d38c6f04222ecc08b89c0834f017430280e70c0e1f343ae81a71a0a0ca428c84dd0c0e1f2c39f86631e7d035606a93048423340c5d98cff18f1035606282010576017400a80d504221d2c3c18cf91765084619480c504020aec94b805d0c0e1f343ae80151a061b5467c8c7881ab4a5c06a874b0bfe1a343c184a90b123cac4c940d58652181c3e6875d1a6a108480b8d0307e616ec06a821101f60454878420184024c12108cebd13c908060628cfd042103d66378c7901ea31b20d3d195202e1cfc4ee40d58e7e2652062c5290b020054063805d0bbe181413e80d50c56128c2ff868d01ce183414082ab0f9a1f4c3e582c50f061ea43908fd3049a1624366925b237a1dcc0d383bb096e0b1c062849d0b960a2206ac05d04fa031c8f9870f0402183430e82ab0f9a27cc66180d5129d09f63169303056a1cfc44d42018f861c3c30f861d13d64bea00ac015060200540638581217a175c2e492ad21350056343801483cb0b846b891c506361b9200ac123002904ce25a801701be04ca00ac23d002903ee9248e34802b4c2c00a404f843a33d496640158c0a013c100804f002a161415f82130bbe138c2e78cfd01f5005606382ed009e16048c7827d0bbe12c4845929700ba181c00a87cd0fa6412439081e4819b145c13f80cc84fb16042ef84b121160b8426789a483df177c6bf8514802b00542f2827c802b2f9c19f876d12ea1a24614801483cb07bc94b8be70eda0c541fe81e483df1a242be81e59c062972071d0330115013e0f7858101c6177c28c85cf009e0afc1058fff0442135c2d1404f81c6177c06385190b9213c414d81e501ca013c00b809300de0bb416b404f81c6039428c84ef09e2024403a804f00450a6e14d84f481c7038c0f7c2c103dd038e2c086df018e0bb483780e3202a4bfc06380730b02177c16b81e509eb13d484542d785e21814239805d1d6a22447768e1d1dba3bac05181c705ae43bc5064123824611847ee45298dda14a422889188def034c49246df857e1a4667e821289eb467c93042018582080222dcbc501ae23a2063c0c703de0b0400342f38526) (ReplayFast.packedGroup 6 0x174e1ec821b1ee9173e83c8eb68b873d3c04140c1818203f22decf4f201d16ae1f58f6a8b2f19dc2b3458da2463c52015ce43196a00ac79b45679502275a2a6c10b1dc514d67b68f6906fe3dca295ce430a4b3da41c38f728a474644794451b8e4a07ac28cc2211eb5145e7948d6b1e29144e0c48b228a170a6c284c17f25dd120e2fd847288fb257c06988b28813120c32041318e6604c20a5c14b231508367d084091e49013606b8ea91b1d002e026850b09b612cc0058f0d041a039423e420d801618141068f0d046111f602e8f0a809b136c10684b30016019c0d88f0d08fa0134284447d841a136c259800b00ce06c423e450b9e1a136c259820d078f424c4d980d3120d002e2898f0d09b612cc4548f0d18ee083461b84db0956323400583c70eca380422e8922878f06048b9400b8a16144c64a8f0d041a142c28983c70696136c2598f0d01ca22a403a8ed71e023bf477f8e17031a064c005451389b618ec2d390231fea17f4292450b89b618ec6be820d26164c140398fe70ed630da106c21b09b618ec1064507a71a047203fc5831f49000603f80010c69140e00c89f889ff3d347c381f11d8513ee9538a8703122c6a27ac01b00e242fc04586451ab513c668f8abe89df18bc7e3876c896b37f461644379bfa1c2c39482f4885741243ae842a87cb12a41f2442d8afa2ad2215c2590b763f7a0ecc57d03b214ac88e43df8f9a06047024015849a1b1c00a42eb82ce1fd20d1c17f03450b3e02e91ee83870a342fe8296836f06dc1678e7b0386391a167c1cd03823df20dbcf891caa07147af417598c631ac2c48c668293443499f81891595037e9258afa81bb0174044c4dd0c0613dc06f82c3029202240f0823f009a16343da90790909022606f80dd0c0a0a5c1618583096a17841a892b9050217440cf808920e601ba0a4c0df0586160c06e84b50bc233c421b40df89ee4ca49778f3b13fd037606f84dd0bc213dc30280dd085a05d414b859705d61f240d0924909ba14747a581b702920b3a0dbcfa31f320f7c7c091b702e24bbc85641758b2e05d206ec4dd096a13dc30280dd086217440db81e10f6a06720dbc4b5086217442f08297036e0cfa06ec0df09ba165c30284f7085605d414b82eb01ba17841368241089a032c826860c85d70bac281417582ea078226ec29b000d12f60c68eac893b1b9c729449b83221fb2244c46f0ea635d2227c6cb089d11be1e9852c88bf1a7439d844307c239648c443b5840a0ed222ac10b1a52042476444498b364a92222ce37086a1114083810b1c4a070c7114445888239240e18e56886b148c083810b1c5110ce10e8217041109461288a3c8853471c21a44218446089472843fd8bfa185219fc5cb067d0fbe7b483e11ee10e7e0bf878a86c33bd477883751de50aae57f80d91305094651b83311465093e2ec824f04a213e421982ab01c100060008e9503e23ba21a4c191031a22aa19fc5d50bb23522188c54f0a1504ce1a5840c8113022409942cf843e4a42155c5c3232500860109204853705a4035427d89ee092e0ce81e0835f11ac13e41779b4e34643c641759dee06720b9c5eb02e6019a035c05d00ce060425d857b21c22d82033c067001a05dc12d851b0c4a0e7c0358067001a05dc12d851b073e05fc0f08c010c0a179487387cb15923f4c5dc8175192505de0d7800d00ce05dc1768c96835f00340338187938e2d7c63e8349123905de0f0800d00ce30044e3817716be05fc8f990e715922ee463e836118e21784258824a82ef4abc48e4175a086351c81a8c91058e180c14b817680d7325c300806a82cf1cac2b540d589564ae2033c0d5096217841cf817f03c200340ba81af0c4e092c97780670c0201ac98f816725720cfa033cf3b02fe4bbc1268c09139e2bd464289250bd23f4422c81870f9a1f543eb82490f1e1af4356872b00cd092e95c9328835f05d406a84b1073e05fc14d82ab0c4618040358bd702ce0b3c18881af0c12129c3e6824b0f950aae0bf89cf178209145c88186853715ec4e58ca1177a188c300806b124234cc15b41678e1e059c8688340830f1bdc8b6417581aa12c42f0839f02fe078400690e70fae1cac155817525de154c14d40678976061c0c992ef01a642ac08882f702260b1c05190d7022a04ec03b82670d0619dc32f832d00cd0a6e0bf91f3264227fa0bad1f321ce1f5c39587cd0f96179412584a7053615ac5de8175176d092e4e5824b13250aae2bd9329180a4ae42b58bbc85372e5c87780d311e903561cf860505360aac06a878285570a6c1cf817f0c0a0fbc4e789cb055618742bd8d2087df0fbc79d834101b2294a1f7c57b18ea0d84640429b873e05fc1f7862d05350fbe87387cd0eba41248f9857b18ea272c1f2c0d904ba141c6ab4315831607da13fc2391b8d06be0bf82ab047206bc3048dc709c209fa0bac6e302e901ae2f0806a859f178418a806b880e0b3c035439f83c2001a0b3c1670b5616a46f8439d8892245a1a7c7bb12090d2622c8138868f03641a0d1570b5216d48b641e98caa07a48534309886613e490f843085e7035c81f42e18aa21be216ec46f20a906d612881b485af0b0c1a742b5894e1dd20bac4ad02e9094e2548252851304d469e41cb8726072a0f0c05d02d20782125c4e10496371a0f0c1e105120ac62cc8ef68513)) (q (ReplayFast.packedGroup 6 0xdd405440e18762009a05ec07700063b8c00980ab02ca2872019c0031dc604dc05686730cea05348698033023902e60018ee31e5204dc721809d015a004c7b3894b078a3db47b7856520d2288c3398675029a434c019811d08ea0f32019c0031dc604dc0af8f65043e086401940b7a3b6023204ac31b00820ebc8c3409388ea0f22038c9b726461f1a021c3ab00e90016002817f01c100b667390c508dd000e2c680711ece02547b78003002602dc05c8f29017a42c4721802d00863db410186730d3a390411a4043a162390c05b80931ed201c47b38d951b32010c1ec853b1ee902f60388f67012a3dbc1c78f72816f01c47b380951ede02dc1b9839103d502de00180b71ee213447b690b11c8604140fe40b7816e3ca404a8f6f002610f472086a71ff61b8433c846308220464001801314464d0475b40b780e202540018971238a0392049c0711ece02547b7800300260ddc0498411096210c405e80b71e2a10fc90b876f0e761a7422f917901ee3dc42918f6a816f024c2588071012a10c405e80fc8127024c7b6835322463c5405b84d107dd02de00180951ede01c47b38377002610fc3f287411ff61ac407b84671e52019c05c91b8812701c47b383d500860462038c0931eda01c47b480951ede3f947218385012a024c7b68fe51c86000c67e8eb700e23da40258f6f0026288c33986790d3a1ac408d841101d202dc05c8f151e5210fc07b411b812a3dbc00992170b19024e0388093023602541f390b1076e0d3208dc0031abd024e2088f69012a3dbc1be83d50026054c61684630c2e0d0c3b78f730e76024c1b240718096046c72183a500e1046e08d91611ed9046e0aa8eb7020b004c04a8f6f072e288c33e86dd013a0fa41ec8f750a36174c7ae4095828a046c04a87df1ecd025604a811b028a42c4721804307a604120aac0030fd105168588e431ed213647b6847f07aa010c7b380a50006004c67e8eb71062288a08dc00308d60392021c01319ce431429640039b3236540018eb700863fa2040d3551c8500ce7ad80811eb9000e85880031ece04d40a28f290b1a004c0ae802709a213647b88f6f1c821a7c8488f0908ea121c1e48f6a804f390c7b68f73004e004c1cc82048007000c04e8118800704d40198f6f02360ecc00190d91eda3da41b983d50b79046e09a80131c86252c04a403380661632058c497079900ce143843f087a3da47b881451e5202c40ae8169006612cc09a80131b2a365c04186830cfe42bc0a68681023a046c23a900b099205547b5931711ea12042bc8d1a86db0fc43084287806604d4143868501050a1e0098ffb01ee0514794423589a23dc2102ca23013a250a101ce43002601a45118cdb1c72347475b41fd8fd23ada0f5d0d91c8506d68f6813a82af0f5c4404153887e163208cd0b11c8504163088f6a81d74c4423240e199b622ea060c1191445024e1b6893c8027024c72181eb0026025626c8f6c8127004c7b68bd900263db4047c4d11ee23dbc7f28f6700ea0ea47b98f69136e1cf435790b11fd63b8c68b8f368057039407080bd0861004e009802b008f41e4721402b8056011c00984d51ede1fa42a6402b808e004c3dc8e430126011c0b5808f012a0bc46cc8d9500261ee40608f6903ce466c10282031eba32d411a802a811f011c00987b91c86023c049d06b01263b8c00b81050bad023e6cc8d950026011c3dc8e43014a0bc40608f6907aa015c102919b1e6e07f41018f5d196a41c47ad40478026054c77181b51c86042c7b780a5028e3ca40ab815901823da41ea80571b2a36642678f710c8205840758f67008e1e9459a808f005607f433b823da6e23d6a075c013028e3ca40a98ee3036a390c0858f6f099e3dc401480c107ce11fc7b4823d050e03ac7b542879b32004c0ac8d9502ae19040da8e43014a054c77181471e5202b409a80c11ed20f5402b8d11076a3d6c65a8bc90acd08f605283d50f7d06d683c80128183004c83c801301820a1c77140c19c86041478a80fd003e0dc472181051e2a040406080fd1b2a366419f83e7036a14dc39840eb890e1222009c5191e2a08f40098f671d6e03ac7b784c3020e390c77190d91ee60dcc1d283e30acf08647b243e39ed210fc02980a100ee058c10d8f75095e4d8486183e281d7004c7b3823d0a323c540298eb701420ec472181051dc608647b280eb02d6409409a84cf1e523dc405883d7179210be10a8f5a81d7004c7b385191e2a0ec472181051dc610bc025816901d5146611e81a50a320f9c23f91231dc63adc6b58f29026e174c01780a88a33448c77180131ece36f41d183a51ede042c721423d847a3dca19dc6f5033908f60098f6726d2390c7ae8eb7170608f41cc85670cfa1b7419d84cf1ee20f5c9b1433b9fea0174527423d86e63d740098f671d6e390c5c180270b5a08f433e84cf07461b741f79362847b390c0f5cf6f0986042c8918ee2815302842e1401380260dcc1c680751c85004e75b80130ba6028405481350b7902a611e816a8027004c7218f5d1d6e02a4341875504ce2e1c0f585191ee902a67ae85971c85004e75b803300da00fc01e8f371dc63dcc282807501523d747a08d7900621a0c00990a0815300cc2e980a90c023da439a83ab067610747b7460181424672054c3530152086c25745d781fa3c522eac6a90225) (ReplayFast.packedGroup 6 0xb2017cdbd0021005e0089355005e3dbc00b8f6d000a3dac0018ee300263d9c01b830f0712107419a87370d623dcc02e8468805f010c008401797b2023a008c0031dc6004c00b802f002200cc7f28f6717b23dbc6a2841d124d00ce721852500063b8c014802f002e00147b58f690626015c03e80131b2a36640609179012e3adc3a281470cfa3ca40348ebf015a028c32e8f5d03061eb479b80451669004629a802f026a004475b8f6d006602940234033800a3dac00b8f6922f21d1433e802f026a004475b80031dc6004c75f8046805f00bc7b680171ed200147b580330f723adc0508ee725d900ce0178f6d000a3dac7b483db1c8611fc029402f805e040426c802f1b2a366401c4017802e00cc0178d951b32040401cc33f0071014e0018ee3002600a405288768073000c8d98f6f000a3b8c009816b020235ac93090411e5238d445480390552045c4574017806600bc0028f6b00063b8c00980fd1ad6005c06184cf1e523dc425084d900da121c23f890b114211ac1444033805e00147b580031dc6004c09a80531c8600a403880331ad63ca426784d91ee23db423f8161090e02941e740719ede00bc0018d951b3201c4080833f07fa280411840719ed23dbc21d8f7100a613441db4053834a00be7b48f1500e2014c0018ee31e2a02ac0028f6b1ed20c4c1ed805700fa024c8bc80810d3e1b248698a4d078611d404a8f71090e3ca404c8135028e3adc0178083013e021c32e8f5d03ae10ba04cc3730ac204b204acf69000a3dac78a809322f213442678f6d06fa3dba040c0051ed63da478a809322f20dcc18983db00a6000c77180ab00ae01f400992e11eca06c479b803501020f0c3a7865f02e2087c7ad4081844e0014040409380063b8c0028f6b06260f6c009873d0e821b247fd83c325c23d941138081843e419a029cf151ed200147b580031dc6004c7218029010214ac029917881033c547b48071888610fc7b884cf1edd009e67380a5004d014e3a087451ff619f46ee9030808313647b7403b966a1eb2013c67d0dba0faa002c02709b2004c7b6804100763da43cc8f73000a3c549248f671c86339c33b8f6d1c86029402880531eca058c58f85d3042a08f2029c2270e6100160809053000900ee00992491ece01047218ce70cee0294028802700a63c546b58f2900f201c40b0803a80e30f548634053804e00cc00992491ece01047218ce70ce61a748c4803a8067000c0198ee28083173c001802724923b8c0208f29026e00445ec80b8808349247b3802700063b8c0098d6b1e2a02ac2678f710082014c7b483ef2312110c35387450fca0de47b940538aca009a020c0271ad63c542678f7102ca000c77180ab00a601dc9248f67006e004c7b68011014204d402083d71ed218441b983ab20da080a020c37507aa462422186a70e8a1f9201dc4cf1ee100ce05580ad0a2d009e00180331d6e010401d807101023d9c1d280268103024c09a8071063e020479480991ee205840018ee3015a3dbc00987c70d2a0534283409380663adc3dc804080e300cc75b80410076023404c8f711ede3da421d83ef00063b8c0408f29015a004c09a80711ece024c3c0404181323dc40198eb71ede0eec6ca8d991c86010404a80a31eda3d7491d87e71ed20e142ce843b00063b8c0098cfd00ce3d9c20e80eb136d02668ed92491ece0c940018ee301023ca405680331d6e3dbc0098d951b32023409a87c70d2a05340ac83cd024a46ac23a811d02ba057c78a8f6504f603fa04ace43014a0102040c0331d6e020409a80b68103020424980031ae236640198eb71ede3b8c04a808d012233f43d380171ece019c095841d13b60aec99240958066051c75b408181623dc47b780031dc6004c1e4900b07a23d9c7b4830b083a0ddc29c40339ede000c7718013012a390c04e80991ed20e1451180811e5204dc1e2803301263d9a040c095077602047b884d1077602540408f711c863dbc04c8f69070a02747b68011026a441c05f4099877602540408f711c860c7c07780c8812b025418f8fe3012a3dbc0018ee31eda004409a81371e5202a478a8099216e3dc204cc0a107ae10f405e409580ea3da47b780031dc6004c1b980db012a3d9c7b9841d01323c542688f71087626dc39e874120fe1ac48b484651e5205fc67b40999ed20c340018ee3083a015c0178077002602ac21f80e121aa0d8c04c84af20621f6c110869f0d4e091c7ad86af0dc205c419c854108c9038620e847a81b73da40018ee31eda00440508135026e3ca405480bf9e2a004c05f8f71092e2f848c840bf87aa117c3a840a9a20e02fc8cf84da8103390c04e80419ede3dac0018ee31c8600a4009804102ae3db2020ce4324923dbc0018ee30052004c7b3839100ca19cc39d89b706da3da2013c31b2302402a008cf6d0142000c771802f0026009c7b780411ece0e2420e900f0be61a0c00880da8083009c7b78f6d00063b8c01780411ed60f4c05483951ee501060708319004e3dbc7b680031dc600bc00980811ee20f5c4408e43201601041d29180810303840778319010203260098a232016032423a80331e51038601380031dc600bc7b68f6907aa3dbc009888126d2390a013c0271eda02840018ee3005e03847b483ab0c223dac1e983ed010503867b680031dc600bc1ea80e11ece)))) (q (q (q (ReplayFast.packedGroup 6 0x9e6ed85f0801f008c005800e8047008c01384591241009e64080238af614a4006844d00ba3fe419480c51d41003e6698459128d0036294800d00061134007805d1ae2101c8e280cb01f6049c01180270c121f3482480830016027c22c911d11c5027e8778bce81070eb41a180e6804f11342f2929716fa031c1d64023889a00348e283291ae2032c316805d09ba426401191fb001e00342038625089a208c66b8c2d0cce020a011c4590bd242e4471400d801a1374011844d001e18b404f84591902138407183292132009c63f85e51bb63212071cd4501960d9c52a409f80ba248448c84e10bd2371c1948d4501960d9c458400d8246008c22684a300ba0d740068d610302032c870825d0e0a1f5c87386090bd2179c5ad8c851bb631fa011c02300160992011c023162a332c2288cb2804701743768419094a09fa007c00f00460b22025c5b30cad008e00784591136129c48d400f8046003c4118c34801f008c316804b09c2003c04082ce801f000c226805d0c0a003c227404b8046002c1c1402380061894251844d00ba008c2f480e30bc235c420391c503ca032c0258329067a0d0c033821102f2172404f80e9004e019c0c090e116be3ee404840e980ce060402e8c930c5a12ea04fc62d192e01ac013809f213233ba071c0e30016096a071c00301c5008e001844d0046002c14a80e38c5a019c2ff87830302138416740238c4a17846b88407238a07940258329067a0d0c03380f5004605e40bd85e318fa18b40358027013e426466b40e181c6115407081071c41038e70981bb038e070476840e188aa440a026c3310099036e31787b70e0a4c52064c2430f463f62041c4b10bc2180c04140c581960d02061c05d0c11030626f816f031a154480140ab8156230a05fc4f7031a06747ab40ab8bba13dc05f84b108da4ae4055835105ae1744218929d00e622c4010818d0a3d02ae25884f708da02aa05fc5dd017e0d4427b89050f760d2c03a8568817f22c427b8905017e0d2c3dd85830bba06342ae80c100ea15a47a98f8f004207fc0e1902309a60da420640c1920a157427b80bf06961eec2c185a71f1e070c70640bf920a22c42ae85dd0b060afc14091b10f76245c44d80d9017b063412e826902621c0a05ccfe10f3a18bc11581810e32370c10540b781ae11f2059c0d3138102c623685d10c4a36841e490dc815b002c055c3090b96494a054d2810afe126a052ccfb0865028e2f084e2814318743d0409f8bc2031204ec2710d8d026617780978c4a13d41734095801630c2049c00b02b502460bf90e6811f46fc09640878bca05fc56486088107093c2ed40818302019a038c18d045a16c41ff40699b2611b42a240039bca000a032d1e90849000e00184c70fb9000e26383271f5a001c26384ab193601a4038904f00ca172c24c879904460a448c2800280e3089c03440659f5a001c26384ab0c4a413c2e585bf093240343cc8cf7043e0864148816b00ca0d4410686d3161501a62638d2e80cb051c0b54053a3ce070c30b404985760a0a015c34309624cbc23580490055011e0b3862e808b2bfc1558d76808703646bb4041878e14f41ac92d080731394216400b8b0201042c0800b09a234ea005c581001648840218039044e160400592210086418c01c40438b02177c7f68045044e076c2d0400b8016167a01cc0470b0218fc26d83f1007206c40218169060a06b42d0822519b6340408188b1227606ca021c5df256e022c021835102d5010e029863f09b60fc416280431a5e02ca029c5810bbe103c0b54047a2fa010e2c085df2282136426b8ff52046171c7de81c28073160401c8d7d0083136469d403b8bda43ea01cc043007201042c083f10b36134428a85c90ca200ea021d28d0436010201cc0410b020c0418280450b3e00e40f740418082011c0068042808f16042ef82ff06060a0402285a30072038c6c440458bbe160414084d70811010e343804102d201d49858c9b0b02177c02180450b46134426b908b033e404417d8091231e011c0978cb5043a014c2c581751c562544030894c80a73e1c7a681c71ccd011e5468a911416162427f4045a61601043438075193605a42c38221044a069c1de8cb5151a25ac45d8a0b145e139406981d88087166431185810bbe168c0f484d705f501062c085a10b321a1c01dc0b302d500e626a84cb001500de578858915dd00ce55e8b2705962b42017c19513ee064450d402da51e2a240c48b1c805313ec6c1401186920042013c05d1b8d005e2fd825480270b2c1cf40119196062445a40058966019a001c013002e390c016837300063b8c0148011004e3d9c1d08f6d014a019433e86dd000a16aa013c0271ede00b41b980031dc6005c7218029000a3dac0098d951b320c3c20e8f7303963cdc0178675144601a41018eb719b6011401d402f80063b8c0138f6f083a005c72180051ed60c3c016802906e643fa013c02d06e6005c7218011000a3dac00983a707463db40138f66805b00b47b6802f006608d2017c02d1eda00bc7b380171c860e44020403380220da400d80031dc6005c7218029002636546cc803314463adc6dc87ad040500ce61680051ed60f740178f67061e000c77180171c8600a400986730cea1cb43578337078213dc25c815b122900b60028f6b005e3d9c00b8e430026) (ReplayFast.packedGroup 6 0x2b400580a4815b01e403e887f1ace21e2052c07900fa01ec6b6920110fa218c68385fb0159023601f8867008201e403e807700f61dfc361800b10ca35b4900887d10c6129c2fd814124a63b62045c04101161dec39188171ada002c40a408b807e0104409807900fa359c408403f8006023401f808b10ad0236020803f011a000c40d408d90ce02346c980cb1ab90236001803f00f201dc43a84f11aa500fe01f807900f6022c046885310b60a84389901d00162214899882a811b023404580a39aa62122046c08b014601f403d87150e2e1c8c3608d6d2402218c04688670bf601e403b8abf014a02b6929886e814b01e403d85850149028e020807900fa01ec40488170146160c38a87231ada480440a8863014b45240c08d128147010401f807900f62024150880a8117219c2ee80d48083010443340158bfa0052034cd0710dd010625980691b0201f403b86250a96022c0208d2c8117425c2a5406980ee01ec034854b222a1faa034c83503f2028c0458068811b002c428408b857a022c15e80a5011a02c405680af109a115c42340b180f201f441c88331aa6357438b80cb0e72364c8d9883b0b96349c6b384b7234a210a057c0ad0c320af4423884d00f201dc431836f06b23b140a88f30815b01e403d8d13032206240058828814711b403482bd0145022e05280d71aba20cc005808a814b01dc03d87f90ff6354c38a83bf11da002c40140a3811a1ff406b8d5d1091023603c807b106e212c68981891049022e03b807b01ae1bac6ae885080d320d460d404197c2416201fc03f000211b4020885c8033201400c880280830004226804102d22032020c4a900821afc80e875f01b2478a020c07900ee2afa01fc03f106a222c6b687b10f5e1c6403488411aa6010442a88730c4e028a034cd6d0f621bbc2bd882d00ee01ec18a404182d2206403c80770d822afa01fc00b110d006603b807b1ada1b9c47640118a161424003400fa5260682000c169000212c404580ac800305a482081010c32022c1b780e5011601a40079041000214f4346891f003201d4008401998823eec5a9401180c2115c70e4001811601a400790410002241401f835925fe23540dc86f080033fd4045807501ca01a48208307000233ec02040019fea03940458075060e0064034800f2082038410e80a500022244763800b002100fe04580750816241200ccff500ea039403490410f4e33f4046801903720384482803f03562352053c1bf2031022e00580c51fea0c1c17f850100d217743cc808b04f2029c00d802100da38ca053c50106e100460ca80af002203cc053843b1d9900460c691a1002206546fc80de808306dc71b8445008102be0c4818d0b1e0042034c00f016222c40348457148a198416e816901d60324057800f116201a422b831d148902be458826f0df6296c52c84df14ae187c05740c98162003c458806908ae29140b491c51ae20cf406440699162003c82080690d2e2852075d0411429032625687c5080e471407a822880d305a405884b10192258c03484070545032606480cb02d241044aa88b1001e0fec74e84b709720c9c4b640c99fae02c6007904102d202c406488b108ee37ec3b28705016e3f6450a40c99162257c202836b142d02c6458800f08a6294a053c19d1d9e3b74079802e812f09d4939400f801e2952013cffd228d003e30c80f720823fd40b4800b01d62d6c0d58027237e03fc67d8789014e003c0588307012d003e053800b01d606740b487890192003c44f80d90e8e249c1a28428814f03dc8208169001603ac0c08b5b0356009c8df80ff033a33ec3c4922b1c223b94764870102121c8449b80a705c1009e013819c81ef002c075819d004e3fd40b4800b01d61e2449c89e101a6410467d83071c6d03be2a8869281d703bc8588ff5208205a40778503037203aa077c1690016246463f8c7d138615440c680d31dbd03260b4904101de03240dc40ef82d21e9c07740e1860e0382077cff520f203ae1838e3281d30634073c18915d9032600c808c812f042c220401d9126034c06b898a801f0dbc8208ff5001e236463f85f50356007406480e7185a025c03a803e81cf0b1c46c8421043a05f449f8e9705a2238a04bc00f2082236400e8fd90e021c6c63f83291bb2002c49b401d82d2003c44f80cb01b23f5c493400f985a31fc2ab8169208201840078097035601d40659041016206e400e80ff086902c672481070202388a04bc0d31319003e03a8c2d00c231fc0b48ff52082003c0728e1d08ba2d9c2fa81ab05fe03247088421043a05f449a8e9705a22f0a007cc2d18fe155c820800f012e2a740c4825d00161c048ff8b74812f12c48208b7901620974380871b2296025a058c4b12082063404bcb7501624042007cff5096231fc17f800f012e020a007c243185a155c03081ab229e002c00740e380e6436421c40e181c2112a007c18d001d031e83c8feb042503161f882ac813f002c1a54083857e4c9201fc41309820e441c28f76804f41e401f87468047002c329400f83122c12006c00b004e003c011800d00ba0eb404191f2804f008c007800b01061874006805d004e02042774083823e116463e40278106002c311800f0c3a008c294800d00ba05a496080070af2009c3b640838016003c30e8023001a017492e876d088e)) (q (ReplayFast.packedGroup 6 0x4ae456a40838106023c0058c31148a470c3cb87050316079c25180631c0609740ce809516561d0c5ca828b1b0e1f441608da2812b002c61891c30f2e1cac2518063011e17142018bea8107291404a862d0181018e31e863b0c62023c08c84f70fc6018c5f5811d011e2b540c88c350af217744888c0b1742020c2c48c330c3211342b989b1022e499c08dc0d31209020e31e8c35023a2b540c88c0b17422fb45a4824d148a08b404185af21f60b1c15781d5093a231a041c22d0c7a15e47878257058e1c040fa82ae80c730d408d863b0c62023c08f800b010630c425e8905048a446483286fb0e261c1c5a4815b0246018c3f14123848a2b9416884b4823f023c000844d0c7618c42ee800b010630c425e8ba10ae6045c482808f08da30b41e3825d0e061ccc6fd8c2a823b18f404786310c764c9208dd045011d046696d8c30822f023c2368236811f30dc0058c31011e1372082c00d0169028612280a0811f023c48240438952010a081c5c1041e386205fc4e909ce1ad405f40ff85da03ec00340fda06e18a406040fb80160ac412540f7831e2e2a020c427008103d681e828c80ab05fc02a40eb89461f4446f408d83220232070c7cd00d2137206ac1b11ea9013e301926105b636ac97a804e81930674033405589de16a42da90e28013002402a40c580121972061c0090add02fe00486648163002432f408f8c9e05fc04787cd00d1023e3c79049229644642d88549175a2b8406b86270576158c621408d8afe164a01fc4f70c8600fc1b9808d011e067405892a1017d02c632d9053016209cc9a740bf817e29f404680bf1406190c01f80c309be03541768a18817f0314321808d007e030c070844906e6032405f40e18c8600fc1b9836e818b17e4811844d0c8600fc075854f01c2023c04692a1018a1e5c382911901ea2e6c05a825d1352034c47d40f5811a4a84321803f01d6153c07084f7033a3d141b9836f1eae0d64537822d160503ae07080eb011e023427b8c1f161e06440ce8a7d045a3d12075c643007e030c070c5f92046421c2ca84cd0b4903562bf8191200649c2064cf5900ea0e0471f40c5a296338c58891c314fd023e00084cf011d030e2ae854f14f902c62fc85950a8d023682b808d05da0a32046c643011a09dc26891e4811b000464785dd0c460be417e808d0b0639f2046cc8f00020a2c16f803f2542023405890870b2a133481440b1856e4cd4644408d8f2e1c1404640af800236fa056c45d0099029623680008147097431687010e36244a01fcc8f007e002c0ad91f51919023e17291e4807f023c0b48067007e0bb414d403f830200fc0058bd313ce331c12280a3195e114412940a38016188c2f084b1067500fe005805d007e0a6c8708b7e8123002c643408f85da001a046d27103c5022e02e86090f9a412488c8bb680fb023c930407ba4a6070c34540798356155c0c2818d03a101de06b842a8083392c73d852f1d1900fe17182211b550086005867080331b8c072400990ca002400c805d004235b2004c00900162212004c01900ba0024010c7ab0f9e0102004c021007e218c430801900120bc400384ed113100fe03e807b240221a2010c00b0042218c04687cd0f5234d400c800905e2001c03e807b110a02c427282e906b615da010c08d0f9a34d400c800905e2001c32d82e919ba02c2004c0190012002c02e803f0042488c422403f8032017403c800910b20a6c01f809100ee223203cc00b0032216403c829b108a17ac00480c280f301e401040778e9201da010c019001202440bf800b10b200844444079831a0064004809105da20ba03bc2a710c501a60bf804080431d24006908310c5002642c87cd00160084374807700f601a40048079107a4ca404581f680f31ea4374807700f635b406240698f521af44308d6d00d234d4051406980320a6c03c807725ea205c55f887080431f3481d801900f201f405780a5015a008414d806910f9008603e80771b5649840fd819d237e00841e58d2b029604b2052c7cd0032218414d801900ba02bc3d48d351ada02942d8862724c220fc8df87b5025902c66a98850815b40ec69a807900fa02c46a980ac818b23b441f40b19a6a354c42540af83c20062056cd07109d02966a98852811b006402e8041801a183201fd14b1b2235b200cc019007e1fe400c803f001620f4020807900ee034c09d86bf203a207412e4019801600640c8808b831220a200cc04100f201dc005801901a606d2020c041007e002c36d403f807e0104046808b014a204c252880e814b129c254886c8117219c04585f9011a128c8d284b7007e177402080a525722024253884e814b219c020807900fa354c6ae871701961ce438e83f3092202b4409408d90ce022c2fc803f0bba010403c807d106a02342588d31234a12dc052877f091a204c4278d5d015b034c40040a5906a023443385dd096234c402086c30e32354c03c8077027e2022046c07900fa029435d902721ca0234433808b0bf200fc0208d53109e0aec15940a5807e010403c8077014a204c55f886c814b010403c8077027e203c3fb80d70ef2114c408408d9a0e123c1fd886a8117022c020881b007e220c03c807d00ee21ec1fd82b48117022c01f807d00f602343d78739015a002c05284a70aea2182052c03f10bd0236433803f011a) (ReplayFast.packedGroup 6 0x11c400080f48097186c2c8403f812200a403e8053032200fc48d805f0056012c2808619004611340568573178a302c659404b80fa017c02981910afe00fc48d8081009611c401180ad266a32c2025c91b007e014c2bf819100be01f4040861b0096022c382862f011e02b4011903d03d9023e65891c314c9022e02f825d01ae446c5b4408180561e343cb8fd30e1a1c1488c825704ba090406b845b19620af46d78cb280fb017c02981910afe00fc025828500be11b430c802b015e2e042e584df0e3a4304065832926660972025c04b24e5014e0298b03007e014c03e8a9f059a090c21b891a80fb002c029891b00be17f458691e7033a008c50180612542017c4648075009a38f42368af880a7017c01584b300160bc4161809100a6008c03a932500f612141a5855d0ad20cc4532405380be40f403e82f100a6017a03ec02900be00ac16184b3007e190c17893252572026201fc05f191e00fc048405f80be323c07f8c8c80bf016c6468007191a017c0d18c8d00be05fc02d800b183a00341358a7a80bf017c646817f15ae01f202fcbb700be00a4326802a80bf3234005805f161901f602d8bfe80bf01a43e6878f02fe13dc950914b0115016e0b4802a80970b3437f40318662008a015c91b0062008c025805b00be019c0c0802b012a279c7a8806880bf016c047805b01aa012a02dc9c5009601ac03487cd2092034c040825c809700c40118c8d00fa014a018c04b191a031c069823908c203ec08192351a4a1ddc3058139185230843e687cb0faa091c12486bd20921d9c35681970222044c086803100b6017c0b1813b02421acc35b909f215e02c413080c301f20d5416c84bf2289040e03e805081f7118411c80c701a601ac2ac80691bae1f343ea878f0d7a41242d885490d5a033c9588193010b0444089810d00be03ec058832d0c5a050c09e808502ba173433f40fb8d061acc133813b02ba0482078c029257103560058401195d031e02589ed0472118430587cd0eba035411789d3203616ec063842481ab258c01484b1009627b411c807d1352118430587cd2092157c135897b0016279c89992b9132d031e198808e8097031c047804b018e277422b837301e20dbc4f483590a9e258c030818d01aa39ea078c04b0c31031e063807d00f5031e07280d300960dcc0788061018e117463740f180160394069804b06e6299453d845d06620d2c77f40c780ea3872049c04d00a3002c60e404b88da08bc2268051194a012c03b86a902260184537405188da1134049805100c2016c02f822f12c6031c1528a65053237ec90780771bee0fd43ad87650b72091c12486a90ed21b0c086813d01e20484359909f01620d54195831720120f740614093805211b4072822f0126183c226837302261aa4824825904823b9c26284d90646040a049c37309b2024c70a83b100de46641b0409386e601646e58dbd22e1022e58881a319c101f6049808b021e3234033800b00f9022e0878c8d01f6323c2f280810115043e8228092818f0a944588a6f14ca337c51340938016024c04ac06b16fe01740b94093991a00042368083004611340498b7313ba3294121800b0d720cc466340938002020c2268093012a228446d82430016094c4a081910155025604980010106008c226809500162dfc50c804d831a013204ac00b0129024e000846d0106008c22689d316d224a414480f31fe61c0c0498a64812b035c1fa92291f761c0c14f873309d5024e356810e811f002c4f3408388e20002024c57b0091018e64b914b194100a60418feb0052024c04a85dd0bc222a42ee91828053020c8588637005218e404782130126177c2ee80628127025404180290bbe18e42ee8637018e092c14b408fa0f2020e08c8093022e177c2f0834b0046023c041409387e2024a04ac093012a373c0494119812617742f086c4822f024c2ee85e1012a1b1468740958bba17841f88230812700a436c408f87360e446f540839bce0e4c6ff40298bba3fbc014805d1ba500a62ee85df005208ec27d40298476177c0ce8029060e489a014c5df0bba0674014406389f634da011c02302d2008c0478001120a018c23683c7223a1c0c3998093185a091437d8707010641140478c2d120a11b45a59061130d020e2f782d12059018e04780230002018c2ee808309aa422a041c08f004600042368095078e24146168083175626445d19061148a1d940919172812b05a4011c0950046047c04785fb24a6045c4828c2d148a048c1798237011e018c2ee840f1741045e031808f1366045c5d14095823e2fac5228093185a17bc03181230231008e522811f0046048c88c90490e4e1c0c39980930ad60252011cba1148a047c091802302360972011c023023e1c0c3998095811e17ec9298bfb185a41844824023823e24444828a4501a6048c12e80950046499a091c063030206348a48c30812b412439384030129045e2598116823f020c6194119853a49640a74083801630c4522855101062444329867a8107020c049c0931871045e313927a8107020c3168117001630c408c811f148a244c0c6878d0f2e3f4c386870504ba368c04784a30c5a36043128bad174e11e492d411f801630c41228a45023b18b4489818d222104660058c310c5a2ab41228a45097a4444489411781060256251808f0bba))) (q (q (ReplayFast.packedGroup 6 0x5a40a2814b024205a40a2809900163b640888201033a3b641a58f53006202cc1a7414b810604120a2c1690289051e74585211c610516052811f01a6029406441438006499a0a0c1311f3904fe23984830c25023630d808c82770dcc1af402386ae008a09cc375004504de1bf802282670dec01141318702008a096c385004504a61c68022824f0e64011411b870e008a030c0610045045e2ab80228223157401140f38716008a067c3790045032e1c980228177117401140af86ee008a042c457004502061ac80228057127c015405b824e00aa027c4ab00550136312802a807b17d472d4025824a06ba007c133004500362018062800718b425181110006045c23a8625080e032401e8603001e0a64126800d1b6646ac002811f017602bc0948d6b004611340408025009e013406a805b058e0b4a026c117000600f4026800e80b7034c17a87270e521e3c35e90490d564d1493180cf25621414042404f8006044401e8117080e189400780c9023e034c06e824d1b660014923818d00c5006616584fd023d003e08b86250222101c001803d00b6032425180191aca35c4839811f03360ec401180d300c6001400792848033006408b403d819204c4088811701f200f404d87110df63fcc08f403d80c6032407c824301c204c408b811f02020a4c7f992af01a603cc37d80d51d961c1c15c82330a0637f402782c70cb24bc4788803d037a389a048d36d01b9000e0058005022e000c0888407025a046c09b81af20e60ca4065809101c504de08d8005026204dc2c480dc826f008c08d81310bda04b431680e301c20c440c58062825b128c078812d023504c608b8003016d04b6316800b025a0012097c00b180104b604d8e4f00c504ae70781c51da10496001802b015a03841fd83b901c6002c00280dd09c2187c3de82ed01f1048e081856280ff08ec03f8121052d01fe131812307e2087c0d8820900fe1ee2091c121033e01e40b541218b060afc0b4823f1dee088492a408b811600aa002c005192903ae00280ea823f00144914045800a0112019c0050065046e0028c9a8233001427d4117800a19aa089c00503b9044600288de821f00146754105800a22a2081c0051be503fe002930e81f7001463b40f9800a2d8a071c00515e503860028c8281bb001464f40d5800a301a064c0051399031e0028a90818b001456840c3800a2c9a05bc005194502c60028be881430014662409b800a2efa044c0051579021e0028bca80db00144cf406b800a28ba033c00513e9018e0028a5e80bb00145854055800a29da010c0050041014606b8dec8053153c0114011880e00aa006c627049a0142003cc9717722bb42898c00800b002c00280110191001607f8005001a325a002c5830022003400289ef00ba439c02a8cb70952018c15d8007049a00a43f04063801a001402a8cb7002227bc02e90e70f9a41246608bdc80ab00442c180ff0962014c033818100a90016002801100ce060407f805580ba439c3e6878f00c5001602e90e70f9a41240088627057603c42b184a3000a0604003805504ba493406c928a802300340088bb902d2003407f805d192e2b5c600401180ba01ac87384b301e20044006824b1802081c576406b801a03fc64b406380ba0034031910f177100460058a59001b01b40088553001901a62c1805e801b01ac034805d00da00445da88e10bd2019c00681811fb62ef2035c069010e01b40088553178101a60438069011232142f482d514c101a6035806707be01a2044c01111c201b2043c0870c8602dc043805d21ce1f34824878f0c8601b4008857b1b36452c194818100ce0b0c2c1802900f206bc044802b0ba2008c93791a7019644745dd408780da154c008406d89ba021c0bf80690f9a1e3c0368181229631d2043c17f00d21f343c7806d0302452c04380ff0022026c2c1805f0141026e0bf80690f9a1e3c0c0914b0eba412405889ca80db004403380870c0a01e414b819f013601b205bcbbd19422e3c52e408b8586022a050c17f177a301456b8ca0810f078403487cd0f1e05fc0c0914b18ea06040bf80690f9a1e3c8a5854901ae2482008c27d002100de24c802a802746a40154011816e030c07084dd02fe01a43e580ff0026004401b80870af62c945648aba810f00440618aaf0026038407f801101862f9c35084dd02fe01a43e5803720921e3c043911d164a2c0420f8d9a806f030c5f386cf15a62aac5678bfb0d421794050401381ba004407f84dd01862b0c57a8aaf006e004a061c105016f13dc06440b187ca12a41a3408b8b06022a057c4070efa471427c82110d4502b684684cf064d02a671684871cd9026605b8f3c812b008c00581328127031439e4091832202a2047cfd5005500a60148280811700a42b84081805209b203ec0290ae501e6014835080bf00a4207405b80521f22029c0291a61014601485da809f17dc34c404d849a013a01fccbd01bd001e00381690536061a015c00b00b600fc60e803f00b628ec01f805b11f6014c011806100562d0402f828d00f2414c60f402b80be411401f8a3b00a6008c47d8061009a307c02f802b0966014423680e3182e115c1ac836f1cf1014601f8a3b00a6008c47d8bfb08ba024a026c03f00a2014c01f802300be186451d844d11f6013403d8bfa80a7017c2388ff500be) (ReplayFast.packedGroup 6 0x44d54085800223d2041c00111f901ee000889680e70004480406f80022902036c001168501ae0008aca80d30004612406780022e72031d03d0005017600080f50005016e00191e70221016600989d480a7004c4af404f889a012e8118002808f000c226911a808b00045fe403d8006185c01e4043824a298201ec03d1f3601140218f90808b0dbc001803d0c31010e09680af1cc201cc7c6403d8016010c7c6803f007a052a021c09f007f11b4001403d800600fc7308d9f007900fe01f8d9f000500fe00190b102da01d477a8f1f020e11c47cd403d80b200f408081de807b000c01e846d08e2436473080610016011201ec0031f360ff401e8ef51ab23c7c08490b11cc100f608581071cc205b478f40379fea000a017c00100f6000a00bc0010519004e00180ad002629b40018001005602b40098b7118da2fec017856d0016005c6388cbf018203f40e7857907f62c040278052805f000c00080ad16e200bc01e8017197d00be384904902de007e0058c708027007c009800b00022fec957892a8027007c01580130002000c5fd92af002e00ba009c00117f6007c0098477009500be0008bfb059a05bc37d8707007a24b200fc02b16b1006e6de861106d2006c190806f003e00da015ca53001631c40008003207a00bc01f806117f631b4088807101a600aa01fc003001602b4495893301560444046402b8006063401580aa805f0e74001800b18da034c23b825b207a0634015c08500c240ac12e401d8016299a009c57b14d5000600180830242002c02380e90006004c0ce802b02d203940238001003a00cc07980cb1c1e2f6476d401d833a00ac0b480e501663b7a009c00300260674015816901ca0a2c000802f00b60ec401f8edf003a3b6404b8890807f00fc015816901ca011c0198043039a085c76a405b805605a407280471dae00cc7a9403f805605a407280471c1e00cc71f402f800605a4009828b00021134017803f0a864682023c1690006004c458828b0056294c50a84771f76295201fc02b007d004e00180130106011a02ac031017901460288f0502523bea028c13102663bf2023c169005602cc07280ce808b0d2c29f8f8c8087029c0954033822200960058ed880233f9c008401f8c220da4012801f226900ae0528002804b009401580330086032c0ab8e2e80873eac2438f2c8067049c07980a8805700ac09380f31ce500ae74280cb1f6100960a38c6902520562008c0f91cbe03e40088f928043016c840401981ae01dc2ea4013a0a6000a008c1271f21003630c80038016000a002c06103a5000e09280b7004a0354001800d004204d4008801305960064122800501ba138407085ef07f6156a00cc00d0006008409a80e109720042009c06b000500460268122801b000c008809b005600140068191004a035401091190df63f4c12282cb0f0a3c3c08a80550bde40d425b84b9002500360128003002204940108033018a022402e80c30bde0bac81a84b70972004c08a8db08007009406a80c90006049400c80b68007000c09280690135000e071802b0006043c30d80250c5e1cac00680d4804b0484071800b0166037408c800b000a13842bf8021248e292c194802500c500860218121024a008400580b30232011400880b70c36050a022c04502d2010a022c00b0086048408c80b3024a044c010814280130924004404381f6002c0028051024a00840228705008e019c021806b8022026a023c00b000a18843178003094a013403c809101c501160058005024a011489980c701aa0114310802100d6000c023406b8016001431091190322059c31784a5009a01e4071404581aa002c0028051024a00840338043002201ac0448191008a095c3cb8d8c80d7002c008861b000a01e406e804d09c2129408d87b6808b1cac005801105ee08b403540438c36000c02881250042010c06d806d032201a402240678162010c008806680a3035407d80870042028425980b900f2013404d811f094a0142050c087096602e419480a101ba038c09280b71816026a05cc2bd01fd02860c093050231021e043800b0232000c082802102b6499a043c003024a008403481130172028402380868173049403481130b06000c0108137029a051406c82cb020602e209bc1250226000c01081510d1e002c80e800504ba046e0c6806a81ff189c6c4801081f303e408d81371cc103e60a08e6481e303c472e81311f1503c609c81291cbd01a6034807f809e03c2034c07f022a002c00280dd0af603fc03480030576189c31786c30ac603240018105027901fe06e807f00160014034800321b603e20adc12501fd05160a280a082b33ccc7e184871f7d055e73f84871d09054e68c86fa81230644122809082a301b406c808680230044015c125016d0046259800500d20af405a844d02a2016c00881530bb200ac1e5801b245e4c020a9c05b26a505460a88069000a02d40b480d50c3615fc0c880e10972054c07d84a502ab499c20e80da82a717bc0a8819100d202d406e811f010a054c194802482a735cc3c687971fa61cac32482f70b0e08ac8e94011802200ac9248da082a301a407140f989c215ec30e868f01f24d3407040638222018a0a6c0031bd9052e1a7891c819f3be40678ef11fce3bcc08d80731c29033e067836f1de5051606c80668167)) (q (ReplayFast.packedGroup 6 0x601780090002000c048800500160494041806901ae17b403c802f0122189c0268067013e0fdc88e84e51e7e1bea002c011005e000c04880050012002c043806d01b2029407280ad022e00bc00a834b1e05000e017800b002e04940158003000a0004004801d1db227c4019804f003e266416581532239007e017858300b2189c15d807f01d6149c92689ee803b01e4031811700ea1212003c0bb003d000e0178003024a002c09a8013000a00240158949009e001a001c02f026a004c06c84a90012186c00190490eba497c81c82590b76108c023800b01ed000e01985ed0fde192c1658005000200ac00b804f058e007400188e2803b00bc09a8013000f008c02040058002002400e80430016025c0028a1b014a22c402780d7000e259402284a90576093402980770d521c9c08680ed05e9001e06b800b0b06022c498805f145100160058827012e00cc0f3922517da1fbc82490391fb2259401a80d1011602fc1fb805a800300bc0048001000a002c0078a04800b00bc00080090016049402c8005163a25f40358007022e015455080a51196013c00fc0610081001e06c800b00d6049458e921500c62a82002c02f001e000601780090002010c00b80a5024a002c58e894918e201a401680d7045a097438086d7015a045c0024001801200040058a588003002c00b801f000e035c000400780122472000c0010012007c01082c7014a190c027802504ba1c0c3998e01011e001a012c00901cd008601985ed0076192c11687ef0fe2232c824875901ae096412e85b903924842000c01f006617b40048001058e002c059808301ae3d22000c00b001202cc00f800100da020c06b825d0e061ccc052806b0066013c700808f00ce00e404f40018066002412181ab1956000200ec02f0012007200fc009005e007a004c02f09ee002404880210c3617b401980290aa206340a78049051e009c489867b0f1a04747e9870d0482009415e8daf18e901260178009009215ec63a4049805e00240488021006617b4014818d029e244c3c68fd30e1a005c63a8049176500a6017800914a5009e01780910e862ac2010c0090041008e0568060804300bc0928c788013008c09280d7124a00cc2f6802301ae00240c6802111c6053c0424021805200cc30d8027001206342a8824d00be15e40bb8593058e12940104029804603649324027804603640088989024a00445b280330bda186c0118009031a004404d814f165a017c03e857908360552011c0090022008c092818d01de009c2a8818d0a92137c314857b1f0600fc12e832f06661bec3818733005224fc1fa8423089a012c0528b9280531fbc3cd85ed00661924298805700520fd46d2405784920fe433440238012009c0158125009e008a013c18d0145008e0118551031a152426f80271bb20cbc1998df704ba1c0c3998dfb08460fe464280298fde1e6c01986490a6214cc1f080570352024c09d40278f2a1e5c39987052431008e2a884df006209a2004c8b10056005c06b804f001218b403180290062451c3ca8733004e16ec2124009916200ac0928a61002202b406b80330bda137c01480310176447c3b0871b0e42143429885330326008c0048fc880b700cc3b1848a804f00c421280271f91015601981ab059a48942aa87f10b72191a001c2bb0005011604b8c0d145101062548018804b00bc0078024807f044402a40338b12297400b858900c600cc03089208067161c2c48045002e14740318075022e002c1b78e7b00820204019803f043a334c734807105962c247538bd0808b01142c4806e808b1624039805b008a020408b851d00c20dbc03a8e7a80b7018c008851d015d009e3168417082a009c12c401184be005a001c0030021014e04e8010807f09cc008403384e20042015c0a5002d00960098976801b003426c80a1015a0094058836909e62262012c0a1005e02b403a8094802f005c008400f802204940158033004a079c07280bd001602b40ce803f00a6298405d861b00ba12a402d800f03e607c46a5400f80163b7403a84d9099e135400d800e80bb25948d080310d4a019202dc4a905ee01dc393403f8022079c005819d017a02b40158033004a039403080370316037c05d927d080500de03a8e0e8057004400b80630022005c01588b1004a02f40058036805700ac44e403783120974380871b006e228c02d803120bd00de254803f123900ce0088025017a024401988b100f612a401e8037007f016c02a403d80ba004201bc00b010500ce00880250122079c00b8033011212a403180bb001602cc05c91ea8067004401280170312018c12e87030e66024405d804507ea418403280310016021a012c0b7013200dc01e8025015200cc0c489d90afa18741ce8592807b00dc4ec8099045a079c00580a91db2080403080332382125201bc53d0132002c3a18ed8802300dc0538075006e136401e8037007e029c09f8010807b00f401b803f014e03c409f836e802b0244018808c8003000409740078002001a001c015000502ae0558002817b00040e140b98002094205bc001033102ce00081488163000c0008254815f00045a240ada3ce000a054c5010005029e2388002814b17f400140a18bf6000a04fc0011845026e0008b3a812f000451e409180022fea046c001180102260008958810f) (q (ReplayFast.packedGroup 3 0x2c0068001000a000c000891e8007001c0188003000202ec06b8009011602d40078245223a3f2438087030c5a1c6c39984250b6e0334287400f800228ac55c81110a21002606b80bb000e000c00084a5126200fc03e8a2a800f000c00089450176035c003808b0b0624c402f8bda800f00044a280d7150601840ce8b17031200dc86c80071c7600bc74d4007805e404a002c02f18e5000e017800306960394002801309520364018803f116200bc00980d9095202ec00c8eff09b21354267801b00a100160178003069600bc4e0802f001e0394055803101ae3c0c088895c8007271c48e802f00b20004003800d1505) (ReplayFast.packedGroup 0 0x7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30536 : (runProg 6 (evenMask 217) (s30536,get4 s30536 0) p30536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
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
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h87 h90 h102 h107 h112 h116 h117 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u16 := (R u80 Z758 80)
  have u23 := (R u87 Z1129 87)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s30536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4019 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1114,(R Z5063 u84 84),Z1114,Z1114⟩,⟨(R u57 Z2100 57),(R (R Z5602 u38 38) u102 102),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3057 121),(R Z6704 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z268,Z4645,Z268,Z268⟩,⟨Z1389,(R Z5171 u84 84),Z1389,Z1389⟩,⟨Z2304,(R (R (R (R Z5721 u38 38) u102 102) u107 107) u117 117),Z2304,Z2304⟩,⟨Z3373,(R Z6872 u116 116),Z3373,Z3373⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R Z4834 u76 76) u117 117),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u80 Z1640 80),Z5276,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2570,Z5988,Z2570,Z2570⟩,⟨Z3568,Z7149,Z3568,Z3568⟩⟩,⟨⟨Z864,(R Z4933 u117 117),Z864,Z864⟩,⟨Z1825,Z5483,Z1825,Z1825⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6360,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3752,(R (R Z7650 u28 28) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4139 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5102 u84 84),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2157 u58 58),Z5631,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6750,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4743 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1471 u30 30),Z5216,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2347,(R (R (R Z5749 u38 38) u102 102) u117 117),Z2347,Z2347⟩,⟨Z3425,Z6894,Z3425,Z3425⟩⟩,⟨⟨Z625,(R (R (R (R Z4855 u38 38) u76 76) u102 102) u117 117),Z625,Z625⟩,⟨(R u65 Z1700 65),Z5306,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2619,Z6048,Z2619,Z2619⟩,⟨Z3611,(R Z7253 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4979,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,(R (R Z5521 u38 38) u102 102),Z1845,Z1845⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6432,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z3795,(R Z7767 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4247,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1235,(R (R Z5123 u84 84) u117 117),Z1235,Z1235⟩,⟨Z2204,Z5667,Z2204,Z2204⟩,⟨(R (R u126 Z3210 126) u128 128),Z6807,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4772 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1542 126),Z5235,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2423 u48 48),(R Z5784 u117 117),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3456,(R (R Z6999 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z677 u30 30),(R Z4877 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1746,Z5435,Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z6128,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3647,(R Z7512 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z976,(R (R Z5002 u38 38) u102 102),Z976,Z976⟩,⟨(R Z1893 u38 38),(R (R Z5541 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2950 121),Z6508,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3835,(R Z7844 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4531 u38 38) u102 102),Z161,Z161⟩,⟨Z1352,(R (R (R Z5147 u38 38) u84 84) u102 102),Z1352,Z1352⟩,⟨Z2262,(R Z5698 u117 117),Z2262,Z2262⟩,⟨Z3322,(R Z6843 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4814 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u87 Z1584 87),(R Z5254 u117 117),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u57 Z2512 57),(R Z5824 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7096,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4912 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R (R (R Z5460 u38 38) u102 102) u117 117),Z1788,Z1788⟩,⟨(R Z2687 u56 56),Z6224,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3712,Z7584,Z3712,Z3712⟩⟩,⟨⟨(R u87 Z1051 87),(R Z5024 u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u7 Z1995 7),(R Z5577 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6596 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4067,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1123,(R (R Z5069 u84 84) u117 117),Z1123,Z1123⟩,⟨(R u121 Z2117 121),(R (R Z5607 u38 38) u102 102),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6717,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z290,Z4691,Z290,Z290⟩,⟨Z1393,(R Z5182 u84 84),Z1393,Z1393⟩,⟨Z2313,(R (R Z5727 u38 38) u102 102),Z2313,Z2313⟩,⟨Z3382,(R Z6879 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z555,(R (R Z4840 u76 76) u107 107),Z555,Z555⟩,⟨(R Z1654 u128 128),(R (R Z5281 u107 107) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2581 u58 58),Z6004,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3574,(R Z7165 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z4955 u38 38) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1829,Z5494,Z1829,Z1829⟩,⟨Z2836,Z6368,Z2836,Z2836⟩,⟨Z3757,(R Z7716 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4167 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1177 87),(R Z5109 u84 84),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2162 u58 58),Z5652,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u62 Z3181 62),(R Z6762 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z387,(R Z4749 u76 76),Z387,Z387⟩,⟨Z1484,Z5221,Z1484,Z1484⟩,⟨(R u62 Z2367 62),(R (R Z5757 u107 107) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3433,Z6898,Z3433,Z3433⟩⟩,⟨⟨Z644,(R Z4860 u76 76),Z644,Z644⟩,⟨Z1712,Z5418,Z1712,Z1712⟩,⟨Z2626,Z6068,Z2626,Z2626⟩,⟨Z3616,(R Z7322 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z921,Z4983,Z921,Z921⟩,⟨Z1851,Z5526,Z1851,Z1851⟩,⟨(R u57 Z2938 57),Z6452,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3803,(R Z7801 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4379 u38 38) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5129 u84 84) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2213,(R Z5672 u107 107),Z2213,Z2213⟩,⟨(R Z3232 u64 64),Z6814,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,(R Z4776 u76 76),Z436,Z436⟩,⟨Z1554,Z5239,Z1554,Z1554⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R Z5791 u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,⟨Z3498,Z7040,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z681 80),(R Z4893 u76 76),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1758,(R (R Z5443 u38 38) u102 102),Z1758,Z1758⟩,⟨(R Z2664 u116 116),Z6148,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3658,(R Z7527 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z983,(R (R Z5007 u38 38) u102 102),Z983,Z983⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z5547 u117 117),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u121 Z2955 121),(R Z6528 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z3854⟩⟩,⟨⟨⟨Z165,(R (R Z4551 u38 38) u102 102),Z165,Z165⟩,⟨Z1360,(R Z5152 u84 84),Z1360,Z1360⟩,⟨(R Z2268 u48 48),(R Z5704 u117 117),(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3327,(R Z6854 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z491 u90 90),(R Z4818 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1592,(R (R (R Z5259 u38 38) u102 102) u107 107),Z1592,Z1592⟩,⟨(R u57 Z2522 57),(R Z5834 u117 117),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3528,Z7107,Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),(R (R Z4917 u84 84) u117 117),(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5465,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2729,Z6244,Z2729,Z2729⟩,⟨Z3718,(R Z7590 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z1077,Z5031,Z1077,Z1077⟩,⟨(R (R Z2052 u38 38) u48 48),Z5586,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3021 57),Z6620,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4087 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1127,(R Z5089 u84 84),Z1127,Z1127⟩,⟨Z2136,(R Z5613 u117 117),Z2136,Z2136⟩,⟨(R (R Z3118 u116 116) u128 128),Z6735,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4734 u76 76),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5192 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2321,(R (R Z5738 u38 38) u102 102),Z2321,Z2321⟩,⟨Z3388,Z6885,Z3388,Z3388⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4845 u76 76) u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u1 Z1668 1),(R Z5288 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2586 u58 58),Z6016,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3591,(R Z7205 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u26 Z882 26),Z4967,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1833,(R Z5504 u117 117),Z1833,Z1833⟩,⟨(R (R Z2849 u23 23) u56 56),Z6404,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,⟨Z3778,(R Z7749 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4197,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1196,(R Z5114 u84 84),Z1196,Z1196⟩,⟨Z2183,(R (R Z5657 u38 38) u102 102),Z2183,Z2183⟩,⟨(R u126 Z3197 126),(R Z6777 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1496,Z5225,Z1496,Z1496⟩,⟨(R u126 (R u112 Z2386 112) 126),Z5763,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3443,Z6905,Z3443,Z3443⟩⟩,⟨⟨(R Z650 u69 69),(R Z4866 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1726,Z5423,Z1726,Z1726⟩,⟨Z2634,Z6100,Z2634,Z2634⟩,⟨Z3632,Z7379,Z3632,Z3632⟩⟩,⟨⟨(R Z942 u23 23),(R (R Z4991 u38 38) u102 102),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z1859,Z5531,Z1859,Z1859⟩,⟨(R u57 Z2942 57),Z6472,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3809,Z7809,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4399,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5137 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5678 u107 107),Z2245,Z2245⟩,⟨(R Z3258 u128 128),(R Z6819 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u26 Z450 26),(R Z4782 u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1566,Z5245,Z1566,Z1566⟩,⟨(R u112 (R u80 Z2489 80) 112),(R Z5802 u107 107),(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3505,Z7082,Z3505,Z3505⟩⟩,⟨⟨Z686,(R Z4903 u76 76),Z686,Z686⟩,⟨(R Z1764 u102 102),Z5448,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2670,Z6180,Z2670,Z2670⟩,⟨Z3689,Z7536,Z3689,Z3689⟩⟩,⟨⟨(R Z994 u28 28),(R Z5012 u107 107),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R Z5555 u107 107) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6556 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z3861⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z4575 u117 117),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1369,(R (R Z5159 u84 84) u107 107),Z1369,Z1369⟩,⟨(R u112 Z2285 112),(R (R Z5711 u38 38) u102 102),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3341,Z6859,Z3341,Z3341⟩⟩,⟨⟨Z500,(R Z4825 u76 76),Z500,Z500⟩,⟨Z1606,(R (R (R Z5264 u38 38) u102 102) u117 117),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z5871 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3545,(R Z7129 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z817 1),Z4923,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z5472,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2740,Z6260,Z2740,Z2740⟩,⟨Z3729,(R Z7594 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z1088,Z5046,Z1088,Z1088⟩,⟨(R u120 (R u112 Z2073 112) 120),Z5590,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u57 Z3031 57),Z6652,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R Z5094 u84 84),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2147,(R Z5619 u107 107),Z2147,Z2147⟩,⟨Z3124,Z6741,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z315 7),(R Z4739 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1447,(R (R Z5211 u38 38) u102 102),Z1447,Z1447⟩,⟨Z2342,(R (R (R Z5743 u38 38) u102 102) u117 117),Z2342,Z2342⟩,⟨Z3415,Z6890,Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),Z615,Z615⟩,⟨(R u65 Z1689 65),(R Z5299 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z6030,Z2611,Z2611⟩,⟨Z3596,Z7227,Z3596,Z3596⟩⟩,⟨⟨Z909,Z4973,Z909,Z909⟩,⟨Z1837,Z5511,Z1837,Z1837⟩,⟨(R u120 (R u87 Z2860 87) 120),(R Z6412 u28 28),(R u120 (R u87 Z2860 87) 120),(R u120 (R u87 Z2860 87) 120)⟩,⟨Z3784,(R (R Z7757 u28 28) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4219 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5118 u84 84) u107 107),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨Z2188,(R (R Z5662 u38 38) u102 102),Z2188,Z2188⟩,⟨(R u126 Z3206 126),(R Z6796 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),Z5230,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z5777,Z2413,Z2413⟩,⟨Z3449,Z6976,Z3449,Z3449⟩⟩,⟨⟨Z661,(R (R Z4871 u76 76) u107 107),Z661,Z661⟩,⟨Z1736,Z5431,Z1736,Z1736⟩,⟨Z2655,Z6115,Z2655,Z2655⟩,⟨Z3641,Z7497,Z3641,Z3641⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z4996,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1870 u116 116),(R (R Z5536 u38 38) u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u57 Z2946 57),(R Z6488 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3824,Z7823,Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4427 u38 38) u102 102),Z141,Z141⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R Z5142 u38 38) u84 84) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2252,(R Z5683 u117 117),Z2252,Z2252⟩,⟨Z3263,(R Z6837 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4804 u76 76) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1579 u23 23),(R Z5249 u107 107),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z5810 u107 107),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3515,Z7088,Z3515,Z3515⟩⟩,⟨⟨(R u80 Z693 80),(R Z4908 u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1773,(R (R Z5454 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2680,(R Z6196 u28 28),Z2680,Z2680⟩,⟨Z3703,(R Z7559 u116 116),Z3703,Z3703⟩⟩,⟨⟨Z1032,(R Z5017 u117 117),Z1032,Z1032⟩,⟨(R u7 Z1987 7),Z5565,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6576,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4607 u107 107) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1376,(R (R Z5164 u84 84) u107 107),Z1376,Z1376⟩,⟨Z2297,(R (R Z5716 u38 38) u102 102),Z2297,Z2297⟩,⟨Z3355,Z6865,Z3355,Z3355⟩⟩,⟨⟨Z519,(R (R Z4829 u76 76) u107 107),Z519,Z519⟩,⟨Z1633,Z5269,Z1633,Z1633⟩,⟨Z2561,Z5968,Z2561,Z2561⟩,⟨Z3551,(R (R Z7135 u28 28) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z845 65),(R Z4928 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1821,(R (R Z5477 u107 107) u117 117),Z1821,Z1821⟩,⟨Z2772,(R Z6288 u116 116),Z2772,Z2772⟩,⟨Z3737,Z7608,Z3737,Z3737⟩⟩,⟨⟨Z1107,(R Z5059 u84 84),Z1107,Z1107⟩,⟨(R u57 Z2093 57),Z5597,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3045 121),Z6672,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z3983 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4027 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1118,(R Z5065 u84 84),Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R (R Z5603 u38 38) u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),Z6708,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4647,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1390,(R Z5178 u84 84),Z1390,Z1390⟩,⟨Z2306,(R (R (R Z5723 u38 38) u102 102) u107 107),Z2306,Z2306⟩,⟨Z3375,Z6874,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z4836 u76 76),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u80 Z1644 80),(R Z5277 u107 107),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2572,(R Z5992 u28 28),Z2572,Z2572⟩,⟨Z3569,(R Z7150 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u26 Z866 26),Z4935,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1826,(R Z5484 u117 117),Z1826,Z1826⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6362 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3753,(R Z7651 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4141 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5103 u84 84),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2159 u58 58),(R Z5639 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6751,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4745 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1472 u30 30),Z5217,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2348,(R (R Z5752 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3427,Z6895,Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R (R Z4857 u38 38) u76 76) u102 102),Z631,Z631⟩,⟨(R u65 Z1701 65),(R Z5308 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2620,Z6052,Z2620,Z2620⟩,⟨Z3613,(R (R Z7255 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4980 u38 38) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1846,Z5522,Z1846,Z1846⟩,⟨(R (R u120 Z2928 120) u128 128),Z6440,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,⟨Z3799,(R (R Z7768 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4251,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5126 u84 84),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2207,(R Z5668 u117 117),Z2207,Z2207⟩,⟨Z3211,(R Z6808 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),(R (R Z5236 u38 38) u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2425 u48 48),(R Z5785 u117 117),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3458,(R Z7000 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4882 u76 76),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1752,Z5437,Z1752,Z1752⟩,⟨(R Z2661 u116 116),(R Z6132 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3649,Z7518,Z3649,Z3649⟩⟩,⟨⟨Z977,(R (R (R Z5003 u38 38) u102 102) u107 107),Z977,Z977⟩,⟨(R Z1894 u38 38),(R Z5542 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2951 121),Z6512,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3837,(R Z7846 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4535 u38 38) u102 102),Z162,Z162⟩,⟨Z1353,(R (R Z5148 u84 84) u107 107),Z1353,Z1353⟩,⟨(R Z2264 u48 48),Z5700,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3323,(R Z6844 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4815 u38 38) u76 76) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1586,Z5256,Z1586,Z1586⟩,⟨(R u57 Z2515 57),(R Z5828 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,(R Z7097 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R Z4913 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,(R (R Z5462 u38 38) u102 102),Z1789,Z1789⟩,⟨(R Z2689 u56 56),(R Z6228 u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3713,(R Z7586 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z1054,(R (R Z5025 u107 107) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z5579,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6600,Z3018,Z3018⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4071,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1124,(R Z5071 u84 84),Z1124,Z1124⟩,⟨(R u121 Z2119 121),(R Z5608 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6719,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4715 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1427,(R Z5186 u84 84),Z1427,Z1427⟩,⟨Z2318,(R (R (R Z5728 u38 38) u102 102) u117 117),Z2318,Z2318⟩,⟨Z3384,(R Z6881 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z561,(R Z4841 u76 76),Z561,Z561⟩,⟨Z1659,(R Z5283 u107 107),Z1659,Z1659⟩,⟨(R Z2582 u58 58),Z6008,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3575,(R Z7168 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z877,Z4956,Z877,Z877⟩,⟨Z1830,(R Z5495 u117 117),Z1830,Z1830⟩,⟨Z2837,Z6380,Z2837,Z2837⟩,⟨Z3763,(R Z7741 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4175 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1182,(R Z5110 u84 84),Z1182,Z1182⟩,⟨Z2166,(R (R Z5653 u38 38) u102 102),Z2166,Z2166⟩,⟨(R u62 Z3182 62),(R Z6769 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4751 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,Z5222,Z1485,Z1485⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z5759 u107 107),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3434,(R Z6899 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4862 u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1714,Z5419,Z1714,Z1714⟩,⟨Z2629,Z6078,Z2629,Z2629⟩,⟨Z3619,(R Z7358 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z926,Z4985,Z926,Z926⟩,⟨Z1853,Z5527,Z1853,Z1853⟩,⟨(R u57 Z2939 57),Z6460,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3805,Z7803,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4383,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),(R Z5130 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,(R Z5674 u107 107),Z2214,Z2214⟩,⟨(R Z3233 u64 64),(R Z6816 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,(R Z4778 u76 76),Z440,Z440⟩,⟨Z1557,Z5241,Z1557,Z1557⟩,⟨(R u112 (R u80 Z2484 80) 112),(R (R Z5792 u107 107) u117 117),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3500,(R Z7043 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4894 u76 76) u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1759 u102 102),Z5444,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2665,Z6160,Z2665,Z2665⟩,⟨Z3661,(R (R Z7529 u28 28) u116 116),Z3661,Z3661⟩⟩,⟨⟨Z986,(R (R (R Z5008 u38 38) u102 102) u117 117),Z986,Z986⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z5549,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),Z6532,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z3858⟩⟩,⟨⟨⟨Z166,(R Z4555 u107 107),Z166,Z166⟩,⟨(R Z1363 u28 28),(R (R Z5153 u84 84) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u112 Z2279 112),Z5707,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3333,Z6856,Z3333,Z3333⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4820 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u87 Z1594 87),(R (R Z5260 u38 38) u102 102),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u57 Z2524 57),(R Z5858 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3530,Z7114,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R Z4919 u84 84),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5468,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2732,Z6248,Z2732,Z2732⟩,⟨Z3719,(R Z7591 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z1079,(R Z5032 u117 117),Z1079,Z1079⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z5587 u38 38) u102 102),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3022 57),(R Z6622 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4091,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1128,(R Z5090 u84 84),Z1128,Z1128⟩,⟨Z2140,Z5615,Z2140,Z2140⟩,⟨(R (R Z3119 u116 116) u128 128),Z6737,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4736 u76 76),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5208,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2330,(R (R (R Z5739 u38 38) u102 102) u117 117),Z2330,Z2330⟩,⟨Z3390,Z6887,Z3390,Z3390⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4847 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u1 Z1672 1),Z5290,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2607 u116 116),Z6020,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3593,Z7206,Z3593,Z3593⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4968 u38 38) u102 102),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1834,(R Z5505 u117 117),Z1834,Z1834⟩,⟨(R (R Z2850 u23 23) u56 56),Z6408,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,⟨Z3780,(R (R Z7752 u28 28) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4199,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,(R Z5115 u84 84),Z1199,Z1199⟩,⟨Z2185,(R (R Z5658 u38 38) u102 102),Z2185,Z2185⟩,⟨(R u126 Z3198 126),Z6793,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4758 u76 76) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1497,(R Z5226 u107 107),Z1497,Z1497⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z5764 u117 117),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4867 u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1732,Z5425,Z1732,Z1732⟩,⟨Z2635,Z6104,Z2635,Z2635⟩,⟨Z3633,(R Z7390 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R Z943 u23 23),Z4992,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1862,(R (R Z5532 u38 38) u102 102),Z1862,Z1862⟩,⟨(R u57 Z2943 57),Z6476,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3818,(R Z7810 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4407 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5138 u38 38) u84 84) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2246,(R Z5679 u107 107),Z2246,Z2246⟩,⟨(R Z3259 u128 128),(R Z6829 u28 28),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4801 u76 76),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1569,Z5246,Z1569,Z1569⟩,⟨(R u112 Z2491 112),(R (R Z5803 u107 107) u117 117),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3506,Z7083,Z3506,Z3506⟩⟩,⟨⟨(R u80 Z689 80),(R Z4904 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1765,Z5449,Z1765,Z1765⟩,⟨Z2674,Z6184,Z2674,Z2674⟩,⟨Z3690,(R Z7544 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z996 u28 28),Z5013,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1981 7),Z5560,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z3862⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4583,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1372,(R (R Z5160 u84 84) u107 107),Z1372,Z1372⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z5712 u38 38) u102 102),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3351,Z6860,Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4826 u76 76),Z503,Z503⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5266 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5956,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z7130 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z823 1),Z4925,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,(R Z5473 u107 107),Z1818,Z1818⟩,⟨Z2741,Z6268,Z2741,Z2741⟩,⟨Z3732,(R (R Z7595 u28 28) u116 116),Z3732,Z3732⟩⟩,⟨⟨Z1089,(R Z5053 u117 117),Z1089,Z1089⟩,⟨Z2083,Z5592,Z2083,Z2083⟩,⟨(R u57 Z3032 57),Z6656,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5096 u84 84),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2149,(R Z5623 u107 107),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6743,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4740 u38 38) u76 76) u102 102),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1461,Z5212,Z1461,Z1461⟩,⟨Z2344,(R (R Z5745 u38 38) u102 102),Z2344,Z2344⟩,⟨Z3417,(R Z6891 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z620,(R (R (R Z4851 u38 38) u76 76) u102 102),Z620,Z620⟩,⟨(R u65 Z1692 65),Z5301,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2612 u116 116),Z6032,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3608,Z7244,Z3608,Z3608⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4974,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1838,Z5513,Z1838,Z1838⟩,⟨(R u120 Z2914 120),Z6416,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3786,(R Z7759 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4223,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R Z5119 u84 84),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z2194,(R Z5663 u107 107),Z2194,Z2194⟩,⟨(R u126 Z3207 126),Z6798,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4766 u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R Z5231 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2415,Z5778,Z2415,Z2415⟩,⟨Z3451,Z6978,Z3451,Z3451⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z4872 u76 76) u107 107) u117 117),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R Z1738 u38 38),(R (R Z5432 u38 38) u102 102),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2656,Z6116,Z2656,Z2656⟩,⟨Z3642,(R Z7499 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z971,Z4997,Z971,Z971⟩,⟨Z1871,(R (R Z5537 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u57 Z2947 57),Z6492,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3825,(R Z7825 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z156,(R Z4455 u117 117),Z156,Z156⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R Z5143 u38 38) u84 84) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2256,Z5685,Z2256,Z2256⟩,⟨Z3318,(R Z6839 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z462,(R Z4805 u76 76),Z462,Z462⟩,⟨Z1580,Z5250,Z1580,Z1580⟩,⟨(R (R u112 Z2501 112) u128 128),(R (R Z5812 u107 107) u117 117),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3517,Z7090,Z3517,Z3517⟩⟩,⟨⟨Z703,(R Z4909 u84 84),Z703,Z703⟩,⟨Z1779,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1779,Z1779⟩,⟨Z2681,Z6200,Z2681,Z2681⟩,⟨Z3707,(R Z7568 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z1044 u23 23),Z5019,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u7 Z1990 7),Z5572,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6580,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4619 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1379,(R Z5166 u84 84),Z1379,Z1379⟩,⟨Z2299,(R (R (R Z5717 u38 38) u102 102) u107 107),Z2299,Z2299⟩,⟨Z3357,(R Z6867 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4830 u76 76),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u80 Z1635 80),Z5271,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2563,Z5976,Z2563,Z2563⟩,⟨Z3563,Z7145,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z847 65),Z4929,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5479 u107 107),Z1822,Z1822⟩,⟨(R u62 Z2777 62),Z6292,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3738,Z7614,Z3738,Z3738⟩⟩,⟨⟨Z1108,(R Z5060 u84 84),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R Z5598 u38 38) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3046 121),Z6680,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z3995 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4035 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1119,(R Z5067 u84 84),Z1119,Z1119⟩,⟨Z2105,(R (R (R Z5604 u38 38) u102 102) u117 117),Z2105,Z2105⟩,⟨Z3071,(R Z6712 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z270 u38 38),(R Z4679 u117 117),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1391,(R (R Z5179 u84 84) u117 117),Z1391,Z1391⟩,⟨Z2308,(R (R (R Z5724 u38 38) u102 102) u107 107),Z2308,Z2308⟩,⟨Z3376,Z6875,Z3376,Z3376⟩⟩,⟨⟨Z548,(R (R (R Z4838 u38 38) u76 76) u102 102),Z548,Z548⟩,⟨(R u80 Z1646 80),(R Z5279 u107 107),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2576,Z5996,Z2576,Z2576⟩,⟨Z3570,Z7153,Z3570,Z3570⟩⟩,⟨⟨(R u26 Z869 26),Z4953,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1827,Z5486,Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6363 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3754,(R (R Z7695 u28 28) u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z35,(R Z4151 u84 84),Z35,Z35⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z5104 u38 38) u84 84) u102 102),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2160 u58 58),Z5642,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6753,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4746 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1476,(R Z5218 u117 117),Z1476,Z1476⟩,⟨(R u62 Z2354 62),(R Z5753 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3428,Z6896,Z3428,Z3428⟩⟩,⟨⟨Z632,(R (R (R Z4858 u38 38) u76 76) u102 102),Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z5309 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2622,Z6056,Z2622,Z2622⟩,⟨Z3614,(R Z7256 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4981,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5523 u107 107),Z1848,Z1848⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6444 u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3800,Z7798,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4347,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R (R Z5127 u38 38) u84 84) u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2210,Z5670,Z2210,Z2210⟩,⟨Z3230,Z6810,Z3230,Z3230⟩⟩,⟨⟨(R u65 Z430 65),(R Z4774 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1547 u90 90),Z5237,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2427,Z5788,Z2427,Z2427⟩,⟨Z3491,Z7018,Z3491,Z3491⟩⟩,⟨⟨(R u80 Z679 80),(R Z4889 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1753,Z5438,Z1753,Z1753⟩,⟨(R Z2662 u116 116),Z6136,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3651,(R Z7520 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z980,(R (R Z5004 u38 38) u102 102),Z980,Z980⟩,⟨(R Z1895 u38 38),Z5543,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2952 121),Z6516,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z3840⟩⟩,⟨⟨⟨Z163,(R (R (R Z4539 u38 38) u102 102) u117 117),Z163,Z163⟩,⟨Z1358,(R Z5149 u84 84),Z1358,Z1358⟩,⟨Z2266,Z5701,Z2266,Z2266⟩,⟨Z3325,(R (R Z6846 u28 28) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4816 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u87 Z1588 87),Z5257,(R u87 Z1588 87),(R u87 Z1588 87)⟩,⟨(R u57 Z2518 57),Z5831,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z7103,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z723 7),(R Z4915 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R (R Z5463 u38 38) u102 102),Z1790,Z1790⟩,⟨Z2690,Z6232,Z2690,Z2690⟩,⟨Z3715,(R Z7588 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5028 u107 107),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u7 Z1997 7),(R Z5582 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z6608,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4079 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1125,(R Z5072 u84 84),Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z5609,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6720,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4719 u117 117),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2319,(R (R Z5730 u38 38) u102 102),Z2319,Z2319⟩,⟨Z3385,(R Z6883 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4843 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u1 Z1663 1),Z5286,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2584 u58 58),Z6012,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3579,Z7203,Z3579,Z3579⟩⟩,⟨⟨(R u26 Z879 26),(R Z4957 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1831,Z5498,Z1831,Z1831⟩,⟨Z2839,Z6392,Z2839,Z2839⟩,⟨Z3775,(R Z7743 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4183 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R (R Z5111 u84 84) u117 117),Z1193,Z1193⟩,⟨Z2171,(R (R (R Z5654 u38 38) u102 102) u107 107),Z2171,Z2171⟩,⟨(R u62 Z3191 62),Z6771,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4755 u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1487,Z5223,Z1487,Z1487⟩,⟨(R u126 Z2380 126),(R Z5760 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3437,Z6900,Z3437,Z3437⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4863 u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1715,(R (R Z5420 u38 38) u102 102),Z1715,Z1715⟩,⟨Z2631,Z6080,Z2631,Z2631⟩,⟨Z3620,Z7372,Z3620,Z3620⟩⟩,⟨⟨(R Z938 u23 23),Z4986,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1855,(R Z5528 u117 117),Z1855,Z1855⟩,⟨(R u57 Z2940 57),Z6464,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3806,(R Z7806 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4387 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1274 121),(R (R Z5134 u84 84) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2242,(R Z5675 u107 107),Z2242,Z2242⟩,⟨(R Z3234 u64 64),Z6817,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 Z443 26),(R Z4779 u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1560,Z5242,Z1560,Z1560⟩,⟨(R u112 Z2485 112),(R Z5794 u107 107),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3501,Z7046,Z3501,Z3501⟩⟩,⟨⟨Z683,(R (R Z4899 u76 76) u117 117),Z683,Z683⟩,⟨(R Z1760 u102 102),(R Z5445 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2668,Z6168,Z2668,Z2668⟩,⟨Z3663,(R Z7530 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z989,(R (R Z5010 u38 38) u102 102),Z989,Z989⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z5550,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6536 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z4559,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R Z1364 u28 28),(R Z5156 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u112 Z2280 112),(R (R (R Z5708 u38 38) u102 102) u107 107),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3337,Z6857,Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4821 u76 76),Z493,Z493⟩,⟨(R u87 Z1597 87),(R (R Z5262 u38 38) u102 102),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u121 Z2535 121),(R Z5859 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z7124,Z3531,Z3531⟩⟩,⟨⟨Z811,(R Z4920 u84 84),Z811,Z811⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5469 u117 117),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2735,Z6252,Z2735,Z2735⟩,⟨Z3722,(R Z7592 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z1080,Z5034,Z1080,Z1080⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z5588,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3029 57),Z6632,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4099,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R Z5091 u38 38) u84 84) u102 102),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2141,Z5616,Z2141,Z2141⟩,⟨(R Z3120 u128 128),(R Z6738 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4737 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5209,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2332,(R (R Z5741 u38 38) u102 102),Z2332,Z2332⟩,⟨Z3412,Z6888,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4848 u76 76),Z599,Z599⟩,⟨(R u1 Z1674 1),Z5291,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2608 u116 116),(R Z6024 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3594,(R Z7217 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z887,(R Z4970 u107 107),Z887,Z887⟩,⟨Z1835,Z5509,Z1835,Z1835⟩,⟨(R u120 Z2856 120),(R Z6410 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3782,(R Z7753 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4211 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1203 u23 23),(R (R (R Z5116 u38 38) u84 84) u102 102),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2186,(R (R (R Z5659 u38 38) u102 102) u117 117),Z2186,Z2186⟩,⟨(R u126 Z3199 126),Z6794,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4762 u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1498,Z5227,Z1498,Z1498⟩,⟨(R u126 Z2393 126),Z5766,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3446,Z6955,Z3446,Z3446⟩⟩,⟨⟨Z652,(R (R Z4868 u76 76) u107 107),Z652,Z652⟩,⟨(R Z1734 u38 38),(R Z5427 u117 117),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2637,Z6108,Z2637,Z2637⟩,⟨Z3635,Z7490,Z3635,Z3635⟩⟩,⟨⟨Z958,(R Z4993 u107 107),Z958,Z958⟩,⟨(R Z1865 u116 116),(R (R (R Z5533 u38 38) u102 102) u107 107),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2944 57),Z6480,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3821,(R Z7813 u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4415,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z5681,Z2250,Z2250⟩,⟨(R Z3260 u128 128),Z6832,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z453,(R (R (R Z4802 u38 38) u76 76) u102 102),Z453,Z453⟩,⟨(R Z1574 u23 23),(R (R Z5247 u38 38) u102 102),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u112 (R u80 Z2493 80) 112),(R Z5806 u107 107),(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3509,Z7084,Z3509,Z3509⟩⟩,⟨⟨(R u80 Z690 80),(R Z4906 u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1767,Z5452,Z1767,Z1767⟩,⟨Z2675,Z6188,Z2675,Z2675⟩,⟨Z3691,Z7548,Z3691,Z3691⟩⟩,⟨⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5561,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z3863⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z4587,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1373,(R (R (R Z5161 u84 84) u107 107) u117 117),Z1373,Z1373⟩,⟨Z2295,(R (R (R Z5713 u38 38) u102 102) u117 117),Z2295,Z2295⟩,⟨Z3352,(R Z6861 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z514,(R (R (R Z4827 u38 38) u76 76) u102 102),Z514,Z514⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5267 u38 38) u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z5960,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3547,(R Z7132 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4926 u38 38) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1819,(R Z5475 u107 107),Z1819,Z1819⟩,⟨Z2744,Z6272,Z2744,Z2744⟩,⟨Z3733,(R Z7596 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z1098 u30 30),Z5056,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2086 57),Z5593,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),Z6664,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5098 u84 84) u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2151,Z5626,Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6744,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4741 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u30 30),(R Z5213 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2345,(R (R Z5746 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3422,Z6892,Z3422,Z3422⟩⟩,⟨⟨Z621,(R (R (R Z4853 u38 38) u76 76) u102 102),Z621,Z621⟩,⟨(R u65 Z1694 65),Z5302,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,Z6036,Z2613,Z2613⟩,⟨Z3609,(R Z7250 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z4975 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1839,Z5515,Z1839,Z1839⟩,⟨(R u120 Z2920 120),Z6424,(R u120 Z2920 120),(R u120 Z2920 120)⟩,⟨Z3787,(R (R Z7761 u28 28) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4231,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 (R u87 Z1217 87) 120),(R Z5121 u84 84),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨Z2196,Z5664,Z2196,Z2196⟩,⟨(R u126 Z3208 126),Z6802,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4767 u76 76) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1536 126),Z5233,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2417,(R Z5779 u117 117),Z2417,Z2417⟩,⟨Z3452,Z6988,Z3452,Z3452⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4874 u76 76) u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1740,Z5433,Z1740,Z1740⟩,⟨Z2658,Z6120,Z2658,Z2658⟩,⟨Z3644,(R Z7502 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z973,(R Z4998 u117 117),Z973,Z973⟩,⟨Z1885,(R (R (R Z5538 u38 38) u102 102) u117 117),Z1885,Z1885⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6496 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z3830,(R Z7828 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4515 u38 38) u102 102),Z158,Z158⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R Z5144 u38 38) u84 84) u102 102) u117 117),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2257,Z5696,Z2257,Z2257⟩,⟨Z3319,(R Z6840 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z473,(R (R Z4809 u76 76) u117 117),Z473,Z473⟩,⟨(R u87 Z1581 87),Z5252,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨Z2507,(R (R Z5813 u107 107) u117 117),Z2507,Z2507⟩,⟨Z3519,Z7091,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R (R Z5456 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2682,Z6208,Z2682,Z2682⟩,⟨Z3708,(R Z7578 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z1046 u23 23),(R Z5021 u107 107),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u7 Z1992 7),(R Z5573 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6584,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4627,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1386,(R Z5167 u84 84),Z1386,Z1386⟩,⟨Z2300,(R (R (R Z5719 u38 38) u102 102) u107 107),Z2300,Z2300⟩,⟨Z3359,Z6868,Z3359,Z3359⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z4832 u76 76),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨Z1637,(R Z5273 u117 117),Z1637,Z1637⟩,⟨Z2566,Z5980,Z2566,Z2566⟩,⟨Z3564,Z7147,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),Z4931,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5480 u107 107),Z1823,Z1823⟩,⟨(R u62 Z2781 62),Z6352,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3739,(R Z7616 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z1112,(R Z5061 u84 84),Z1112,Z1112⟩,⟨(R u57 Z2097 57),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z6688,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4007 u38 38) u76 76) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4055,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1121,(R Z5068 u84 84),Z1121,Z1121⟩,⟨(R u121 Z2115 121),(R (R Z5606 u38 38) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6713,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z272 u38 38),Z4687,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1392,(R Z5181 u84 84),Z1392,Z1392⟩,⟨Z2310,(R (R Z5726 u38 38) u102 102),Z2310,Z2310⟩,⟨Z3380,(R Z6876 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z550,(R Z4839 u76 76),Z550,Z550⟩,⟨(R u80 Z1649 80),(R Z5280 u107 107),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2579,Z6000,Z2579,Z2579⟩,⟨Z3572,(R Z7156 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u26 Z873 26),Z4954,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1828,Z5487,Z1828,Z1828⟩,⟨Z2825,(R Z6364 u28 28),Z2825,Z2825⟩,⟨Z3756,(R Z7696 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4165 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5107 u84 84),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2161 u58 58),(R Z5649 u117 117),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4747 u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1479,Z5220,Z1479,Z1479⟩,⟨(R u62 Z2358 62),(R Z5755 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3430,Z6897,Z3430,Z3430⟩⟩,⟨⟨Z635,(R (R Z4859 u76 76) u107 107),Z635,Z635⟩,⟨(R u65 Z1704 65),Z5312,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2623,Z6060,Z2623,Z2623⟩,⟨Z3615,(R Z7288 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z917,(R Z4982 u107 107),Z917,Z917⟩,⟨Z1849,Z5524,Z1849,Z1849⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z6448,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,⟨Z3801,Z7799,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5128 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2212,Z5671,Z2212,Z2212⟩,⟨Z3231,Z6811,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4775 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5238 u107 107),Z1553,Z1553⟩,⟨(R u112 Z2430 112),(R Z5790 u107 107),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3495,Z7039,Z3495,Z3495⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4890 u76 76) u117 117),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1754,(R Z5439 u117 117),Z1754,Z1754⟩,⟨(R Z2663 u116 116),Z6144,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3656,(R Z7525 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z982,(R (R Z5006 u38 38) u102 102),Z982,Z982⟩,⟨Z1897,Z5545,Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z6524,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z3841⟩⟩,⟨⟨⟨Z164,(R (R Z4547 u38 38) u102 102),Z164,Z164⟩,⟨Z1359,(R Z5151 u84 84),Z1359,Z1359⟩,⟨(R Z2267 u48 48),(R Z5703 u117 117),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3326,(R Z6847 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4817 u76 76) u107 107),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u87 Z1590 87),(R (R Z5258 u38 38) u102 102),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u57 Z2521 57),(R Z5833 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3527,(R Z7105 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),(R Z4916 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z5464 u107 107),Z1791,Z1791⟩,⟨Z2723,Z6240,Z2723,Z2723⟩,⟨Z3716,(R Z7589 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z1076,Z5030,Z1076,Z1076⟩,⟨Z2030,(R Z5583 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z6614,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4083,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1126,(R Z5088 u84 84),Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z5611,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,Z6734,Z3107,Z3107⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4733 u76 76) u84 84),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5189 u84 84) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2320,(R (R Z5731 u38 38) u102 102),Z2320,Z2320⟩,⟨Z3386,Z6884,Z3386,Z3386⟩⟩,⟨⟨(R Z570 u28 28),(R Z4844 u76 76),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u1 Z1666 1),Z5287,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2585 u58 58),Z6014,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3589,Z7204,Z3589,Z3589⟩⟩,⟨⟨(R u26 Z881 26),Z4961,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1832,Z5502,Z1832,Z1832⟩,⟨(R (R Z2848 u23 23) u56 56),Z6400,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨Z3776,(R (R Z7746 u28 28) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4187 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1194,(R Z5113 u84 84),Z1194,Z1194⟩,⟨Z2177,(R (R Z5655 u38 38) u102 102),Z2177,Z2177⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6774,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4756 u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1495,(R (R Z5224 u38 38) u102 102),Z1495,Z1495⟩,⟨(R u126 Z2384 126),Z5762,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3441,Z6903,Z3441,Z3441⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4864 u76 76) u117 117),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1720,Z5421,Z1720,Z1720⟩,⟨Z2632,Z6092,Z2632,Z2632⟩,⟨Z3621,(R Z7375 u116 116),Z3621,Z3621⟩⟩,⟨⟨(R Z940 u23 23),(R Z4987 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1857,Z5530,Z1857,Z1857⟩,⟨(R u57 Z2941 57),Z6468,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3808,Z7808,Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z87,Z4391,Z87,Z87⟩,⟨(R u121 Z1276 121),(R Z5136 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2244,(R (R Z5676 u107 107) u117 117),Z2244,Z2244⟩,⟨Z3256,Z6818,Z3256,Z3256⟩⟩,⟨⟨(R u26 Z446 26),(R (R Z4780 u76 76) u117 117),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1563,(R Z5243 u117 117),Z1563,Z1563⟩,⟨(R u112 (R u80 Z2487 80) 112),(R Z5795 u107 107),(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3503,Z7049,Z3503,Z3503⟩⟩,⟨⟨Z684,(R (R Z4900 u76 76) u117 117),Z684,Z684⟩,⟨(R Z1761 u102 102),Z5446,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2669,Z6172,Z2669,Z2669⟩,⟨Z3665,Z7532,Z3665,Z3665⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z5011 u38 38) u102 102),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5553 u107 107),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6554 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z3860⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z4567,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨(R Z1365 u28 28),(R (R Z5157 u84 84) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,(R (R Z5709 u38 38) u102 102),Z2282,Z2282⟩,⟨Z3339,Z6858,Z3339,Z3339⟩⟩,⟨⟨Z499,(R (R Z4822 u76 76) u117 117),Z499,Z499⟩,⟨(R Z1602 u79 79),(R (R Z5263 u38 38) u102 102),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u121 Z2541 121),(R Z5865 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3534,(R Z7126 u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z814 1),Z4922,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5471,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2738,(R Z6256 u28 28),Z2738,Z2738⟩,⟨Z3725,(R Z7593 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z1082,(R Z5043 u117 117),Z1082,Z1082⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5589 u107 107),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3030 57),Z6644,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4107 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5092 u84 84),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2143,(R Z5617 u107 107),Z2143,Z2143⟩,⟨(R (R Z3123 u116 116) u128 128),Z6740,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4738 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5210,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2336,(R (R Z5742 u38 38) u102 102),Z2336,Z2336⟩,⟨Z3413,Z6889,Z3413,Z3413⟩⟩,⟨⟨Z609,(R (R (R Z4849 u38 38) u76 76) u102 102),Z609,Z609⟩,⟨Z1680,Z5298,Z1680,Z1680⟩,⟨(R Z2610 u116 116),Z6028,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3595,Z7223,Z3595,Z3595⟩⟩,⟨⟨Z897,Z4971,Z897,Z897⟩,⟨Z1836,(R (R Z5510 u38 38) u102 102),Z1836,Z1836⟩,⟨(R u120 (R u87 Z2858 87) 120),(R Z6411 u28 28),(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,⟨Z3783,(R Z7755 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4215,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5117 u84 84),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2187,(R (R Z5661 u38 38) u102 102),Z2187,Z2187⟩,⟨(R u126 Z3204 126),Z6795,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4763 u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1499,Z5229,Z1499,Z1499⟩,⟨Z2401,(R Z5775 u117 117),Z2401,Z2401⟩,⟨Z3447,(R Z6961 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z657,(R (R Z4870 u76 76) u107 107),Z657,Z657⟩,⟨(R Z1735 u38 38),Z5430,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2651,Z6114,Z2651,Z2651⟩,⟨Z3637,(R Z7491 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u87 Z961 87),Z4994,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z1869 u116 116),(R (R Z5534 u38 38) u102 102),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u57 Z2945 57),Z6484,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3823,(R Z7815 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4419,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5140 u38 38) u84 84) u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2251,Z5682,Z2251,Z2251⟩,⟨(R Z3261 u128 128),Z6835,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u26 Z456 26),(R Z4803 u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1578 u23 23),Z5248,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u112 (R u80 Z2495 80) 112),(R (R Z5807 u107 107) u117 117),(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3512,Z7087,Z3512,Z3512⟩⟩,⟨⟨(R u80 Z692 80),(R Z4907 u84 84),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1768,Z5453,Z1768,Z1768⟩,⟨Z2676,Z6192,Z2676,Z2676⟩,⟨Z3696,(R Z7550 u116 116),Z3696,Z3696⟩⟩,⟨⟨Z1030,Z5016,Z1030,Z1030⟩,⟨(R u7 Z1986 7),(R Z5562 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6572,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4603 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R (R Z5163 u84 84) u107 107),Z1375,Z1375⟩,⟨Z2296,(R (R Z5715 u38 38) u102 102),Z2296,Z2296⟩,⟨Z3353,Z6864,Z3353,Z3353⟩⟩,⟨⟨Z515,(R Z4828 u76 76),Z515,Z515⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5268 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2560,Z5964,Z2560,Z2560⟩,⟨Z3550,(R Z7133 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),Z4927,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1820,(R Z5476 u107 107),Z1820,Z1820⟩,⟨Z2745,Z6284,Z2745,Z2745⟩,⟨Z3735,Z7605,Z3735,Z3735⟩⟩,⟨⟨(R Z1101 u30 30),(R Z5058 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),Z5596,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z6668 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4137 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R Z5101 u84 84),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2154,Z5627,Z2154,Z2154⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6746 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4742 u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),Z5214,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2346,(R (R (R Z5748 u38 38) u102 102) u117 117),Z2346,Z2346⟩,⟨Z3424,Z6893,Z3424,Z3424⟩⟩,⟨⟨Z623,(R (R (R Z4854 u38 38) u76 76) u102 102),Z623,Z623⟩,⟨(R u65 Z1698 65),Z5305,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2617,Z6040,Z2617,Z2617⟩,⟨Z3610,(R Z7252 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R Z913 u84 84),Z4977,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1842,(R Z5517 u117 117),Z1842,Z1842⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6428,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,⟨Z3789,(R (R Z7764 u28 28) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4239 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 Z1223 120),(R Z5122 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2198,Z5666,Z2198,Z2198⟩,⟨(R u126 Z3209 126),(R Z6804 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4771 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1541 126),Z5234,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2418,Z5782,Z2418,Z2418⟩,⟨Z3454,(R Z6997 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4875 u76 76) u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1741,(R Z5434 u107 107),Z1741,Z1741⟩,⟨Z2659,Z6124,Z2659,Z2659⟩,⟨Z3645,Z7508,Z3645,Z3645⟩⟩,⟨⟨Z974,Z5000,Z974,Z974⟩,⟨Z1888,(R (R Z5540 u38 38) u102 102),Z1888,Z1888⟩,⟨(R u121 Z2949 121),Z6500,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3833,(R Z7835 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4523 u38 38) u102 102),Z159,Z159⟩,⟨Z1341,(R (R (R Z5146 u38 38) u84 84) u102 102),Z1341,Z1341⟩,⟨Z2258,Z5697,Z2258,Z2258⟩,⟨Z3321,(R Z6841 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z484,(R Z4811 u76 76),Z484,Z484⟩,⟨Z1583,Z5253,Z1583,Z1583⟩,⟨(R u57 Z2509 57),(R Z5816 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z7093 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z719 7),(R Z4911 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R (R Z5458 u38 38) u102 102),Z1787,Z1787⟩,⟨Z2686,Z6212,Z2686,Z2686⟩,⟨Z3710,Z7581,Z3710,Z3710⟩⟩,⟨⟨(R Z1049 u23 23),(R Z5023 u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1993 7),Z5576,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6592,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z3874⟩⟩,⟨⟨⟨Z247,(R Z4635 u117 117),Z247,Z247⟩,⟨Z1388,(R (R Z5168 u84 84) u117 117),Z1388,Z1388⟩,⟨Z2302,(R (R (R Z5720 u38 38) u102 102) u107 107),Z2302,Z2302⟩,⟨Z3372,Z6869,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4833 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u80 Z1638 80),Z5275,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2567,Z5984,Z2567,Z2567⟩,⟨Z3566,Z7148,Z3566,Z3566⟩⟩,⟨⟨Z859,Z4932,Z859,Z859⟩,⟨Z1824,Z5482,Z1824,Z1824⟩,⟨(R u62 Z2790 62),Z6356,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3741,Z7639,Z3741,Z3741⟩⟩,⟨⟨Z1113,(R (R (R Z5062 u38 38) u84 84) u102 102),Z1113,Z1113⟩,⟨(R u57 Z2099 57),(R (R Z5600 u38 38) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3055 121),(R Z6694 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R Z4015 u76 76) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30536 ok30536)
