import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s32854 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053967666459263076) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 8486457146985404858440) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 7969714097152671875092) (lf 1646665) (lf 1646665)) (node (lf 131407076245678) (lf 936859785918808138) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269899) (lf 1026906484464451612) (lf 1269899) (lf 1269899)) (node (lf 58827831861283) (lf 126452293746774) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 1071957876451164182) (lf 14027448519) (lf 14027448519)) (lf 3260687)) (node (node (lf 14026940553) (lf 8486403092794760036404) (lf 14026940553) (lf 14026940553)) (node (lf 3959857203) (lf 7305631303900850290696) (lf 3959857203) (lf 3959857203)) (node (lf 5973401673) (lf 7674737335355692335136) (lf 5973401673) (lf 5973401673)) (lf 1035913683047514123)) (node (node (lf 120407194837147) (lf 100063075024950) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155389082) (lf 828743704692031500) (lf 104466155389082) (lf 104466155389082)) (node (lf 1892455) (lf 8781442906086034505770) (lf 1892455) (lf 1892455)) (lf 102263037575179))) (node (node (node (lf 1204359) (lf 128651921129578) (lf 1204359) (lf 1204359)) (node (lf 125905692565667) (lf 8634112164368642523208) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614601) (lf 891817189756682260) (lf 114912455614601) (lf 114912455614601)) (node (lf 64877763379250) (lf 936857581124190278) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112710479093893) (lf 8412535047308448284716) (lf 112710479093893) (lf 112710479093893)) (node (lf 8633913990596238000266) (lf 1035953266137808996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 101553901283135817486237712) (lf 8191291199919214952470) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3227943)) (node (node (lf 14161240211) (lf 98964100268084) (lf 14161240211) (lf 14161240211)) (node (lf 3557064724) (lf 828755799051681800) (lf 3557064724) (lf 3557064724)) (node (lf 122610245001371) (lf 828755800930730020) (lf 122610245001371) (lf 122610245001371)) (lf 94567060668460)) (node (node (lf 15944730714125) (lf 100064014762038) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 855768600991186956) (lf 1630403) (lf 1630403)) (node (lf 1108016365720846534) (lf 104465954111536) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 9060679744))) (node (node (node (lf 2483200005) (lf 8043591149838238384156) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 1035940072535146572) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 6125012669280108625942) (lf 120410282221763) (lf 120410282221763)) (lf 7986798679)) (node (node (lf 1187979) (lf 954857687056285740) (lf 1187979) (lf 1187979)) (node (lf 96768634470540) (lf 6051162634893771505672) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107586627) (lf 7453277323980437848090) (lf 6107586627) (lf 6107586627)) (lf 3211591)) (node (node (lf 954848892909928580) (lf 98964503199796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091763) (lf 891817188951375880) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967054497) (lf 7969903257133114802212) (lf 14967054497) (lf 14967054497)) (lf 1053941278180196404)) (node (node (lf 2214846491) (lf 1035930176393625658) (lf 2214846491) (lf 2214846491)) (node (lf 15369609417) (lf 7453250294686092181516) (lf 15369609417) (lf 15369609417)) (node (lf 13282160193960349040712) (lf 909823888732012592) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1035940073810214988))) (node (node (node (lf 1122439) (lf 8486403079600620503068) (lf 1122439) (lf 1122439)) (node (lf 12416589989) (lf 1035944470581657684) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082829) (lf 7969741119849947774998) (lf 114912724082829) (lf 114912724082829)) (lf 3252619)) (node (node (lf 1140957193) (lf 8043600170231632674868) (lf 1140957193) (lf 1140957193)) (node (lf 16040452267) (lf 666607518621007880) (lf 16040452267) (lf 16040452267)) (node (lf 14295916693) (lf 7674638256163890004000) (lf 14295916693) (lf 14295916693)) (lf 3342697)) (node (node (lf 1543675913) (lf 8412616117599299239990) (lf 1543675913) (lf 1543675913)) (node (lf 9076653868811560468630) (lf 909801898499457032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 101166210678822) (lf 15369789635) (lf 15369789635)) (lf 100064618807350)) (node (node (lf 8191210140627843104918) (lf 8053768256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 43435608825923) (lf 909804097522712588) (lf 43435608825923) (lf 43435608825923)) (node (lf 129207784521898) (lf 936859785516154954) (lf 129207784521898) (lf 129207784521898)) (lf 8053768199)))) (node (node (node (node (lf 548869) (lf 125353654681700) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1035937872303800392) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745223) (lf 7453232284685629177876) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856716849) (lf 1071967774740168778) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 42333143932933) (lf 1035913684256079900) (lf 42333143932933) (lf 42333143932933)) (node (lf 102816082665643) (lf 8053981270) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 972881983183716374) (lf 14966972619) (lf 14966972619)) (lf 3277079)) (node (node (lf 7674638256168252833928) (lf 7822338320538517733428) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550840499) (lf 720650714149552136) (lf 12550840499) (lf 12550840499)) (node (lf 8120901717) (lf 7674755349754201849888) (lf 8120901717) (lf 8120901717)) (lf 85771236081692)) (node (node (lf 102815008776339) (lf 981884781841825846) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309471) (lf 7674512144379207122956) (lf 105015911309471) (lf 105015911309471)) (node (lf 56631493189671) (lf 909831589742592042) (lf 56631493189671) (lf 56631493189671)) (lf 116557561364544))) (node (node (node (lf 1335435) (lf 8053981195) (lf 1335435) (lf 1335435)) (node (lf 15369347237) (lf 1053952271484534856) (lf 15369347237) (lf 15369347237)) (node (lf 14564270217) (lf 104463537602580) (lf 14564270217) (lf 14564270217)) (node (lf 1859795) (lf 999907975907491910) (lf 1859795) (lf 1859795))) (node (node (lf 7526974222789667537028) (lf 94565516705836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 1053967665184194660) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912858317001) (lf 1071939182069088278) (lf 114912858317001) (lf 114912858317001)) (lf 3162411)) (node (node (lf 3557007381) (lf 981883682867068980) (lf 3557007381) (lf 3557007381)) (node (lf 101716973625493) (lf 7453277314084833198088) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489179290) (lf 828759099465662500) (lf 122060489179290) (lf 122060489179290)) (lf 837768496066019380)) (node (node (lf 15944663597068) (lf 102263037624378) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624729795) (lf 855771899526119436) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720617126) (lf 101166881767472) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 954873081494143048))) (node (node (node (lf 1122437) (lf 810733702887145500) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 1035944469373567060) (lf 15503515811) (lf 15503515811)) (node (lf 129207314800843) (lf 828750302432985110) (lf 129207314800843) (lf 129207314800843)) (lf 16577773750)) (node (node (lf 1695889) (lf 981879285223211052) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 7453115184498247565320) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 909831588668850202) (lf 14295916691) (lf 14295916691)) (lf 3342663)) (node (node (lf 954862087519248516) (lf 837769594302578742) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505339063) (lf 999903580008464392) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777873) (lf 855777398829170726) (lf 1777873) (lf 1777873)) (lf 98965107179572)) (node (node (lf 6375596059) (lf 102263038017594) (lf 6375596059) (lf 6375596059)) (node (lf 15369576581) (lf 792710507210866700) (lf 15369576581) (lf 15369576581)) (node (lf 58830516477995) (lf 8781623053369664536624) (lf 58830516477995) (lf 58830516477995)) (lf 1026937272601968724))) (node (node (node (lf 1122313) (lf 8043735265026314502172) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 116556689178708) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 828759098526138390) (lf 1695823) (lf 1695823)) (lf 3227913)) (node (node (lf 2214731785) (lf 819754096684089396) (lf 2214731785) (lf 2214731785)) (node (lf 8781505959783715651750) (lf 855766401699463176) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 891813892027105312) (lf 52232775720983) (lf 52232775720983)) (lf 3309935)) (node (node (lf 5972877321) (lf 900819989488533558) (lf 5972877321) (lf 5972877321)) (node (lf 32439015923739) (lf 936823496263729160) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007331) (lf 972881984257458214) (lf 15504007331) (lf 15504007331)) (lf 102263910039610)) (node (node (lf 4362346525) (lf 119854821228608) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 7453160227091591118868) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574827) (lf 114361558171728) (lf 69826572574827) (lf 69826572574827)) (lf 9060728918)))) (node (node (node (node (lf 548899) (lf 126452897808486) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 109959619199048) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 7453277320681902964756) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129789599792) (lf 118760007336024) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 81000834017446539126980612) (lf 85770363666460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167038635) (lf 1026940569861783642) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040845519) (lf 7969885235038023893014) (lf 16040845519) (lf 16040845519)) (lf 3244315)) (node (node (lf 10134659219) (lf 8412670159695316156468) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 7453223270889304653832) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 8781559994178788212768) (lf 1794139) (lf 1794139)) (lf 94567328645164)) (node (node (lf 6862900449933387776138) (lf 1026920778115612726) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 8781316788803793485836) (lf 105015844126878) (lf 105015844126878)) (node (lf 4353927054535982596134) (lf 1071961176328224810) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 125353386082368))) (node (node (node (lf 1597603) (lf 9060728952) (lf 1597603) (lf 1597603)) (node (lf 99517413499013) (lf 109959619412040) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 7674755343157132083220) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023543) (lf 8781587038866296668234) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 8043681230626878980140) (lf 385041) (lf 385041)) (node (lf 26391299309580) (lf 1053968764695822438) (lf 26391299309580) (lf 26391299309580)) (node (lf 114912724066449) (lf 855771900465643546) (lf 114912724066449) (lf 114912724066449)) (lf 3309867)) (node (node (lf 99516339626131) (lf 1026919679140855860) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517749035156) (lf 104465953783816) (lf 99517749035156) (lf 99517749035156)) (node (lf 52232909938767) (lf 104465954013220) (lf 52232909938767) (lf 52232909938767)) (lf 918833289358835764)) (node (node (lf 86322065875085) (lf 918836586618650682) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 855774098549407756) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 972881984928546864) (lf 57731273498697) (lf 57731273498697)) (lf 1026930675532202056))) (node (node (node (lf 11074183301) (lf 7822239228152575868956) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 116556688965716) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 720658410730946582) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121024600)) (node (node (lf 1302663) (lf 1035922480349102124) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 6124985639985762959368) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 7969732118148251156512) (lf 1744981) (lf 1744981)) (lf 3342667)) (node (node (lf 5838921751) (lf 981884780365217846) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 7674737322161552801800) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060287901856) (lf 7453277330577507614758) (lf 122060287901856) (lf 122060287901856)) (lf 837769590141796363)) (node (node (lf 12819112095) (lf 112158239719488) (lf 12819112095) (lf 12819112095)) (node (lf 15369674885) (lf 972878683977744396) (lf 15369674885) (lf 15369674885)) (node (lf 58830449360938) (lf 118760007991384) (lf 58830449360938) (lf 58830449360938)) (lf 116557293224020))) (node (node (node (lf 13490069641) (lf 954848890963263516) (lf 13490069641) (lf 13490069641)) (node (lf 101166882259080) (lf 119855223881814) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449747535) (lf 8781442895090918227990) (lf 7449747535) (lf 7449747535)) (lf 3178765)) (node (node (lf 5436088337) (lf 954862082686713908) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446929) (lf 7969669054559328321544) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232641372183) (lf 101165808025632) (lf 52232641372183) (lf 52232641372183)) (lf 3219847)) (node (node (lf 5972959241) (lf 954863182332723254) (lf 5972959241) (lf 5972959241)) (node (lf 32438948806682) (lf 1071931485487693832) (lf 32438948806682) (lf 32438948806682)) (node (lf 1876069) (lf 7969903258232626429990) (lf 1876069) (lf 1876069)) (lf 1035930175722176523)) (node (node (lf 10805813393) (lf 126451891093568) (lf 10805813393) (lf 10805813393)) (node (lf 127007083520195) (lf 6272586620770541846548) (lf 127007083520195) (lf 127007083520195)) (node (lf 110621361578709332567834670) (lf 1071975470918910040) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 1035947770123173978)))) (node (node (node (node (lf 1204357) (lf 126453166309478) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 8634103157169387765832) (lf 11611185315) (lf 11611185315)) (node (lf 14027399367) (lf 909828289731313684) (lf 14027399367) (lf 14027399367)) (node (lf 974899) (lf 7674755370644922777670) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 810742498980167724) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167022243) (lf 1053962167626055770) (lf 129205167022243) (lf 129205167022243)) (node (lf 62127843434569) (lf 7969903249436533407766) (lf 62127843434569) (lf 62127843434569)) (lf 3195173)) (node (node (lf 10403111059) (lf 954862085505450036) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 7305658325498614562824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51683154083866) (lf 1071944679627227168) (lf 51683154083866) (lf 51683154083866)) (lf 1053936880133685292)) (node (node (lf 8043618172539877081226) (lf 1035927977907241014) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 532512) (lf 7453160222693544607756) (lf 532512) (lf 532512)) (node (lf 135805726941383) (lf 7969903260431649685546) (lf 135805726941383) (lf 135805726941383)) (lf 128652189450304))) (node (node (node (lf 1409359877) (lf 774704905331245084) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8486529206778466173004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 8781559987581718446100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147447) (lf 1071971067906293840) (lf 8121147447) (lf 8121147447))) (node (node (lf 385055) (lf 900814491930394668) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 128650914431082) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 855775199000576026) (lf 1728595) (lf 1728595)) (lf 3309873)) (node (node (lf 117108525670533) (lf 1035926878798266420) (lf 117108525670533) (lf 117108525670533)) (node (lf 64874877435942) (lf 972878683709308936) (lf 64874877435942) (lf 64874877435942)) (node (lf 14967070879) (lf 972881984123240484) (lf 14967070879) (lf 14967070879)) (lf 1026919677798285323)) (node (node (lf 87971467575436) (lf 981886981401952314) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295867587) (lf 855775198061051916) (lf 14295867587) (lf 14295867587)) (node (lf 66528037642341) (lf 8781541988576371720240) (lf 66528037642341) (lf 66528037642341)) (lf 109960223457352))) (node (node (node (lf 73735) (lf 837755300114546716) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 1026937270790029396) (lf 11208532105) (lf 11208532105)) (node (lf 5369339978) (lf 7969732112650693017622) (lf 5369339978) (lf 5369339978)) (lf 8523726942)) (node (node (lf 1695903) (lf 94566456688684) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 7305577260705321746440) (lf 12819243183) (lf 12819243183)) (node (lf 5704925204) (lf 855777398426517536) (lf 5704925204) (lf 5704925204)) (lf 3293521)) (node (node (lf 100065692762246) (lf 100064014368822) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651925158) (lf 8781541966586139164680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778806339) (lf 909828290939273254) (lf 6778806339) (lf 6778806339)) (lf 1026920777309929483)) (node (node (lf 14966579355) (lf 116556286296128) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276696379524) (lf 104463000731660) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 129207851638955) (lf 936857586492899398) (lf 129207851638955) (lf 129207851638955)) (lf 126452897726550))) (node (node (node (lf 221195) (lf 8486484144393913319452) (lf 221195) (lf 221195)) (node (lf 32438613270563) (lf 125352379449430) (lf 32438613270563) (lf 32438613270563)) (node (lf 6375989319) (lf 936849887629803542) (lf 6375989319) (lf 6375989319)) (lf 3326221)) (node (node (lf 11879456909) (lf 98964100087860) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 7305604282303086018568) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 972881983854805024) (lf 48934106603593) (lf 48934106603593)) (lf 85771235622940)) (node (node (lf 85232590831888008332066826) (lf 954863184077553718) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 6051198665889813790732) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778798116) (lf 828759099868315690) (lf 6778798116) (lf 6778798116)) (lf 102262098051083)) (node (node (lf 2885984291) (lf 918844282663174216) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 6272613642368306118676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407344877774) (lf 972886383914582086) (lf 131407344877774) (lf 131407344877774)) (lf 119854821228555))))) (node (node (node (node (node (lf 90117) (lf 125353386180708) (lf 90117) (lf 90117)) (node (lf 15235063971) (lf 954873079682203720) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 720657311219318804) (lf 48933703852103) (lf 48933703852103)) (node (lf 1076488969238724782) (lf 972888582937837642) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1400971) (lf 1026906485001322524) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 128650377510998) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 891817189890899990) (lf 14966989007) (lf 14966989007)) (lf 3293455)) (node (node (lf 11879587985) (lf 900818889037381684) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 7453205256490795139080) (lf 3557187603) (lf 3557187603)) (node (lf 8120901719) (lf 7969885240535582031904) (lf 8120901719) (lf 8120901719)) (lf 1035913685531148316)) (node (node (lf 102814874558611) (lf 100063611895862) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 855765302456254476) (lf 102816283967642) (lf 102816283967642)) (node (lf 61029942616135) (lf 909828291207708714) (lf 61029942616135) (lf 61029942616135)) (lf 109960223064128))) (node (node (node (lf 1335431) (lf 128650914381835) (lf 1335431) (lf 1335431)) (node (lf 125906229436579) (lf 1035937872975020104) (lf 125906229436579) (lf 125906229436579)) (node (lf 119310502125705) (lf 909831588266197012) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023651) (lf 8191327255104513048646) (lf 2023651) (lf 2023651))) (node (node (lf 112711552835717) (lf 819749697698054188) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 1035953266674679908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716465226540220432) (lf 936831192845123606) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 98964502921268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 855777396815904776) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 855777398694952996) (lf 120410684874907) (lf 120410684874907)) (lf 94566053412875)) (node (node (lf 18143888187405) (lf 100064014827574) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 7453178237092054122508) (lf 1663171) (lf 1663171)) (node (lf 1108016365720846502) (lf 909828291610361904) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 8053587979))) (node (node (node (lf 9463472261) (lf 8412526031313100505116) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 112158240014412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206375243971) (lf 828747003898052630) (lf 129206375243971) (lf 129206375243971)) (lf 7986798647)) (node (node (lf 1187975) (lf 94566053756972) (lf 1187975) (lf 1187975)) (node (lf 95119165653132) (lf 6272523563778688778248) (lf 95119165653132) (lf 95119165653132)) (node (lf 6107586579) (lf 8781442897289941483546) (lf 6107586579) (lf 6107586579)) (lf 3227975)) (node (node (lf 954862087519248530) (lf 7822257256844736544822) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107957911) (lf 909831587460890632) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827025) (lf 909817291662245924) (lf 1827025) (lf 1827025)) (lf 98963563118599)) (node (node (lf 2214846487) (lf 1035930176930496570) (lf 2214846487) (lf 2214846487)) (node (lf 13758963845) (lf 765688909446594572) (lf 13758963845) (lf 13758963845)) (node (lf 13282196226605860044872) (lf 8781560002974881234992) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 112159515082828))) (node (node (node (lf 1237127) (lf 900805694897848348) (lf 1237127) (lf 1237127)) (node (lf 11879620745) (lf 1035944470984310868) (lf 11879620745) (lf 11879620745)) (node (lf 13758980237) (lf 6494019608349008805910) (lf 13758980237) (lf 13758980237)) (lf 3318163)) (node (node (lf 2214731789) (lf 8412535051706494795828) (lf 2214731789) (lf 2214731789)) (node (lf 12819226791) (lf 8781316786604770230280) (lf 12819226791) (lf 12819226791)) (node (lf 14564368533) (lf 7969786161343779700768) (lf 14564368533) (lf 14564368533)) (lf 3162479)) (node (node (lf 5972877333) (lf 8486403093894271664182) (lf 5972877333) (lf 5972877333)) (node (lf 12416639157) (lf 8781559980984648679432) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 1071957877524906022) (lf 15369789603) (lf 15369789603)) (lf 100064887242806)) (node (node (lf 1318945) (lf 8456421440) (lf 1318945) (lf 1318945)) (node (lf 56629748359235) (lf 6493929535256949604372) (lf 56629748359235) (lf 56629748359235)) (node (lf 1071985919098699946) (lf 972888582535184458) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 9060679766)))) (node (node (node (node (lf 548871) (lf 125353386295396) (lf 548871) (lf 548871)) (node (lf 8338730055520019054755) (lf 1053952271081717832) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964745) (lf 855777397621211156) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129454063665) (lf 972891881472720976) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 42334217805837) (lf 1053928082765594652) (lf 42334217805837) (lf 42334217805837)) (node (lf 129204361732267) (lf 8456634454) (lf 129204361732267) (lf 129204361732267)) (node (lf 16040714443) (lf 999903580947988502) (lf 16040714443) (lf 16040714443)) (lf 3326231)) (node (node (lf 1204243) (lf 918833288083767348) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 6272631650169745866760) (lf 12148170915) (lf 12148170915)) (node (lf 8120901705) (lf 7969903254934091546656) (lf 8120901705) (lf 8120901705)) (lf 810742494416699403)) (node (node (lf 120407194820755) (lf 981884782378696758) (lf 120407194820755) (lf 120407194820755)) (node (lf 860289795624386718) (lf 7969660049559096819724) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808136231) (lf 972881984525893674) (lf 61029808136231) (lf 61029808136231)) (lf 9060401216))) (node (node (node (lf 1597579) (lf 9329115248) (lf 1597579) (lf 1597579)) (node (lf 12148056197) (lf 1053952272021405768) (lf 12148056197) (lf 12148056197)) (node (lf 119311039013001) (lf 7453376399873705295892) (lf 119311039013001) (lf 119311039013001)) (node (lf 1859763) (lf 1071965570348154950) (lf 1859763) (lf 1859763))) (node (node (lf 7527046280383705464964) (lf 94566053576748) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 125352379547748) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 6125039693076896153626) (lf 14027448525) (lf 14027448525)) (lf 3195179)) (node (node (lf 5704491029) (lf 981883683269722164) (lf 5704491029) (lf 5704491029)) (node (lf 101167217918116) (lf 7674638242969750470664) (lf 101167217918116) (lf 101167217918116)) (node (lf 120410617757850) (lf 855780697229885476) (lf 120410617757850) (lf 120410617757850)) (lf 98960341893131)) (node (node (lf 17594132365324) (lf 8486403096093294919738) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161600707) (lf 7453205258689818394636) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 1071957878195994672) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109960223178824))) (node (node (node (lf 10000375941) (lf 6863008536317934354460) (lf 10000375941) (lf 10000375941)) (node (lf 12282355879) (lf 1053958868151484500) (lf 12282355879) (lf 12282355879)) (node (lf 129207314768067) (lf 855771900197208086) (lf 129207314768067) (lf 129207314768067)) (lf 66528373178456)) (node (node (lf 1302667) (lf 8486529189186280128556) (lf 1302667) (lf 1302667)) (node (lf 3288719399) (lf 7969624018563054534664) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 7674755346455666966554) (lf 14698569923) (lf 14698569923)) (lf 3162443)) (node (node (lf 3691175955) (lf 900819985864589366) (lf 3691175955) (lf 3691175955)) (node (lf 101717107859607) (lf 104462732296200) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564335777) (lf 7453250308979743342630) (lf 14564335777) (lf 14564335777)) (lf 98964099989515)) (node (node (lf 6375596055) (lf 102263038083130) (lf 6375596055) (lf 6375596055)) (node (lf 15369674957) (lf 8781442889593360089100) (lf 15369674957) (lf 15369674957)) (node (lf 60480320979018) (lf 108864403341382) (lf 60480320979018) (lf 60480320979018)) (lf 1035944471588290644))) (node (node (node (lf 9740205138888510980100) (lf 8412670146501176623132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 116556689244244) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 855780696290361366) (lf 5436465227) (lf 5436465227)) (lf 3260681)) (node (node (lf 3288473609) (lf 837768494254080052) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 7305586267904576503816) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 909828290536620064) (lf 48934106488855) (lf 48934106488855)) (lf 3342703)) (node (node (lf 2214764553) (lf 7822338321638029361206) (lf 2214764553) (lf 2214764553)) (node (lf 3959832618) (lf 8191327221019652587528) (lf 3959832618) (lf 3959832618)) (node (lf 15772442819) (lf 104464745562150) (lf 15772442819) (lf 15772442819)) (lf 954865384912748602)) (node (node (lf 35736342732817) (lf 1035953265466703936) (lf 35736342732817) (lf 35736342732817)) (node (lf 98531217821735768226848774) (lf 7674521155976508391444) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826572574823) (lf 1071971072872398928) (lf 69826572574823) (lf 69826572574823)) (lf 8456421387)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166243942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 981894677983346760) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729796874249) (lf 7969786154746709934100) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129386946608) (lf 1071975471321563224) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 81000834017453136398098442) (lf 7379508371979579588652) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 102816082649251) (lf 1026940570264436826) (lf 102816082649251) (lf 102816082649251)) (node (lf 8781650092566125297862) (lf 8191246163922941165590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3277083)) (node (node (lf 10403094675) (lf 8486457135990288580660) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 7969732104954111623176) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905995) (lf 8191291205416773091360) (lf 52232909905995) (lf 52232909905995)) (lf 981879286095626284)) (node (node (lf 8043492070650799079562) (lf 1026920778652483638) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015575691422) (lf 6051207673089068548108) (lf 105015575691422) (lf 105015575691422)) (node (lf 131407143526599) (lf 7453376411968333201450) (lf 131407143526599) (lf 131407143526599)) (lf 125351036977163))) (node (node (node (lf 7158066364012550996100) (lf 8456699915) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 109959619477576) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 7969903248337021779988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 972888577166475338) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 8633977040986658373676) (lf 647185) (lf 647185)) (node (lf 24741830492172) (lf 126451891175526) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027432081) (lf 7453205266386399789082) (lf 14027432081) (lf 14027432081)) (lf 3178801)) (node (node (lf 117108525670547) (lf 1026919679543509044) (lf 117108525670547) (lf 117108525670547)) (node (lf 101167217803412) (lf 891813890416492552) (lf 101167217803412) (lf 101167217803412)) (node (lf 69825364451415) (lf 909828290805055524) (lf 69825364451415) (lf 69825364451415)) (lf 954862086377865268)) (node (node (lf 88521223348365) (lf 954865381355978810) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758963907) (lf 7453223273088327909388) (lf 13758963907) (lf 13758963907)) (node (lf 66528037642343) (lf 104465416650800) (lf 66528037642343) (lf 66528037642343)) (lf 1035937874518523976))) (node (node (node (lf 1220741) (lf 8412535038512355262492) (lf 1220741) (lf 1220741)) (node (lf 8486322024707295297670) (lf 981901275053113428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 6272631657866327261206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 69826908110942)) (node (node (lf 1433735) (lf 1053936878858616876) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 6493920521460625080328) (lf 7449468967) (lf 7449468967)) (node (lf 48933972369429) (lf 828753601639006240) (lf 48933972369429) (lf 48933972369429)) (lf 3178833)) (node (node (lf 84023517546408279781031942) (lf 1026920777310011446) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 7969885227341442498568) (lf 135802505322663) (lf 135802505322663)) (node (lf 1859683) (lf 8781442903887011250214) (lf 1859683) (lf 1859683)) (lf 100059853537291)) (node (node (lf 14966595743) (lf 116554004594752) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964864194) (lf 101164465848332) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 131407411962059) (lf 12752191592) (lf 131407411962059) (lf 131407411962059)) (lf 116557293273172))) (node (node (node (lf 900799099506311300) (lf 1026906483659030556) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1400875) (lf 1035953265466703958) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 104465953898518) (lf 5302214727) (lf 5302214727)) (lf 3195149)) (node (node (lf 5436219409) (lf 981883680853590068) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 675614717875765256) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 4353854988144777773126) (lf 1071957877122252832) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 9329115143)) (node (node (lf 1269787) (lf 8043735279319965663286) (lf 1269787) (lf 1269787)) (node (lf 32438948806682) (lf 5534689831825006821388) (lf 32438948806682) (lf 32438948806682)) (node (lf 57731139264549) (lf 909818391173873702) (lf 57731139264549) (lf 57731139264549)) (lf 1035930178205564986)) (node (node (lf 88521290514576) (lf 128650914381888) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007486189767) (lf 828747003763834900) (lf 127007486189767) (lf 127007486189767)) (node (lf 110620845065368920025317422) (lf 122058139566174) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035947767908483083)))) (node (node (node (node (lf 1335429) (lf 126452897923174) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 1026930673720262728) (lf 12148056227) (lf 12148056227)) (node (lf 14564270279) (lf 972878684514615316) (lf 14564270279) (lf 14564270279)) (node (lf 811091) (lf 7969903275824812474438) (lf 811091) (lf 811091))) (node (node (lf 112710479126669) (lf 7379517379178834346028) (lf 112710479126669) (lf 112710479126669)) (node (lf 6862972516324592599178) (lf 119854821408858) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843418185) (lf 8191264178321450680342) (lf 62127843418185) (lf 62127843418185)) (lf 3227941)) (node (node (lf 12013723795) (lf 1026919677798563892) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 7453232278088559411208) (lf 1482805) (lf 1482805)) (node (lf 50033282596890) (lf 828753601907441700) (lf 50033282596890) (lf 50033282596890)) (lf 94565516541959)) (node (node (lf 1286173) (lf 1035927978309894198) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 7969669056758351577100) (lf 4362469408) (lf 4362469408)) (node (lf 135805726941351) (lf 8191264189316566958122) (lf 135805726941351) (lf 135805726941351)) (lf 9060614208))) (node (node (node (lf 2483101701) (lf 774704905868115996) (lf 2483101701) (lf 2483101701)) (node (lf 1368103) (lf 1026932872743518284) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 7969930269934786052116) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800679) (lf 999917871512141912) (lf 8523800679) (lf 8523800679))) (node (node (lf 647199) (lf 918828887755554860) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 128651317149802) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 7453232287984164061210) (lf 5839167571) (lf 5839167571)) (lf 3326257)) (node (node (lf 117110136348821) (lf 1053941276905127988) (lf 117110136348821) (lf 117110136348821)) (node (lf 64874877435926) (lf 999900281473581064) (lf 64874877435926) (lf 64874877435926)) (node (lf 122610177917086) (lf 104464611344420) (lf 122610177917086) (lf 122610177917086)) (lf 1026919680415924276)) (node (node (lf 86321998758028) (lf 8486529196882861523002) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369609411) (lf 7453232280287582666764) (lf 15369609411) (lf 15369609411)) (node (lf 62129454227529) (lf 7674755358550294872112) (lf 62129454227529) (lf 62129454227529)) (lf 109960491892808))) (node (node (node (lf 188423) (lf 837755300651417628) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 1026937271326900308) (lf 12416589991) (lf 12416589991)) (node (lf 5167988748) (lf 828753600967917590) (lf 5167988748) (lf 5167988748)) (lf 3187075)) (node (node (lf 1695919) (lf 6863008549512073887796) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 7453151213295266594824) (lf 16040468655) (lf 16040468655)) (node (lf 5906276372) (lf 7453250305681208459296) (lf 5906276372) (lf 5906276372)) (lf 3342673)) (node (node (lf 100066162565254) (lf 7527172402059630149686) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653869361651925142) (lf 7674755336560062316552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181492323) (lf 936849888703545382) (lf 7181492323) (lf 7181492323)) (lf 1053942377691824182)) (node (node (lf 12819095703) (lf 116556688949312) (lf 12819095703) (lf 12819095703)) (node (lf 1026937276964814980) (lf 7674755338759085572108) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 130857656139978) (lf 972886383511928902) (lf 130857656139978) (lf 130857656139978)) (lf 126450683002891))) (node (node (node (lf 352267) (lf 981870488190664732) (lf 352267) (lf 352267)) (node (lf 58826892337187) (lf 125352782102614) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731143) (lf 972878684648833046) (lf 7449731143) (lf 7449731143)) (lf 3162383)) (node (node (lf 14026940557) (lf 7527172400960118521908) (lf 14026940557) (lf 14026940557)) (node (lf 97318457409680) (lf 7453178234893030866952) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882133) (lf 104464342908960) (lf 66526426882133) (lf 66526426882133)) (lf 900805696709787676)) (node (node (lf 85232590957989897410068490) (lf 954863184614424630) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 6124985642184786214924) (lf 102816351084699) (lf 102816351084699)) (node (lf 6980149284) (lf 855780697632538666) (lf 6980149284) (lf 6980149284)) (lf 102263910432826)) (node (node (lf 2886000675) (lf 918844283200045128) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 828750302298767380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407344877742) (lf 999907981678854214) (lf 131407344877742) (lf 131407344877742)) (lf 119856096542810))))) (node (node (node (node (node (lf 155653) (lf 125353654616164) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 954873080219074632) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 7453223277486374420500) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129856913489) (lf 999910180702109770) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1663115) (lf 1026906485403975708) (lf 1663115) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 128650914381910) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 909831588400414742) (lf 16040730831) (lf 16040730831)) (lf 3326223)) (node (node (lf 14027071633) (lf 900818889574252596) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 7674566185375712411656) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 8191246169420499304480) (lf 66526426865737) (lf 66526426865737)) (lf 85771236016156)) (node (node (lf 120407060603027) (lf 100064014549046) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 7305577262904345001996) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 61029942616103) (lf 972878685991010346) (lf 61029942616103) (lf 61029942616103)) (lf 112159514787904))) (node (node (node (lf 1597575) (lf 128652189565034) (lf 1597575) (lf 1597575)) (node (lf 12148121765) (lf 1035937873511891016) (lf 12148121765) (lf 12148121765)) (node (lf 14564335817) (lf 936853186030469140) (lf 14564335817) (lf 14564335817)) (node (lf 2023635) (lf 972886378143219782) (lf 2023635) (lf 2023635))) (node (node (lf 112711552966797) (lf 819749698234925100) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 1035953267077333092) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540187664) (lf 972859989864153110) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3309863)) (node (node (lf 1220629) (lf 8412697181293080428596) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 7453250292487068925960) (lf 101716973740181) (lf 101716973740181)) (node (lf 122060489244874) (lf 7453250307880231714852) (lf 122060489244874) (lf 122060489244874)) (lf 94567329103916)) (node (node (lf 17594132414484) (lf 102262098100282) (lf 17594132414484) (lf 17594132414484)) (node (lf 1728707) (lf 6272613637970259607564) (lf 1728707) (lf 1728707)) (node (lf 1071983720075411622) (lf 936849889374634032) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9329115200))) (node (node (node (lf 10000343173) (lf 8486313007608072929308) (lf 10000343173) (lf 10000343173)) (node (lf 11745419427) (lf 112158642733132) (lf 11745419427) (lf 11745419427)) (node (lf 129207314784459) (lf 7453178242589612261398) (lf 129207314784459) (lf 129207314784459)) (lf 7986667575)) (node (node (lf 1302673) (lf 94566456410156) (lf 1302673) (lf 1302673)) (node (lf 96768634421388) (lf 6493884492663606050824) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 909828290133966874) (lf 14698586323) (lf 14698586323)) (lf 3260743)) (node (node (lf 954862087049461892) (lf 8412553067204515938358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091751) (lf 936853185225162760) (lf 105015777091751) (lf 105015777091751)) (node (lf 14966988961) (lf 8781559996377811468324) (lf 14966988961) (lf 14966988961)) (lf 98963563118603)) (node (node (lf 6375612447) (lf 1053944575440011322) (lf 6375612447) (lf 6375612447)) (node (lf 15369674953) (lf 855780695619272716) (lf 15369674953) (lf 15369674953)) (node (lf 1925227) (lf 7969930285327948841008) (lf 1925227) (lf 1925227)) (lf 116557292945492))) (node (node (node (lf 1368199) (lf 900805695434719260) (lf 1368199) (lf 1368199)) (node (lf 12416491657) (lf 1053958869091172436) (lf 12416491657) (lf 12416491657)) (node (lf 14027432077) (lf 855777397755428886) (lf 14027432077) (lf 14027432077)) (lf 3178761)) (node (node (lf 3288473613) (lf 819754095744565300) (lf 3288473613) (lf 3288473613)) (node (lf 16040452263) (lf 6493929528659879837704) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 8781442900588476366880) (lf 118761551708308) (lf 118761551708308)) (lf 3244399)) (node (node (lf 2214780937) (lf 900819988549009462) (lf 2214780937) (lf 2214780937)) (node (lf 12416630964) (lf 7969930263337716285448) (lf 12416630964) (lf 12416630964)) (node (lf 15772475619) (lf 891817190964641830) (lf 15772475619) (lf 15772475619)) (lf 100064618856502)) (node (node (lf 35736342749213) (lf 1026940568519524416) (lf 35736342749213) (lf 35736342749213)) (node (lf 56630687899719) (lf 828744804740546580) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 111063023288394) (lf 1957999) (lf 1957999)) (lf 8053768203)))) (node (node (node (node (lf 286731) (lf 125352782102539) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 109958679674952) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7453250299084138692628) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129789796432) (lf 999913479236993104) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 80999653353768227677749252) (lf 85769960947740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102815948431523) (lf 8456699990) (lf 102815948431523) (lf 102815948431523)) (node (lf 14966972615) (lf 104463671820310) (lf 14966972615) (lf 14966972615)) (lf 3162395)) (node (node (lf 1812111379) (lf 954862082821095476) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 6493992579054663139336) (lf 12148170899) (lf 12148170899)) (node (lf 14564368585) (lf 8191264183819008819232) (lf 14564368585) (lf 14564368585)) (lf 810742500255236140)) (node (node (lf 120409073901723) (lf 981884782781349942) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015844192430) (lf 8191020978444014092300) (lf 105015844192430) (lf 105015844192430)) (node (lf 65427854647335) (lf 999903582290165802) (lf 65427854647335) (lf 65427854647335)) (lf 5771886603))) (node (node (node (lf 1335443) (lf 9060728944) (lf 1335443) (lf 1335443)) (node (lf 15369412773) (lf 1053952272424058952) (lf 15369412773) (lf 15369412773)) (node (lf 972891882211819656) (lf 7674737328758622568468) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1728691) (lf 7969930299621600002122) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 7527172396562072010796) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 125352782200932) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 6272613645666841002010) (lf 14027448521) (lf 14027448521)) (lf 3244331)) (node (node (lf 5704687637) (lf 8486529193584326639668) (lf 5704687637) (lf 5704687637)) (node (lf 101167217918100) (lf 7969786148149640167432) (lf 101167217918100) (lf 101167217918100)) (node (lf 999919527894007962) (lf 7453277329477995986980) (lf 999919527894007962) (lf 999919527894007962)) (lf 98965375156276)) (node (node (lf 88521223397525) (lf 900822187572265018) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 7969714092754625363980) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243941) (lf 891817191635730480) (lf 62129454243941) (lf 62129454243941)) (lf 109960491614280))) (node (node (node (lf 11074117765) (lf 819740898383806492) (lf 11074117765) (lf 11074117765)) (node (lf 15503581351) (lf 116555749441620) (lf 15503581351) (lf 15503581351)) (node (lf 8043708269824413548682) (lf 7453205264187376533526) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121139304)) (node (node (lf 1433739) (lf 1026915281094344748) (lf 1433739) (lf 1433739)) (node (lf 7449485359) (lf 5534689829625983565832) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 909811794104107034) (lf 14698569875) (lf 14698569875)) (lf 3195211)) (node (node (lf 3691241495) (lf 954863182198341686) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 1071961174046523400) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777825) (lf 8781415882289246978086) (lf 1777825) (lf 1777825)) (lf 98965375615028)) (node (node (lf 10805829787) (lf 109958679560256) (lf 10805829787) (lf 10805829787)) (node (lf 14295867525) (lf 104465953816588) (lf 14295867525) (lf 14295867525)) (node (lf 60480320978986) (lf 111063426596938) (lf 60480320978986) (lf 60480320978986)) (lf 1035944469373550603))) (node (node (node (lf 9731907717) (lf 8486457122796149047324) (lf 9731907717) (lf 9731907717)) (node (lf 101166211170440) (lf 1035947767908483158) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436465223) (lf 7453277321781414592534) (lf 5436465223) (lf 5436465223)) (lf 3293449)) (node (node (lf 5435957257) (lf 837768494790950964) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 7453160220494521352200) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470535) (lf 972878685319921696) (lf 52232641470535) (lf 52232641470535)) (lf 3252619)) (node (node (lf 5972959253) (lf 8412634131997808754742) (lf 5972959253) (lf 5972959253)) (node (lf 3959832602) (lf 972852293282758664) (lf 3959832602) (lf 3959832602)) (node (lf 15772442787) (lf 1071961176059789350) (lf 15772442787) (lf 15772442787)) (lf 981886982677020730)) (node (node (lf 10625612834976808796176) (lf 125352379449408) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768159698950) (lf 7969669061156398088212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897103) (lf 999917876880851032) (lf 62129856897103) (lf 62129856897103)) (lf 9329164374)))) (node (node (node (node (lf 1106053) (lf 126452897874022) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 981894678385999944) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745161) (lf 104465953882132) (lf 57730333745161) (lf 57730333745161)) (node (lf 974947) (lf 122058542219358) (lf 974947) (lf 974947))) (node (node (lf 81000834017453136196747268) (lf 7822230229749414133804) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204361715875) (lf 1035947768579670106) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712209) (lf 891795196571336726) (lf 1712209) (lf 1712209)) (lf 3326235)) (node (node (lf 12013707411) (lf 954862084565925940) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 828753600028393480) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 8781587015776552484896) (lf 52232909840411) (lf 52232909840411)) (lf 1026915279751708683)) (node (node (lf 8043618172539944263818) (lf 1026920779055136822) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 860289795624386718) (lf 6272568601973985820684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143526567) (lf 8781541985277836836906) (lf 131407143526567) (lf 131407143526567)) (lf 125353654517824))) (node (node (node (lf 1089541) (lf 9329164408) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 112158239801420) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291179273090748661770) (lf 8191264177221939052564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 972891875701358672) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 900814490990870572) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 126452293828710) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027399313) (lf 7453223280784909303834) (lf 14027399313) (lf 14027399313)) (lf 3211569)) (node (node (lf 117110136283283) (lf 1035926877858742324) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 909828288926007304) (lf 1499191) (lf 1499191)) (node (lf 12913148743045081579550) (lf 972878685588357156) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 98965106901044)) (node (node (lf 720662262378037388) (lf 954865383637680186) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295834819) (lf 738667311682322444) (lf 14295834819) (lf 14295834819)) (node (lf 62129454243913) (lf 1071961176730878000) (lf 62129454243913) (lf 62129454243913)) (lf 109960223391816))) (node (node (node (lf 1351813) (lf 819740901605031964) (lf 1351813) (lf 1351813)) (node (lf 11879637157) (lf 981901275455766612) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 6493992586751244533782) (lf 1679437) (lf 1679437)) (lf 8523792494)) (node (node (lf 1695879) (lf 94566053969964) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 828743704423596040) (lf 11879702699) (lf 11879702699)) (node (lf 5906276434) (lf 7453232291282698944544) (lf 5906276434) (lf 5906276434)) (lf 3211601)) (node (node (lf 819742003734659206) (lf 100063074844726) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802505322647) (lf 8191246156226359771144) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 104465954029606) (lf 6913040483) (lf 6913040483)) (lf 900819990360948790)) (node (node (lf 10671579287) (lf 1026937269984591936) (lf 10671579287) (lf 10671579287)) (node (lf 954875284611940484) (lf 909831587729326092) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 131407411962027) (lf 130854635896942) (lf 131407411962027) (lf 131407411962027)) (lf 125353386082390))) (node (node (node (lf 1138699) (lf 85769423863836) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 1053967664244621398) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989323) (lf 891813891356016662) (lf 6375989323) (lf 6375989323)) (lf 3244301)) (node (node (lf 9731940489) (lf 1026919677798383668) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 828747002958528520) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 4353854988144777773078) (lf 909831589071503392) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 810733704162213916)) (node (node (lf 50031738724379) (lf 8412670160794827784246) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 5682263784414951669772) (lf 105015911276715) (lf 105015911276715)) (node (lf 6980149346) (lf 8781559997477323096102) (lf 6980149346) (lf 6980149346)) (lf 1053944576715079738)) (node (node (lf 1335331) (lf 8053981248) (lf 1335331) (lf 1335331)) (node (lf 127007486173379) (lf 855768601528057876) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411994831) (lf 130854232637544) (lf 131407411994831) (lf 131407411994831)) (lf 1035947770391609434)))) (node (node (node (node (lf 1597573) (lf 126452293746699) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 1026930674257133640) (lf 15369281699) (lf 15369281699)) (node (lf 13490512009) (lf 999900282278887444) (lf 13490512009) (lf 13490512009)) (node (lf 811059) (lf 7969930297422576746566) (lf 811059) (lf 811059))) (node (node (lf 112711552868493) (lf 7822239236948668891180) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 119855224062042) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716465226540220488) (lf 909809595080851478) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3162407)) (node (node (lf 14161207443) (lf 1053941275965440052) (lf 14161207443) (lf 14161207443)) (node (lf 3557179428) (lf 8781397851398063046664) (lf 3557179428) (lf 3557179428)) (node (lf 122610245066955) (lf 855775199671664676) (lf 122610245066955) (lf 122610245066955)) (lf 94565516541963)) (node (node (lf 18143888236565) (lf 1053942376416755766) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 6272586616372495335436) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 909820590197129258) (lf 131407143297191) (lf 131407143297191)) (lf 7516717067))) (node (node (node (lf 1409392645) (lf 7379508363183486566428) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1026932873280389196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 936830093333495828) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523800663) (lf 8781650096957661364312) (lf 8523800663) (lf 8523800663))) (node (node (lf 647215) (lf 918828890037256236) (lf 647215) (lf 647215)) (node (lf 96768634470564) (lf 8456700016) (lf 96768634470564) (lf 96768634470564)) (node (lf 6107603027) (lf 7453250302382673575962) (lf 6107603027) (lf 6107603027)) (lf 3350935)) (node (node (lf 117110136283269) (lf 98964100481076) (lf 117110136283269) (lf 117110136283269)) (node (lf 531454995955236886) (lf 101164197412872) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14967054545) (lf 7453376408669798318116) (lf 14967054545) (lf 14967054545)) (lf 1035926877187244043)) (node (node (lf 87971467526284) (lf 1026922977138868282) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369674947) (lf 828755799320117260) (lf 15369674947) (lf 15369674947)) (node (lf 66527500738633) (lf 7969903263730184568880) (lf 66527500738633) (lf 66527500738633)) (lf 109960223506504))) (node (node (node (lf 319495) (lf 1026906483658850332) (lf 319495) (lf 319495)) (node (lf 11879637129) (lf 1026937271729553492) (lf 11879637129) (lf 11879637129)) (node (lf 5369339916) (lf 855775198732140566) (lf 5369339916) (lf 5369339916)) (lf 3195139)) (node (node (lf 7600842271574581133446) (lf 819754092523339828) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 7674512142180183867400) (lf 11745452199) (lf 11745452199)) (node (lf 14564368595) (lf 855780696961450016) (lf 14564368595) (lf 14564368595)) (lf 3318163)) (node (node (lf 819742003734659206) (lf 7822320307239519846454) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 7969903241739952013320) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504023779) (lf 972878685722574886) (lf 15504023779) (lf 15504023779)) (lf 100063074762763)) (node (node (lf 14966579351) (lf 125351037157440) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964864132) (lf 7969903243938975268876) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 130857656139946) (lf 108864000032838) (lf 130857656139946) (lf 130857656139946)) (lf 9060614230))) (node (node (node (lf 614411) (lf 981870488727535644) (lf 614411) (lf 614411)) (node (lf 58827831877675) (lf 126451354222678) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 999900282413105174) (lf 7449862223) (lf 7449862223)) (lf 3211535)) (node (node (lf 10805715081) (lf 7822320306140008218676) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 828750301493461000) (lf 1466419) (lf 1466419)) (node (lf 5973401685) (lf 1071961175657136160) (lf 5973401685) (lf 5973401685)) (lf 954848892238331932)) (node (node (lf 87421711769747) (lf 954863185017077814) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454634) (lf 6272559594774731063308) (lf 104466155454634) (lf 104466155454634)) (node (lf 15369789605) (lf 7453277332776530870314) (lf 15369789605) (lf 15369789605)) (lf 102262634921995)) (node (node (lf 11208532131) (lf 954873077937373256) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 855771900062990356) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1076488969238724782) (lf 108864402686022) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035953267681312868))))) (node (node (node (node (node (lf 286725) (lf 125353386246244) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1026930672914841672) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 828753600833699860) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856913457) (lf 111063425941578) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1155085) (lf 1035913683719208988) (lf 1155085) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 128651317035094) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 936853186164686870) (lf 13893198023) (lf 13893198023)) (lf 3227927)) (node (node (lf 14027202705) (lf 900818889976905780) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 7969714090555602108424) (lf 12282405043) (lf 12282405043)) (node (lf 5973385289) (lf 891800694129475616) (lf 5973385289) (lf 5973385289)) (lf 85769960259595)) (node (node (lf 120409073885339) (lf 8412697182392592056374) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911309487) (lf 7453151215494289850380) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273252903) (lf 101166479114282) (lf 57731273252903) (lf 57731273252903)) (lf 116557292929088))) (node (node (node (lf 1204363) (lf 9060679792) (lf 1204363) (lf 1204363)) (node (lf 11611185285) (lf 1035937873914544200) (lf 11611185285) (lf 11611185285)) (node (lf 14027399305) (lf 972881983049498644) (lf 14027399305) (lf 14027399305)) (node (lf 2023603) (lf 8781623065464292442182) (lf 2023603) (lf 2023603))) (node (node (lf 6346382602072256233604) (lf 837764096744439852) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 1053967664647323748) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716465226405969936) (lf 8781623039076013375510) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3326247)) (node (node (lf 29139004465171) (lf 981883682330198068) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 855780695350837256) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244826) (lf 765702103586127908) (lf 122060489244826) (lf 122060489244826)) (lf 94566456066059)) (node (node (lf 17594132414476) (lf 102262634971194) (lf 17594132414476) (lf 17594132414476)) (node (lf 1859779) (lf 828750301761896460) (lf 1859779) (lf 1859779)) (node (lf 1108012517094375590) (lf 972878686393663536) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 9060728896))) (node (node (node (lf 11074084997) (lf 810733702350274588) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 1026937269984608340) (lf 12282290339) (lf 12282290339)) (node (lf 129206509461699) (lf 6125039690877872898070) (lf 129206509461699) (lf 129206509461699)) (lf 16577781943)) (node (node (lf 1433745) (lf 981879284820557868) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 855760904141242376) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 972878684917268506) (lf 14295916739) (lf 14295916739)) (lf 3293511)) (node (node (lf 7822230220957683957892) (lf 837769593765707830) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 972881982244192264) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826977) (lf 828755801064947750) (lf 1826977) (lf 1826977)) (lf 98965375549492)) (node (node (lf 2080595991) (lf 102262635364410) (lf 2080595991) (lf 2080595991)) (node (lf 14295834757) (lf 7453277316283856453644) (lf 14295834757) (lf 14295834757)) (node (lf 61030076604459) (lf 972874283515314224) (lf 61030076604459) (lf 61030076604459)) (lf 116557561380948))) (node (node (node (lf 1630343) (lf 918820093944234012) (lf 1630343) (lf 1630343)) (node (lf 12416589961) (lf 116556286525524) (lf 12416589961) (lf 12416589961)) (node (lf 114362968260748) (lf 7453250300183650320406) (lf 114362968260748) (lf 114362968260748)) (lf 3211529)) (node (node (lf 5435957261) (lf 819754096281436212) (lf 5435957261) (lf 5435957261)) (node (lf 16040583343) (lf 828744803935240200) (lf 16040583343) (lf 16040583343)) (node (lf 52232775721031) (lf 104465953980448) (lf 52232775721031) (lf 52232775721031)) (lf 3285391)) (node (node (lf 5972959255) (lf 900819989085880374) (lf 5972959255) (lf 5972959255)) (node (lf 1531963) (lf 8191291192222633558024) (lf 1531963) (lf 1531963)) (node (lf 15504007363) (lf 909831589474156582) (lf 15504007363) (lf 15504007363)) (lf 100064014286859)) (node (node (lf 2214830097) (lf 119854284357696) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 855766402504769556) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929895) (lf 1071967774337515594) (lf 62129856929895) (lf 62129856929895)) (lf 9329115222)))) (node (node (node (node (lf 548875) (lf 1053968765970890854) (lf 548875) (lf 548875)) (node (lf 55528894275619) (lf 109959216545864) (lf 55528894275619) (lf 55528894275619)) (node (lf 57730333810761) (lf 855780696156143636) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129789796400) (lf 114361960824912) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 81000833945388945089052676) (lf 85770363600924) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204227498147) (lf 1026940569324912730) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 7453376400973216923670) (lf 16040714439) (lf 16040714439)) (lf 3195163)) (node (node (lf 1812127763) (lf 8043735278220454035508) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 855774098280972296) (lf 12550856883) (lf 12550856883)) (node (lf 14564360392) (lf 909815092638990368) (lf 14564360392) (lf 14564360392)) (lf 819749693805658123)) (node (node (lf 120409073868947) (lf 8486529194683838267446) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015844192414) (lf 666609717644263436) (lf 105015844192414) (lf 105015844192414)) (node (lf 4353927054535982596166) (lf 104465013997610) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 119856096297024))) (node (node (node (lf 1597587) (lf 8456634379) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 109959216758856) (lf 15369281669) (lf 15369281669)) (node (lf 1663051) (lf 891794097059708948) (lf 1663051) (lf 1663051)) (node (lf 135255098540210) (lf 936859780147445834) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 253969) (lf 900814489246040108) (lf 253969) (lf 253969)) (node (lf 26391299309604) (lf 125352782266468) (lf 26391299309604) (lf 26391299309604)) (node (lf 14027432137) (lf 828750302701420570) (lf 14027432137) (lf 14027432137)) (lf 3260715)) (node (node (lf 46732801187861) (lf 1026919678603984948) (lf 46732801187861) (lf 46732801187861)) (node (lf 828761849185206420) (lf 792708308187611144) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1826911) (lf 792723701350400036) (lf 1826911) (lf 1826911)) (lf 900818890849321012)) (node (node (lf 88521223397517) (lf 900822188109135930) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 828752500785184780) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 909831590145245232) (lf 66527500755045) (lf 66527500755045)) (lf 981894679258415176))) (node (node (node (lf 1155205) (lf 7379517370382741323804) (lf 1155205) (lf 1155205)) (node (lf 15503646887) (lf 116556286312532) (lf 15503646887) (lf 15503646887)) (node (lf 8634004080183119200394) (lf 7969714098252183502870) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8121139288)) (node (node (lf 1695883) (lf 1026915281496997932) (lf 1695883) (lf 1695883)) (node (lf 3154468903) (lf 5903624711100845686792) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 7453223284083444187168) (lf 981901281160872082) (lf 981901281160872082)) (lf 3244363)) (node (node (lf 5838725143) (lf 100061330014262) (lf 5838725143) (lf 5838725143)) (node (lf 105015642841239) (lf 7453376393276635529224) (lf 105015642841239) (lf 105015642841239)) (node (lf 1712289) (lf 828759099599880230) (lf 1712289) (lf 1712289)) (lf 98964502642699)) (node (node (lf 10805829783) (lf 109959216431168) (lf 10805829783) (lf 10805829783)) (node (lf 15369609349) (lf 909828289194442764) (lf 15369609349) (lf 15369609349)) (node (lf 60480320782378) (lf 114361961480272) (lf 60480320782378) (lf 60480320782378)) (lf 116557293158484))) (node (node (node (lf 13490004101) (lf 954848890426392604) (lf 13490004101) (lf 13490004101)) (node (lf 101166882275464) (lf 119854821228630) (lf 101166882275464) (lf 101166882275464)) (node (lf 6376005711) (lf 7969786155846221561878) (lf 6376005711) (lf 6376005711)) (lf 3326217)) (node (node (lf 3288604689) (lf 900818886352961588) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446957) (lf 7674521149379438624776) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427317907527) (lf 999900283084193824) (lf 65427317907527) (lf 65427317907527)) (lf 3187075)) (node (node (lf 5972860937) (lf 918834387595395126) (lf 5972860937) (lf 5972860937)) (node (lf 3959767066) (lf 999873891047030792) (lf 3959767066) (lf 3959767066)) (node (lf 8634112179769926238370) (lf 7674755353052736733222) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 1026922978950807610)) (node (node (lf 10805829789) (lf 126451354222656) (lf 10805829789) (lf 10805829789)) (node (lf 113812943986883) (lf 675621314945531924) (lf 113812943986883) (lf 113812943986883)) (node (lf 69826438324327) (lf 118759604682840) (lf 69826438324327) (lf 69826438324327)) (lf 1026940571136852058)))) (node (node (node (node (lf 1138821) (lf 126451891093515) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8486529204579442917448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 468422745127460934) (lf 891813891221798932) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 974931) (lf 130854635290728) (lf 974931) (lf 974931))) (node (node (lf 95117487743109) (lf 8043591158634331406380) (lf 95117487743109) (lf 95117487743109)) (node (lf 129205167055019) (lf 1035947769116541018) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434573) (lf 7674755344256643710998) (lf 62127843434573) (lf 62127843434573)) (lf 3178785)) (node (node (lf 14161191059) (lf 954862085102796852) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 855775197792616456) (lf 12550824083) (lf 12550824083)) (node (lf 51683154083914) (lf 972865487422292000) (lf 51683154083914) (lf 51683154083914)) (lf 1035922481624170540)) (node (node (lf 8043618171440365453450) (lf 1035927977370370102) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532528) (lf 6493929530858903093260) (lf 532528) (lf 532528)) (node (lf 127008828350631) (lf 7674755355251759988778) (lf 127008828350631) (lf 127008828350631)) (lf 126453166161984))) (node (node (node (lf 872488965) (lf 6715389547731715719196) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 981896877006602316) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 909808495569223700) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147479) (lf 8781623070961850581072) (lf 8121147479) (lf 8121147479))) (node (node (lf 647179) (lf 900814491527741484) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 126452293894246) (lf 97318390292645) (lf 97318390292645)) (node (lf 941365585509941392) (lf 828753601236353050) (lf 941365585509941392) (lf 941365585509941392)) (lf 3244337)) (node (node (lf 99516339626117) (lf 1035926878395613236) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239925518358) (lf 936849886690279432) (lf 30239925518358) (lf 30239925518358)) (node (lf 14967070927) (lf 909831589339938852) (lf 14967070927) (lf 14967070927)) (lf 981883684142137396)) (node (node (lf 87971467575444) (lf 102262635151418) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369576643) (lf 828753600296828940) (lf 15369576643) (lf 15369576643)) (node (lf 66527500755017) (lf 7453376415266868084784) (lf 66527500755017) (lf 66527500755017)) (lf 109959216431111))) (node (node (node (lf 1105927) (lf 819740902141902876) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 8486529211176512684116) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 7453223278585886048278) (lf 44535388921869) (lf 44535388921869)) (lf 8523792478)) (node (node (lf 1433759) (lf 94566456623148) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 855765302187819016) (lf 11879702695) (lf 11879702695)) (node (lf 48384216547348) (lf 6494019613846566944800) (lf 48384216547348) (lf 48384216547348)) (lf 3244369)) (node (node (lf 86871553228934) (lf 100063611715638) (lf 86871553228934) (lf 86871553228934)) (node (lf 7010591510958326464662) (lf 891787499989942280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 891813892429758502) (lf 7181475939) (lf 7181475939)) (lf 100064618528822)) (node (node (lf 12819095707) (lf 116555749425216) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878649868420) (lf 972881982512627724) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 131407411765419) (lf 909835988728627270) (lf 131407411765419) (lf 131407411765419)) (lf 125353654517846))) (node (node (node (lf 106507) (lf 85769960734748) (lf 106507) (lf 106507)) (node (lf 58827026571307) (lf 125351842578518) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 909828289865531414) (lf 7449731147) (lf 7449731147)) (lf 3293453)) (node (node (lf 10805715085) (lf 98963563216948) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 855768600722751496) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 936853186835775520) (lf 1777753) (lf 1777753)) (lf 837755301926486044)) (node (node (lf 85231410240267290920763402) (lf 8486457137089800208438) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 5903624713299868942348) (lf 105015911276699) (lf 105015911276699)) (node (lf 57181383442468) (lf 972868785957175334) (lf 57181383442468) (lf 57181383442468)) (lf 102262098051079)) (node (node (lf 2617548835) (lf 8456699968) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 7453178241490100633620) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131407411994799) (lf 909835989131280454) (lf 131407411994799) (lf 131407411994799)) (lf 119856096477274)))) (node (node (node (node (lf 1138823) (lf 128652189499498) (lf 1138823) (lf 1138823)) (node (lf 99517413499043) (lf 1026930674659786824) (lf 99517413499043) (lf 99517413499043)) (node (lf 119311039013063) (lf 101165002719252) (lf 119311039013063) (lf 119311039013063)) (node (lf 679987) (lf 8191291226307494019142) (lf 679987) (lf 679987))) (node (node (lf 95118293049477) (lf 8043600165833586163756) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913991695816810634) (lf 119855224127578) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12396576851988690042896) (lf 8781559988681230073878) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3211559)) (node (node (lf 12013756563) (lf 98963563397172) (lf 12013756563) (lf 12013756563)) (node (lf 3557179412) (lf 6494019600652427411464) (lf 3557179412) (lf 3557179412)) (node (lf 122610245066907) (lf 7453232293481722200100) (lf 122610245066907) (lf 122610245066907)) (lf 94567329038380)) (node (node (lf 18143888236557) (lf 100063612108854) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 828747003226963980) (lf 5033746499) (lf 5033746499)) (node (lf 135805189808295) (lf 8781559999676346351658) (lf 135805189808295) (lf 135805189808295)) (lf 9329049664))) (node (node (node (lf 2483134469) (lf 7822230220953321111580) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 1035940071998275660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 1071938082557460500) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523800631) (lf 1071975465952804952) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590002182) (lf 954857684774584364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 5460866824533992112136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 855780696558796826) (lf 6107619411) (lf 6107619411)) (lf 3162439)) (node (node (lf 810733704834072708) (lf 98964503134260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 64874877337622) (lf 1071957875511640072) (lf 64874877337622) (lf 64874877337622)) (node (lf 1827033) (lf 7674755351953225105444) (lf 1827033) (lf 1827033)) (lf 1035926879670681652)) (node (node (lf 1302559) (lf 1026922977675739194) (lf 1302559) (lf 1302559)) (node (lf 14295867593) (lf 855777397084340236) (lf 14295867593) (lf 14295867593)) (node (lf 66528037642313) (lf 8191264192615101841456) (lf 66528037642313) (lf 66528037642313)) (lf 1026932874555457612))) (node (node (node (lf 581639) (lf 85769960554524) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 1035944470044786772) (lf 12416508041) (lf 12416508041)) (node (lf 14027432139) (lf 7453232285785140805654) (lf 14027432139) (lf 14027432139)) (lf 3227907)) (node (node (lf 1187857) (lf 7379517383576880857140) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 7969660047360073564168) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 7453277327278972731424) (lf 119311307530389) (lf 119311307530389)) (lf 3342687)) (node (node (lf 2214780949) (lf 900819986804178998) (lf 2214780949) (lf 2214780949)) (node (lf 9076653869361651826838) (lf 8191264170624869285896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772459235) (lf 999900283486847014) (lf 15772459235) (lf 15772459235)) (lf 100064887177270)) (node (node (lf 14966841503) (lf 7516897344) (lf 14966841503) (lf 14966841503)) (node (lf 1630279) (lf 8191264172823892541452) (lf 1630279) (lf 1630279)) (node (lf 130857655943338) (lf 1071965575314260038) (lf 130857655943338) (lf 130857655943338)) (lf 9329049686))) (node (node (node (lf 1155211) (lf 8486529180390187106332) (lf 1155211) (lf 1155211)) (node (lf 58827831894059) (lf 126451891093590) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 101165136936982) (lf 14027448523) (lf 14027448523)) (lf 3244303)) (node (node (lf 11879456905) (lf 900818887292551220) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 855771899257683976) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 7453376406470775062560) (lf 66526426882121) (lf 66526426882121)) (lf 1026906486276390940)) (node (node (lf 102815008792731) (lf 1026920777310191670) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 6493920523659648335884) (lf 104466155454618) (lf 104466155454618)) (node (lf 15369781412) (lf 792726999885283370) (lf 15369781412) (lf 15369781412)) (lf 102263910498362)) (node (node (lf 11476967587) (lf 8412670170690432434248) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 7453205263087864905748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407344681134) (lf 1071965575716913222) (lf 131407344681134) (lf 131407344681134)) (lf 1035953267949748324))))))
set_option maxRecDepth 524288 in
private def p32854 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e065d581a117fd3dfe1328bb29efb343c210858719fd3cfe14286b10dba19dc79f808c9ef70aa41538bb29eeb018c0e7815a9ee70f0411c46698cd2359c6d78cc91b123214165807903f63dcc67a80ef1eea2f54154819f050a1ac436e8677011a00fc7bc4f759b9a33247b98cf51eee010c07a82cb00c23b6c0b380731c06108c7ba8e069eef0a9c1328d369ee701e47b98bd51eee3de669b82651b993dde165807903f60aa414286ab0de21ad435686ed0d36039401f8edb05ea085c2d68e069ee703f41658061008637341328f731a6e01cc70380f3054e380476d84211eeb161c6fb4f73808603f40fd82cb00c2099469b80731c0e0a9c76d8587050a37dc35584210de2380435a860b05e93dc62c38c8e9edf03cc7b6ce691add3b661328d588cd319a46b38daf199236245a18c8500ba0b2c03c81fb038e05940b4816119ea380c61180f71db215041528e05050a1aac378867d1ea2152c70046e780f21b9a7b5ce6b191d3da60b48f678a9a36621ffc06707fd19a66b38daf199236245a18c8517aa0174165807903f603ac0e3810f006e0aa41428edb0d5a1aac2c086ed0de2197c334867d0d6a004c03580bf05ea0f8424c8df71cd63802373c17b050e1a4e37386929ecb041425b46d18d7a1b42346c6ef0d191a8603b80e5055a00fc046423f8dda1bc434d86a10d6a085c11f8f638b5a0bd27b0c02f07b53d7e04081d91e913d7608980329eb7073c06e4e6181063982734c0491cd13d6631f86209eaf0b843014f558c7a19527a9c05d047d3d46079846f017d1a0634080be9e9f115c51c4f4d820e120406e4f4b897e398a7a4c1071e8f120c06e4f458c1212827a1c6bf0cc93d0634786c09e7f066c0f94f21873e3c82352c6a5017d3b0e1678ec29e7b041c79c4f3b8d821b3637886cc9e73020c16a80dc88a30214228467b80b202fc33d86ef0cca01ac0038ec49e6f0d441ca4453810a114a79ac06505ae0372799c4910a753cc601b80909e5f3bb43564f2d81d611cc78f4f2988d601641cf8f289e570164794c40707d13c9e07584790b0e3c7a792c6d309411a1634280be9e4702fc33d86ef0cca01aa790c5c708713c7e206866180b2198278ec67b017d13b627686209d8b3b1411f4e8180a23a02352c6a504851a1e34386909d9f004c05f8ecf0cb93c6e36e86b09e33044478bc06303ba055a78ac1111dfd1b2635e86c89e2719f405f4e71817e39c424f4f11817e1294738ce710cf50a0e03d82828dcf1b9c3574f0f8db61af433c4f0d8d621b7433b4edd80fe03e415d8edc9d1f12f428484d68d071a0c05f46a986020c7a179c6a91d1e0bca785c1d707293c26182836c9e0f03dc76c4f0586020db275ecebd118d3c0e24280dc9e0303d43314ec1818a032c7604eff80c6076c1a381549dfb03f40f94efb86020c7277cc285017e3b3c3554ef78dde1aa277ac6ed0d413bb637686689dbf016c05f8edf02a53b963558ee505e93a2e0228e8a8ce71bc433946b38d660bd276ec04d014d3b6e03d805d03f63bb4142869f0d871bc435546a59dba1a8234ec05d1dd9198e03f8043014d196e34e86a50cb6198c33286c71db519fe33f80be8cc302fc33d867f0cb6198433286c31db73b6c0354ef38dda1b0a778c1db1ddf018c1a3815a9ddb07ec11f4eeb836607ca774c39f09e20fb2773c0dd004e055a772c6f10d693b8e0428ee188fe0372343c6ed0d0d3b7e3438edd8dda19fa35cc6630d713b6e00483e89db301fc0d98ec09daf1b9c3494ed588320f5a769c33507193b2e765869c9da31bbc34e468f8de21a3a35fc6ef0d7d3b3e378867c832b02040ca4ecd82220552765c6ef0cc93a0e0428e829d93198c3524ec78aae172a762c6a5017e198c341419981020662761c1fb0479066608c81988d6702fc35986ef0cf53b0602580a69d7f18cc32a4ebd8a66230a75dc63b0ca93ae604081989d6f123429d4eb589fe23121c7c6330c990e361c780d707193ace2df864a9d6318cc32b4eaf85d60e5a756c30706593aae31f86569d53054419d4ea782ce0cea752c37f07020c5414e456f805a00bc2b74ea3813607c40dc4ea182a213d274fc2df05353a7616e829c9d3718fc19c4e998976135274bc019005e0f5274ac20103fe0e0a736c37f0706020c0ff82df053929061938115027d28fe1d48e6c9477021424383a908a528e651c8a3b0b5a16e45204a3b948616bc51f4a39947a28ec2d98a3896cb3a545b2840516a53a567468b6908122d42749c2f51d231a74747c6ef0d653a36207840316ad0fde03383f69d17018407e80728d8b1b14344c6e70d113a26184832a9d0f033c06a803284070804101862e9d0b019c24383f69d0712242294e81865204fa73fc1cf03e539f624880dc9cf7045c2674e7981fa018421480729cef0ca40a44e7582220502739c10305f539c637786d29cdf0b6c3004e6d810a121c2264e67810a0e8c7334e6b8902019c20c83a107f139a60308101084e01ca733c45f08fe1132732c48108420fda111c237044600ca731c4310a2d3986170829e9cbf081414d4e5d8862173a72dc0a103e2014c0de4e598862146a72bc59d1c85395625684b501b9394e31b85030c9d394609081929c9f18e43274e4d898e13240194e4b8c9e392630c831c9c8f0bbc3094e45860a0daa721c20505ba094a720c2ef055d) (ReplayFast.packedGroup 6 0x74433e80410d562b6c61b8b11009a1ad415280ab166a11540e8854f16b6128c6a2ceef15d9128e02e82c900f6071c0b18b5d0a822d7c23786e30da63e5c2514c3787323db2020c0f7017e074403f867d00c2010c039804104ca30dc15280ab095e010c07b8f0704ca01cc1648d45008603dc783826500e607447954faf84ca37826a2c1fb00f6378460c8de518ee071c0b18de30846375c2c38d3d88da3b1261bc1fb1a7a3b92020c26901ee010c03981fb05923a746a281b30dda0a147728c2b0d5a30dc020869b1dea085411e831b066a0d927bec0431efa01ca7d6c4651a7d3eae5d58fa985523cc27d3c1db1d993e961d083fe97c307ec7bd8ee505921bb461b8f7917c2182c7d1ce6917b53e861738f9f891e0372179c1fb073201ec7b682f305522eca7cec1d10d553b961648ee5050917b623485ed01ba0b9c6884f9b847e343a7ccc2a5036e3c027cbc60b16c13cb61b38ed28d6b07ec16482850d5a3bd411e83350d861ad417a81d10a9e3d445ad860916c53cae796834f065a3cac01681569f2b00b408d832d04713e4e17380dc9a8b010c07b82a50156115415381d103f60b241328d4300e6153c2008d3f0c16129c36b86d51dea1b0c11e869d050e0cd42c283671a8a0b9c1c54d3d9bca182c3038de10cd2379a61bcd430c16161c69f84211a7930ae61b860b0b0e30c42108c2a9db30d9c1c5467d8cfa335405f8ed9163635640b58c091e2a059462f4f9181f63e3e23280aa9ae7104c6b94f8d87420f627c3c04b029204fc056802d079608e276cc67d1db13de601f81f91eef023478682849db33b6466a4f6d80f60a9c0fc82f29db303bc6ac82c904ca347c6b982a703f20a1436186b51eda0bd233ec0bf0cfa2eec0e88f771a3e3de46048ed9163605846ac8eef18bd3de67bc8d589edb182c7b64f7997763ddc68f80e505520744164807b1e2a099462f8b1b00b6071c01b8f79020a35bc0b48d710dd2066c04686750ce219dc77686e30d7201ac24c82f48dd3138c3744f79806e016c07282a9059201ec0f9819b011a19d433886771dda1b8c35c806b05ea05a424c8d710a9635ba7bbc0e50552078c03d81f91e630e64179467d9e6202fc33e8d589ee70e9c1d2862e9edf0724371467d83a20d1c3558c5f181219f40b08b1a9ea30b9c1c94f319e622c6c05f81d11ea21aac6044f5183a205840ad8c5e9e9b0bfc18e4f31817e19f46ac4f2d82aa046c1c1838c9e5703dc7b980aa8cfb018407b807f03a20b241328d1f1ae60a9c0fc867d050a1b0c35a8f6f05e902fe6d780bf1b113c9e24d84589e3b04440ab4e81897a13521f0c1111d0102fe6b383e1017e0cd40fd82cb1e3a0a141548bd487c336bc1f08d889e4315042a58d9b08de365a1f0cd6705963c8402e80bf066a01ec0fd83e11686332467a80eb02ca07040b58ec3190a308c34f8ec90d861a0c14282a71a6e0444025807f02e2380c78b8e0508f237dc6e6811100c60d341a18329028a137c3178203075a00ca1f0c1fb00f60b2c02e8335168633240758ec30d3e3b2477a86c30cda0a141528f071846043401c865d00d605bc70183e10cfe07242a08e0487c310041ce846907c20fdc6fb4f219b5e359c05f83351b1207ec1658ec30d3e1b0c7a882849e3b1ab41afcef504790d5e1ab862706bd0bce16482f29d8b017476246a580ba1a9277ec07d1e593ba61658f268cb7017c32d4edb80fa3c82746c4751dd139de0338f4c8de311b479546ef80ee3cc2376c2cf1db51bae2088e8c8dd3014473b406b80b201aa0bbc07902ed08f602e823c812301dc048409580ee0252142c07b050905e603c817882f701e40bd43e980be0fa2046c077011910d603e843487cf017c1f343ed80be0fb21f5c05f07d5090602e824084870174121415380b6054a219c07d086510de03e8436811f01dc047409380ee024a143c07b050d10e603e843880271bb4009469b8dda1a6a371c6ef1e391b8637786e28d971bbc36546bd8d7a1baa36fc6bd0dc11b7635e86de8db71af436d46998dba1ba232ec6f10cb9197e37886988027197c009465d8cba004a761c05d1d853a7e0e08f8c9d3b074477e4e8581063a7273cc0831d3d29060288a409ccb019c732444d810a1132056c07f015902ae03f80aa9caf019472b444f810a113a129c06504a50a8e04182a28537020c14d429d81060a7214fc083053d397e0418e5e8543020c15043f980ce0fe20aec06302b901ce0308072815301fc05440a780fe029a0abc06302ad39460408e50832702040c94191810206420cbc081032d0fee03383fa87fb019c1fe4e4387523a126bac0491cf11ac60328e428d5706cc7c3467d8c0e182c6ba8d6f0cd30b9c78140bf8cd2359c6d78cc91b120b2c03c81fb1eea33d407780bf17aa0aa40cf82850d621b7433b808d006e00fc7bc8b42817f3dd467a80bf168605ac7c48c2285e70bcc14240bf808603d46d78f7519ea03bc66481c11b1207ec03c82cb00ba018c039815b03ba381405f867d0de21aac1428f519eee373205fc0bf1ea211e470084211bed3b360318ecc9f1b01e4086819d02ed3e2e2b580329f1304440acc06302b1056e031815a9f0f03dc0f9415580c6073c0aa4d9388de11e46cb84211b25198e07a82bd0cc53e1620e8d92847f0174356823f0d553e0e1548bce9f033e040cf819d170d)) (q (ReplayFast.packedGroup 6 0x1e46be82cf00ba010c03984011b82127466f81c101e21a8c15280ab08aa39c2357c46f0d6e077c6df46a3859e07ec02e82850dda1b0c3578f1303be11bc6df449d81ea010c6e08073080235f416781fb1982018403f81d11d3a06cc0cd8eef182231b408681c70d260d9c35786ed0d3a0a9435186a701561a2436d84550d6e12743028dc305ce03741c58491091e0cd46df8db717b713c40a946b788d211c406e82e71b851abe2c285871b863e846db4663817e198c6a58d9701e632f403c82cb00ba010c07a806100fe01cc13284011b3a349430586af054a029c05584550d6e336c0e08c2b1b262f6c0ef8d9a98571b8c7924bdb88d211c406e82e71b3d1ade0cd81f70c1603cc65e82cb03a23c1c7778c0d094e319c08686d70daa071c77a868f02ee391411e46af83ee0b2c17a86b71dea3d4c2c38f848cc7198c65d8ccb03f603cc1328ccd196a182c5ed466380d2137a298c131043600ca179c67d0082078c02180730a6210841798c368a63010c02080ef0382078c33e81fb00ba0b2403d85310d063c6c17982848a63010c039806100fe010405f86af02da37846f1846d0846375a179c2a505e5137e020867d017e14c433180c7018a032407a80fb16b6012c07781c103f60174164807b09be2ece3418ec91e362eca26fcf1515da043c0e081fb059211bc5af8c2b066a3b0c0b3869f16ba1a3c36182850a760a9c288852b162205e408b84df0652066c0a34c2b872a0d9c1c1869306120c5c0cd813e8cc702fc33e80410a623c543318aed01de07040b38b5d185615245ad4c3985ce1802615c07f03f60174164807b17ba1a0c7648f1b047a0a1419a82a71c5e2c425eec46908de11b42388b5f169e2d8c35ac1df00ce3e4a331cf15009603bc0e081fb059201cc132866303362f7434983671856108421586b50dda0a9c62b81671a811ad671981670d6930ae20081fb185603bc164869f0d4e1b0c36d8285054a0a9c0558d431a7e115430584a6985707ec1648ed3047930162378479192e38640b384231c592f7e0ef8f5097bb07ec1648005021e315c64e82a7047e0a125edc2a71dc91abe2348c3108de11c461a8c3903be3e4a298c531018a03d456d815f1a8914c60fd82c90a620a1415386af15b6057c7788aec8d5f0994602815f1de2315a298c1fb05921ab477a823d066a14c456d815f1e622bb2298c1fb05921ab477a823d066a010c03982650a6230140af8f3118ad14c616486ad1dea1a740fd823d0c861abc76b80ef054e3b94615815f1d3e0da419d42f3836e029a143cb630b0a2d82020c67d03f601ec02080eb0a623eac29880410cfa02fc17980c7020a03ac0fd82c9050e37845e782a9006e0a1477286ad1e363bb433b806b09361bba143cf7101d607ec164807b1e2a3ea40e881fb00ba2f6c5cc81c702d22f74143836707210a1e03d82870d863c4c237854117bd3dc60fd82c91ef62f3c1548f711dee0a127bdc1d103f60b2479f8f71170e05847778b989ee3199433880eb055200dc377808d1dca01ac0d0849b18613cfe0fd8ed11dee2ece11e8287066a3b62179c531008219f405f8bb303a203ac0fd82c91e562f3c0fd805d00f63c545cc81c702d22f742a5854117b62f7c23786831d923c6c1794bb3817e14c45d94f2b81d60b2403d82a9006e3cfa5d9c1d10bdb06ec0f94531808203ac33e81fb00ba0b2403d80bf17663dc45ff8ceb1e2a14c462680c7018a032407d81c7021e34241c983351d861a7c764868f0d861a0c142846f054a0a9c6868ccf0a760ca47c385111ef514c65d980bf00f60b2433e81fb008203ac7b88bff0096017478a8c4d038e043c2f681df1a1a3cac19a8ec30d3e1a8c764868f0d861a24341828502a60a9429880a71ef7066c0bc4f2b80d20d94194826a8bdb3c54626810f038e012c07581fb00ba0b2403d85ed066a3b0c34f86a31d921a3c36186890d060a140a98469054a029c0cd81790a2214c429d8d0c8bdb3c54626807f01d63dec0cd85ed054e3caa2f6c10f038e07ec02e82c900f61bb41428ee50d5e1b0c76b8f1302ee17b41b380d307153dee02580eb03f60b240538e2f054a333c142803b1f353dc60b08c4d1de233aa798c1db02b53cb62c083fe9e5738bc667469382ee1a4c1434e2f86520d925d9c041017e074407b8bb31dd630640b7854d1bc537967658ec2976703dc0e881f303663bbc5d9816102de153464c4be19dda01aa5d9cbe902d215346194bab891e0ff2179c23d1e5a0a1a020c67d03f601ec05f804105e62eac15480e51e610bce17980f301ca3e8c56442f383f601ec1798fa915910bce07e8bb305e6011c0398be11bc210847c18c379c621bb25f0cf8303f63b943058de4976703f40fd82c904ca3a747bd819b050a3c6c33b84a3006a023461b8bb289472f8403940418cfa010458184a301e639a468444a399d603d40fd8265199e343c15386ed1dca3df43058d08808319f405f81d1008203cc2518b5b0d562b6c59a81d10a962d740b18d44894703cc07b80bf00fe010c0398e2f04ca128c15280ab095e3eba251c07300c2074437684a3084238c2719ce330b0e386a718cde50b0e375a717c04301e603dc71782a5054e3eb40554e2f81ee0744021807300c203cc03f86ed094612bc15e80aa8d6b3dc464e44a39c5e161c2c28e191f4238c2020c0f7017e) (ReplayFast.packedGroup 6 0x2eec076854f1add2eee6ac804116363a7c6048bbb1ade359c78a854b18be05a46b84bbb80822c6c0098e9f18123b4c5dd81031ace07440f9819b198200dc155808d0cea3bb46b9806a9da7040c7198d669d3f05846ac8c5f039e3bbc6b34c6d81fe0114039826704c606cc6364e939d963d4a73ec2a50b021bb2738c48107f138ce0e88eea9c632f3c0718cea9c5f33ac0788de09c33074416c8cba9bcf2b6c0ce8b029baf099c5a14dc1860e0caa6dfc2671b0536f623786e29b770b6417d4db7882632726cfc04f014d367619a815a9b370b6c17d469395da2cd478a8d9715b60d9c08686929b33067c1ce82611621365e0ed82d9068e0e2a6c9c2d908fa2f1c64f4ccb99960a121a7c1c1038e31320aac1d105b205541a78383072105560e8838b02aa354608d838297670b3c0fd807b00ba2eca6a5c06100f601fc78080dd054a11a477c4d4595f634fe1338cc49a7b3b0c19a81589a5b018c7ad4d2584ce373268fc1c119e9333606b81f299970a9417d4cc184c2347a65ec1d103e532ee1c88393061e0e0a020c0411ab1125e0ef849698db02a41df8c118282052408a832a978f18042ff8b298aca1782020c2670027004c0208da28d6b11e4762466983b6018c3344041802601046c1467d9ee60f6233bcf5300220fa2331c4911871127616585850c0e17ca24bc2e71cf90bce2af85e0817f15942d340418026331424e81fb059602fc15482851e3619dc072807b00ba004c02081c1033e1a0c3318093166a39a46f084971dc902fe0098cc500262f3c0208013017e0bcc59a816b02ca306463b84a383b63c7224cc3a1091a0fda179c07f00820704077849d0596004c05f80f5008601cc17983e3847e018403d805d18ee076c088815d066a3b0c764868308d203741738de708e211ec6f084211bad08fe0fd807b02ce378c211842b1c62375c69e8de0802702fc24c823f1aa235f40098cdf07c634fc59443e3978e35441678cc119be067c071839d04ca34b21cec2ab1ef1004e6be81fb198201e41678bc709462ca407080370cfa304478a8c6d038e043c0b48dbd0026066c33182a5055634b40288d92802707440fd82cf00ba07cc2a58541018e03246dd8dbf1e7e11bc332867f1d8a01ac009858108020f8c1ce83f91b6d19f60e881611dde31b2331c03701c23dda251cd7d059e2f1c1328e9d1a5a066c1558f7901ce36ec0dd8e8b0842370437685871b6d08fe24c80bf093a0b2c33184a3197a2e8c0fd867d17ee3c54622823f02ca2bea11fc0ef197a07ec1658ba305520a141328cb5007e08fc666467d81de068c01e867c8947128c35a816b02ca303478a8c668d6b0b2c0fd8cbb006e1ad265dc16b170e3c540b28b988d5b120462b44a381de128c5e08b25033e0994356803f1a491ab616582651b3a34940fb82ad011a19d433b869b1dea1ae410b8f631ea5128e0e0807901de0b2c02e81fb0d5a00d40028ccb094632ea665c6ad006a07ec0e0807901de078c165805d02be059c6658ac915b62d74154819f1ef20a1458886c31e360ca42718f130cee05140498027005e11541ea842502122f745ad4ccb800a00d40fd81c100f203bc165805d0947128c154819f050a1b0c78980ef055207ec16582851e3619dc0498ee5092e1162356c1fb05961ad456486ad1de22e62356c2cb03f61ad40af8b87008a043c251cf7f03f6070407782cb041a0a9c7b6828503d21ab434984a31dea0d9c06380c51d860cd41c54cbb95922bb401e8f1515b51ad6077819f0cfb0aa47bb4663893a0b2c24c80bf0cc632f45d18cb303f60aa407281d1050a1ab478d8eed0cee19f457d803700d61bbc772849b1e560414665467d84ca3a7465a819b1ef1198e24e82cb00ba126405f80411782336c07281d10cc62c9433e8079038e05a46cc854b178200dc6cb8f210dc6199435a806a8cfb3bbc633466381ca0b2c1328e9d1a4a066c0fb82ad007e023433a86770d363bd435c82171ea60bd42d68d9c893b32ec33e8d4a893302fc24e84991652198c69f8cde9a8312041fb4d3f82d605946088f1518d9198e26f8f9d18da05846084499893a02fc24c8b250cc6303478a8c671f3a059466d4c2b8a5614ea35ac4131b391abe180836a8cc7198c0b58cda8d57031c06283908cc7137c0b08c6689bf07447774499893a02fc3558c2b09321aac33180bf09be1abc78a8165193a3c5402580fb0d6a1bb42c085871ed51ad61528f8e89331ad407b849d017e34fc61586b501ee34fc33180bf0932137a62bc3a107ed12660e080df03f601746a0804b1e2a05c40b28c971932126462b8d45054a364e19484e3028a00b408b8115047215f4317834906c935160fd8ee50c1632726a1c03107ad3506062816b02ca3bbc5f44d3f808232ca35ac49d017e1aac35a8c2b95f605ac5fb8f1502ca311235ac6ab0cc602fc26f86b50032012c77f816b02ca2fa224cc2c900f60a9c01d82851dca1ab43618eed1e26126403546b780120f9a35ac6af1e2a1ad40b28c9c8d6b3c540e080ef03f60174164807b00fe059464b84130c163b9415280ab08aa30ac234846d08e211bc6478c9f0d6a326a357c16b02ca3bc45f446ab893a02fc0208afb196607443558bf71dde0584622449d9cd21272351c2cb0b0a181c7498f528cc719f465d449d817e198c6a88dbb00fe018407a86af1982))) (q (q (ReplayFast.packedGroup 6 0xa72592c5570ba12c6e25e851a96230b7c1bc8f0a960701743638ef31d9219fc0068f5295f701fc07b80dc95db0e8420d83f69593013c05446ef8746114a373c6730d811ad61cf840d0d270fa47a1806a8ce3074c0828f4689bf016c2788e8d0d8a054a1f1c5650bb50e7602180a8869f03240638c39069b15942ff43438c0a160c2f94287823e0c240c8423f822607340d6819082ab06440ca81210a49010615381f91dc9004e00980411b7e2c940aa8cdb02d605946c18287181905566c18155047e0a1e6338f151b1108fe6df8f69164905566df8b25181a05bc7b34041802608fc02080e901da05546848ceb050e0d0c6268f1519e90d0e0b485491a150a1e1ce8cf51dfe35446cb41558a9e37840aa8c9702d21534716415589be3802020c0131a8a055411f804100260a1c1a1834d166a373411f80df008a01cc210801319aa01021a6c26716060d345768f1516850d3613381670a922d721a1c2cf03f60f8c13383430856317a1a1c0df00e6010c718428782aa08fc0098e2f0686099c0788b5a82ab153c009828702aa3734009834d1de2375a1a6c287002639a470c8b42850f08fc009828701e22c6a143c287002615341a74287847e01040098287069a0d3e1a18cea869b037c1a6834f03a207cc0d98de101ce2f3a1a7cb3504c631b474581b31add0d3606f826716b6039c5648e3316850a1e143834d069e058c1338b5c869f099c576434d84ce2b6a1a1c26716050a1e6f18c1902c631da11fc23f050e0d0c659816b02ca33145fb8c451e2a33221a1c287047e01040098b110dce0d0c1a684a3059e07ec03d834f0ce2036435a8165193632746c98ec50b0a1a4c64f46b58ce203641a782cf03f601ec6868d0f0d26344423e85851d8919c61a782d9020e0b3c35a817102ca326464d8f3f176619c42348479191e39dc20f82fb096e01fc15284550dde2e6235ac34f05b2041c16781fb00f631340b48d0b17661ad42348e77083e00ac1fc8e7d05f50d3678c8afa8687004c020823f050e1b9c58882cf00ba01ec68f8b5f17ba03640f0811119ea05c47018dcd1c0a301423e84791c1237dc20f815907fa35041a683430b2633025afc2870026010411f86e716222d7c0ee8bba817f180405f85fe96c715b47c54b5f9e3a2bee57d817102ca14f464c4afb989a05a429e8d0a8dcf0b3c0fd805d00f6302416c86e7018a06fc0ed81df16be059457d86831e36332a5afc07b1a122d8c675867f1dda09846678d0f0076104c03546e798122c443738f1d05b20d3c5af816515f62eca5afc2d916c62eca373cb111e32302416781fb069e2d7c16c86e702ca31dc1c9839106820e0a373c469069e0b64626810f072214ec1b386e698132c44167805d00f6347c5ee8bbb022207747008e0508de30163418ec91a792ffe0178115022e0ffc5f4c5930b3218ba5eecf1d17752f56288853a977733d40b28c8496c316041fe46e78a221b9a588cb61073a3bc45884b639a1211bc6864b61983205ac6754b11984605ac67a439d873a31340b58be8873b05840b28bfe850f08fc0208013050e2c445fb82cf19920744662810303e6066c0d9826117460e7465a4b1182c2331462281cf1dde3322143c54f0026010411f82871c32373416781fb00ba01ec58881bf03a63804702846f0d063c6c14282a51e0e2f5413082ab1a6d2c4608182cf03e6066c0d98b10850f153c70c828696bf0b645d942879b9a0a1c0e882d9059e137c5af8c9717d200e479f86651b6e01aa5afc1d1038e05840b48c31186615045d9846f18692c461308bba95f7325c2378c9a850f308c0b7854d1c0508fe02082cf03f6004c588823f15f62c0c1f18b3515f60a1c0e08b431e2a2bb40b38b5d05b22d8416781fb00f62d7c5d98ec501b216143498b6296bf11a43498b6308fa14f45af469385b22f1a143cb3516b62d0c167828701f21a4a143c2cf03820a1c349cd9915910a1e16781fb00ba01ec03f8bdd1e261a0c3618ec9050a0a946cd82871ea50f8e58181c115b6379c0af8693168508fe0208013047e34fc13182cf180a099c6e683e300fe30221f1c0ff04ce0f8a35acd0f19fe34342c381c90d69301613182cf04ce301407f804300e610847cc8c3698bf3064675816d1bc508fe0098267198a004c020826704c6317c009804101fe08fc133807f1a4a0f8e0228073059e33ac0e083e298bf0b3c604cbcf19d634cc0cf839c847f34fc0db826301fe0b3c1338dcd05b208fc602cf811ae108fe6e682cf03f6017403d80431e0201cc15282850d8633ac0e0823f1a963c4c0ed81df180a326a588c041059e004c0818c0918be39a45884cd585b20bec1528c3698bf0b3c0fd8c5f15f62b6c66a819b1686152c2a28b5d16be058c0e4869299ab040c73f8aed0a96058c5ae4c5f84ce3352604c013020601041678c5f1ae62c4660481f3033606cc564839d1622098459a4d738026099c1318041059e31b40cd81b31ae32f3c1ce8d3298db3a2c131810318da32f46b7cbd51a6e381c15586ed0b0e10746fb4c5f8026010462f8cd59c32373262fcc5f04ce2bea62fcb1b04ce2b6c6048b4305b23bc457681c702c62d742a08b5f08de2eca604c1d116852eee5ea839d1a6d2c6e5ad82671bc101060208b1b177633540b581651ab2302462f8f151acd0eb61d68cc1875618ba5ddc0411636) (ReplayFast.packedGroup 6 0x3872682c407081a102c71d85431c692dbe649806700c22dbc5b28b5700ce0184650cb6516da019c0308b6508062da25b7cc930a86019c0308b6b16aa10245b74c938a92324c0308ca11a0a14fc5b74d1389c6143a682c061080a14fc5b34ca19926019c030853f16a9324e03380630a9a152429f8d0502ca324c2038ca09a0b344c2038d049c43186418f4e1d9c3a10442098e249c3b387420a8e20985f104c61745a98aba15fa2d2c5a90c461692655c1c3195540162058ddca007187c30c84f2a00318cc3294fff888a176a7fec1f71fbd3fee1cf84329ff308442bd4ff780ce0184570840515b11a4e00880070d253fd6033806300c22bcc2028aea9fe7019c0308b09080a2c027f5c5550ae9334603180611fd51b9e373808e98b3101c2028b6e96273164589816519a10d362d3834d0b513fc631d85eb0ca53fbe59c816715cd3fae7f48feb15aa018c0308fed82be2b9a7f5c0631fd2018457e4fe99fd205940b58be49fd32fec0b08c4899df05946774fe7830e06da674c2eb04d52fae0b2816b17d531d6033806300c231d4599816519d13f960328063060e0d727f1c06700ca3f862ae85a69fbf0b2c762465b8cb63d4a7eec6290c5a082a7edc1d502ad3f660fb8fd785a63d4a5f0c49f17c21b5a7eac04301ea01ca7e9c48f07f13f462b285e29f9f17d42b285a09e6f0b8c79b4fcd8192031c3014fcb88c63f261d1844c8a3f147c75c4fc78a2a05ea046c2c901193f160e3810f02a53f0e02d81cb0d053f0607b81af014d3efe1d8862e9f7b030c06083a300a600ca7ddc05307ae0f6c271842c9e2b3c542f94fb9837206f40898eb89f6f055c1b0486b9f6e04a4096886a9f6f210c09589109dcf018c7734fb5811606aa7d9c5b9071d3ec62ab85749f5f15dc30a864c9f5b07446b84fab8c3615e2380c57f00aa1c027d4c55f051617727d1cccb063d3e7621f84669f3717a47634f99861a04d41984f978bce156c2e54f93814a0b027c7c3b7079200ca7b0c0191ec102b602780ac965302140418b289f170bac307423380fe020c11982c29f0f089415f4f85844a0cca749ce9300d53e0e042807f08cd3dfe0958f068c87190c2ad86209efb0c141044bbd855a2ef27bdc49b0c193de604280810a513dde0a88c7c9ee316e43264f67810a020c179807f0056005c7b34f6d8bca19527b5c22d0afd2fce5fd8bf3033e2e027b4c12d063d3d9e23384af07b13d8e2dc8f5b8c7219327a1ce530fad3cfe11482be9e770bfc7904f2b85fe0c7a792c07f010206ea790c129063d3c5634c86829e1b084477d4d2b85560a9c5e24bb197620aa46954bf98aae15da5f8c27d174b020c5f88ba5033e06845fc4ba597e201fc0418b7d033a2e92785c4310b9532c603f8081024a06ea399c085010232c237ec6fd025604a439946fd8dea04b437e4ea98c8a3aa2783c4bb09fa135a27ac64502a213f427a4ef9824a0c7a775c4310ba13b9609684d69da701fc04081b89cff083477d4cb1898a14aa656c07f01060b0a5f8c07f010602045ce8cad03462fc235ac4730d692ff611282c2975301fc0408ba1974239fc5fe81a117512e865d08cb09d3f009c065815c97eb12f426b4ba197ea068c5d04e7f833a067c5c14e7d809e02aa719c5ef1d75082613e836a840f081c104862e9c6318bc10483829c5f01ec16486829c5b11cc1cf83ed1e7610e270cc477073e162c1f64e09820638160e880dc9c03040c0e980dc9bef0b5415b8de783fe0a6a6f0c04700e5375e2de85b91445286e2d985b70b5e286a6dfc5eb145d36de2dc857a9b33155c2bc4d9785de0e5a6c9cb8b02d22dca19fc10501ee2e2219bc3370c320cfa020c5c70081362628a8432811b0aa40464d8380a20512046c08d1e1a0a0a6b9c59d04a505de0e3810f02ed35c604182df01b9199e32e86669adf01540194d518ace352e323862e9a8b032406385fe9a7f0b240fc82a7050934f623d858307d134de0ea811902b9333e2438cce9a670de473c4d258116117268fc6150ca534461c883771975343e07c80aa9a1b09f42f48d909a1702940de4d09892239ba67fc5550aed33d6112832a8293044c0c84143829200640a148178bd219520d4c1a9102d336e16f839299ab14dc2274ccf87520fe2636c0a505890f7630e857887a70f4c00e83dc986303ec05547cd809e118c380c3a307a906a60d487010f9a31b427b8c3109c9207626284e48e03207431987010c9d332e30e857499930c241c14cc180ee01ec6024b1b84660cc23f9c63318191f6e284864e8ee30bfc19d473d8c5215fc02a83a507a91c0627d87da83531dc43f9812500f201f403b8b1b0a3606a43e6861f0e7a1c023b8ccc1024a1dc2662c29107051dc640e807900ee06a43808c9b0ee2061c758852f0a4d330609284b9098a1f343ed8cb589f6135a64fc5e90b9d32762af85da993701e403d836e993311142924c97830e149a647c2fd063d32162b1803298db319c40e4c3180f201f425c84c51861319e319864e98bf0b7c1c84c4d89ae185c3274c45844a0cc239ec13b0e7930de30a85748e7b0c7c39e4c358ac615840194c33898a1492618c51b0fe5308e31b864e983307c40f780dc981b13dc3274c0982760cc2602c2ef05612f7627d864e979f08b41954bbb852217725ccc55f0afd2d7e148837c96bb0c041b84b5b83fe)) (q (ReplayFast.packedGroup 6 0x15fa877c647049e0d82876c2490ad2082a875ce53123543a6187838706f9439e7958e4f024a13dc27250e58c4e169a871c39306f943861878384a1830bac86050df897e293a86ec4bd21b712ec53743dd87ba0c7286cc6350c9d435e0968c4ca1ab0a741be50d384222fe2868c6270c561682867c3891ae1433630e85caa1970e6c86582b4990b15fc1e78c84a197068c19050c9a1723d32863c20d0afd43162ae90a78c8e429a861c5230c5d43060f1839aa17f0b841be4f5985fe3d6285ec5e520d542ee1088f4c88b72c9422d82ab1b313efe1d78fbea17308342d450b78ab617bc2e550b58bca1692859c48b01b942c610882b381160aca857c08b08b542b602680a8a1570bfc85150a985d60af2853c24f0b4d4296097902ca147083418e50a1899a063c293509f841a15ea816d02d09b142761878d50a1370ea4243844ea1330c3c1c4837ca12f0e0c84ac37d03ae064a849c50114554246324862ea11f07cc2a8508d810a393427283a3026600ca845c5bf071d422631e90878a66195a842c0c901b207ca841c0d9072542062f4853320013d7604284e507463d7283fc5b90b7628aa83ec07304dd41ee02b87b88f07015c3c1507985be41de0eb8390a0eb05cc5ae5073805a3ae2838c50b0c9d41be31987da896312c406e506d83c60e62835c63f0ca941a612785a4a0cf00bc00e8144a0cb05fc0dc506382ea2d72830c12f0d51407680e85d0a0bf16fc326505d8b66193282dc5b3071d41667278854a0af122c2ff50559c421932829c5550b5a15d2828c5e90bde288a5b2c5331d551bae5b286ea996b12ec65a504f82563a3a7bbc5331eed413601180d30545412e2f49000a09318dc4914a21944228a2823c4fb1845411664f8aaa996b04bc65a5043825e3caa820c61d063d40fe30d84d4a07b22340978a66a07708341905039825e0c8281bc2290afd40d61ab8648a0673e542d25031840a0b74151502f85f20b12816c61f063d3e5617085fe91d3393c4744be181da2f82298c22b0a6134ae0888f9495df16bc577408d81ca02325d8cd2b1761137e0e584de868711ec1a14bff891e2ffa815c62b06fd2b3601f8acc95a301745684fc783923f1a6ebc5af1bad382616c8e0889eb12ec27a4edb88e63b6a746c05f1d19038e01e80e2a053073c0ab4f3783b63cda7edc1191fb5409e2d68cfe9ae70b946b9502186120df228fc1d90a3d397e16e8e5ea027404c81080aaa04b0e8c227502388a2113c01883af192e0a82810c01b003a0a7406d844ea03f162c32d501d8c36146a80dc1870a5140660c390178a4e18b41c1501580f201ec5ae5013818e032414e8031089d404624882e101b9403e2468aeca01b0494190500b830e3402804c12d1e0d401e2dc86509fef18f432946938d2609027fac62b0b4d3fce075865a9faf18b41ae4eff86120dfa32dc6930cb5051e02881469d0b3fa459c4e2f8c8218dc31e8ab69c3b041c08185509a2714cc7a54d078b7616d42df8aa29a0b288451385e7145928862f585e914412d966828b648dd734145b486eb16d934166828e1c943716b42dd85b91449285e50e8a1b142d147e090851e873b03d41ce4d03808a39d2680c4c50a4d328e0ec8148992718bc7b98c3d8ad200ca617c383072930b61028e8496df046477f4b578ad6110c2ed45fb83fa094a2fcc5f901b617ea5a8c29105792c1603c810f038e3b3a577c6350c992b6e17f8620959f162c7eb405780c62b3c02b8adb15de102c2068ca495df018c0308af108122bca56dc54900c6018402b8adb1fea2bba56dcacf00ae018c203840d1945015e5a88adb00ae2d5c0b080610a9215345824b5782be015a5a8c05702be2d425a9c69f1ea52d465678adb080e15347f94b018a42064a575c2831e3638ba571c33516212b6e02b816100ae058c567805700c2057c583854f19252b662a58cf0959f2b3c56d8ad895bb0bbc1cd4adb80ce15342a78e1c95b32b3c0338ad91a0e019c20a84131a0615246804ad9959e05ac02b4acf80ce018402b8acf16020184033806302be2baa071c1a301c52b4603d81fb0cb9038e071808e959f01840338acf0a9a2d4a567c06100ce018c0b18aea959b0ab4048405796a210040318025002a2b6402b83d509c62b34203840d17de30f42a5816518052b360308401004a00541ea84e31fee152456e405796a210046898b6f15b22d446168acd00ae10342a48c3c80af072c22a847901aa034c032806100ae2b745688b5715c2117c232854b0b0e2b6c55f8acf1d1a0e7c07186c11de61b3433f843505a617142ff8ae2959b01840318acd081a2fba616cad900c2101c2028ae096af01dc03e8abf08c62b6a56cc06700c22d5c8038c2d185e2b62803cb510802344a650c5eb1d752d5e2a48b5196ae2d42649c06700c234146504b5796de018c2a78b57192610342058d17192b05946524c9396de018c0308c9315e22db42788c949927018c03084091612059c5794b5780ce018c0308c9316a62bac5ab84e9192b1f742df87e29927019c0318c93082a340c0b28c909927019c0318d0702ca32525a8c06700c2324c3759009200e2d42804c40908162da2649d0091926401a804c06700c22d945b64e2983f63b12682c40b192710342038e3496df324c6828b6e8d3b0b3c34e4d0580ce341480385431c461054714500780ce) (q (ReplayFast.packedGroup 6 0xd948c38d351cda05fc89d853b01b612442448b5b1be144ee2a8900d037a03ec73e4f7783de151c1b28cdb1bda05cc0d684e5097247a472c85331469144e89d91ed06ca144c8c6853b01b60e4c6e84513a21a44ec8f691b306ca47ac2ab855108be12ac25788211eee34dc6f68de30a2647bc1dc83f6a3df31ec6f68ddb09e2260c7ac8a8c9eef0dfc66d81db1eed47b60c3900b231a336a8f5d13b06ca47aa89dc3bf079a0ee483d913b224947ae8c38c7b03de07c466d81ad18360f341df807302c22ce28f4ca9f1cb229128f3c63b14fd3d2e4908929128214cc49089291e96242a8f2d00b19ab33542954f779eee45ec17f89a31306463c4cf51e3818e03141c94f77918623647bb88a4a3c347546cc51df856214fc805912305624764286882123aa0f728d7d139235d475610888c3118e422446c4821927a2264482902312811c86418882710421c8481187b8a21b443446951c9a2460d14135820d239142de1c39057147610bc8918345236616ac85b88d9128208448ea4df186ca31ec6f88de31b0a171c4ce8151150947761d083faa3b709bc6f08268a39347245fc8a2f0b6316c455951d986120ac409d832d06c600928ebc431146942de85b8a7f231e2aca8eacabd2393286c5fc51b3a3922a7a012d133061204ec1988e6d02fe153401281bd009a086c05580c707260a748105133861204ec1988e6d02fe0cb489391b2804b0c2409d83311cda05fc1969127227247540129132a3ab0ee48d54ea18a663a828e9c99b0c9547460a88c7aa39b0b641c95199a332192a158d1cd0561473e8d5832aa39b401c8e1c64f233f18cc31b8a8a9d4312fc75042b1a33e0ac2882c30f0c5a061c64b852b0a7214dc2a38085089e06e4882801d018e02aa8cfc30f06120bf48cf91bd2342155c5428a99133a2d9455d51a1a212437c31091c5234223628dec309062e18b40c38c970a8e45e28cfc93b127a239c8b58940a32f2354108893ca04716ec2f4919685630ac48114e999d322a12811d1c3204645c674091bca047061c1c1902319b6467c0c391712201472e46c89f71b2e2af2811c0d90a72408c80d51c3949e29ac8e1908914a5470e5328a6b030e0e0c139917d0bd2299a8c6c17f1d49448e5428abb21122a62158d18d150a27cc55d90891532448c469818722020e0c1498273237e07bc0dc8087056146368e1918d2302472486f84d4a39329bc54d91c78c7a205a8e2c63d0c7e260a8c6ca4f14ce18f48c0918d14a5470e5468a6b0976236426b81251b3208341088331128146060c3837f070609cc16f91bf0a72460480d51c1819214ea8dfd139030e4404751802301ba10f429b901aa37b3a6453750df897a437a8ddc5ad0bce465a8dcc4b3095603728bac13b22e946de7298a7aa36b18a42639116987b159c61e51598ad245628d9c4e5098e44ca8d8c18706fd466e2f4919aa35f35448839128a35b08441ee5133843608ac1b19132a357086c1158032a353191c127856707e2169a8d3c9a111af42ec46b51a58726468e17382e30b49467e0c3919ea343250485d89a2a33f39b41b18e88a33b393c611897ea33716e48cb510da21a24ea8ccc6150aed465e5fc860f054e45f28cac22b06612bae1648aeaa2b705cc8ad51938b72434a893c02d224d464625d84fd09a9463e31e918d8a66457a8c5c0a1037946262978656a30f34dc0ac802d062e440268fcd1f0b99116e218845aa30b17a48be51839f2a168a718ce31220146062178b24a2ff16ec869517d8aae1732258c2fb04d512a625484b09f3f019c7cf517b84220c728b8c01b005a45c28bcc1b70372012c0a24e2587ca38928bbc11d02b145d61b1832ca2e706c41985133861244e4019913301a60e4c8105171828a454a8b7d15322db013c0dd516b8bd241aa66dc38319b60dfa8b4c5e722cf0bbc307516585fa428a8b1c2d506f945862f4863f0ca5457e2f48652a2bb1224227515b824a06da8acc2490b4d455e0ff9120a2ab142486b5153836e06ec07b80aaa2a317a4306514f803600c41ea514d809209aa80ec4312039452e327861709a9452621884589a9715746a551478c7218d44bb514585fe18e419c5141868a4502752c0cb1d49450e040801f225945060328c2d227f44941be513d8046082c14980dca26744cc894513b8102032c0668393225944e604080292201266e31986390c6a266a89bc55b0bce173289ac5a70b4209342ff513381a60a72898ce53123d44be0e881b6920316fc480512d86fe0e040419124a25702040418380a2534494019912783064402892c315062e00ca4a7c6390c6e253a891cab905de234a890c2d50539447e2df8650a23b191c127855d0b45446e21890b69fef14cc7fb51198862444a81dc1252075445e2d385a3222b123c1fb4ea581ae077c7524fb786fa0dfc616817f03063eda889c5e90b96185432a50cb85de432a308c2ef0c21444624d8d24954f0ab41904a19954e16e42df8a18954f2a9c2de8a28a21f18dc326510da1762672885c25d0b4944264c590bb118d441e32385690c5d44161c98ea4a207012c07c80a6a1f718a431290faa2030e0c1bf82df053941263278633209143fe319863714e143f631a8637150143ee12885aaa1f318ac1be50f7903a0e8c02983d6a1eb158c10e857e9c43388432750f38c6a3032878c5630442) (ReplayFast.packedGroup 6 0x158c10e82470622082a1adc62b0c460d6a8e4c24704151eb6281850b0f5938be3198e2ea38b166c31750dba1b613528e1c1df0721470632385a6a1fb0f4487e51bf98be07440eb81b8a37b045c0dd51bb839a3ae26c1c1bd0372044c6c151b380a605128d7c1d1036944ee0198183225908de11b913aa0e706f40dc813120e53fb613e82ae9fd33fa457e8fed15a946861538396a0e702040194d798102020c1c14bbd9af22ef46904d23a0e60a6a5dfcbb11af62efc1568d22960f0214583519b83be0dfa741c1851d05464e16a829ea31f0b5416d85dc989f07fc1504c0186120cb25aec27d16b92fb653791d715092c1e1d1803295bf2c1c6008adf02ca2fb2583cb0715e205ac6274b0782be05845835187875e11328c0c0c5238138be71791e6a2ff0b9c301517582fa06dc0e781228ee318fc3b850dba1be436a8b9c5250a4e113c0c28e86830306042935093a126309a89dc223221244ea8a0c647220a18ba89dc131065944e61d09108a26736c469c82a71b1544a61ae9127823a18ba891c40508262cca886c13100654426185830d006543f61de90fca20b0c448824ea580ca034c7524f91809e3e42882c313006543f609d8f9906620c2c01950d382760cca410c4611041433e72680330266139285bc0a508cd424e8118c88a1032cc460a816b19cd408e0b08b46a02f045408b862e9f7318cc8e24fb783a20e427a5c55f206d3a9603180d107220d5a750cc1901ba02647dc4e83899a149a6d3c64d071e43f2505c55f052217745058187202e0e0417381df1975282e5058291014a2a1e11482c294170a444e9c55f0bc21774483c48b1f91208674189d888c314244e940a1809a02aa012c08d01420efc012846114320e3c5434461811a009405083bf21262a12012c08d09ee009405083bf08c2282c41089071d4a142c45a88af210222c2505c08d09ee00942308da71415241e4838ea1071e16f42818a0c9d432a2c27f8a30920f464c8cd89069b4f023405083bf1b4e28bc742c5011511369e04684f701420efc01284612366369c81185e91fee283a6d3ca330a022a32410c30f22e9028604684f7004a118405088212245028604680a11b4e22fa525c48d08590286046802509ee11840508a0ba366236484488c281430094050808c904314245254461861e061c2308ea3070644041bf84ab0046433a050c0a114163a148d988211d42434c55e85bb14653a161879180814302846d3c5091b4e466c2818a4c9b4f140c52849d38a06274a505c4f7061e12bc230912309ee0c3c25784612366282c75a8d971d05282e5358a67231e293a230c187070644045058293237d02867128e85014210ee7a5850709fa283a1afc35f08cd028627b84af08c210ec187912723663ad46d381e30aa2463429d80d50912119c05083b3099e46bc8dd8f63a11229fa75aca6709fa2a226d3c5e91b4e2b74741c4fd13c1369e7fb8a4e88c30c3c0c38eff14160e1c8df443b94d613f4546435f8dde10ec7414025811a009423083bf1b4e3a94319835f0c993a9675a88b89b4f023427b802508c244cc6d34a87945a13fc5434da7877e369a483c90709fe248a230c02508c202326d3c5030a16257c85d88fe917f142428188be88c314242304a4b8a06292a230c503149a3d8c4b84025811a0094886846111b223548b588a488c3443423083bf1042369c85d899f2046259a750d0d321122a242dd8a0e88c313dc7528ea10a9e1182752d10d0aae3a9488491a105fe268c84489829d4b2484494908912813a860c38a0b237a336a505cea503de1542012c08d004a3a845054461830e06e42a184612035282e7a58fb70a0e13f45054fb78a0e13f4506895f22d628427bbd0df0a313d2e527850114093a8604684f7095e0c247a58551231a336c0c3853b01b61224750917308cd3d2e18481ef1a6a336c1988187035e3a8406d86ef08cd3a861c98b5b20413a1653284fd1509389646084fd118537c60a888a49b4f28cc46c917f157936163228ea0811b0234328808d17a316e48e147218c6618e44d045138b5e16e449a435f8b7a16e445a42b1830e14aa046c513061e0ac4046835f22460ac4289830f011a0d7c8ec91e11e950d7e2628187220200c48f2408da3b2023446991ad127502361588513061e449c8ef808d0e420d7c0db81bd077e05fc7ea81571d091c8604682b10a260c3c6f8913923be0d7c27281b7037a189431484c7079a0efc232817f01363edc8a087211faa154424b83871d6e0bec2d591c886bf0ac48ec8513061e37c48d98f7723be04e427083bf07721c846cc91af04220fec46888c311aa22dc2d68e24811b0ac48ec851323be42dc187912703de055c0f8913903360d9c63d835f035a06bc2728c1b17a2189426383cd077e00f47db8721070e0de489482fb1b0a07d40468da686bf0c3c19a819b06ce0dfc8808383198e0e1c0fa8c2d02ee0bec6ae86911b4e0b2c1af50b783de07c41878df12272441427286250c52131c1e683bf1f6e42dc8a0872100e60e1c17d91b908ce06bc736826aa20b0c3c0d6837f22020e0c1a484e1040d3dde49e8921231e25026f8c18720160dfc88083831d46463429b80231ae134d60f781ad19b5144e15891d923be144c8868d350c5a0bf488284e51df23d2a69ac2b123b2477c289910d23da3d2c88491d51eee))))) (q (q (q (ReplayFast.packedGroup 6 0x95c58b4a8780fe020c12f8b0e870b0e1440c814b250a209406780cd010617f441585e71b2a161c6a642838506052a379c58716b10e1604490c50295022606080cd070a0bec0444385829601fc0418a86850701fc0418a87019a030417d4089811203340658392850301fc041827f958609fc56082a7158909fe15482ab161902260a59285010a01fc03a808301020e14379882522563a7c3bf8b4115ee2c8c5638b43164e2ba413f827d05020394239839f038e043c14186811d9e10c476b808902f10e160668029070a094c57cc2590b510e165688725250a20943b18385103233247be877e95a301fc0418f3e869b354c2c38db882972be41a6814a870b01fc041925904ca2efa0a5c8090296413440c414b8196009c0ae8763010a01fc04180810b022ebc5d8826304ba099c6bc8dcd070a1dfc7228dcb18e62f346aa8d31073e052c5684bb1975e20ac03f8083176244ac15f877f041a089477d874c976301fc04187250f4a0bbc6bd8da104ca2ec25d7c0cd019601fc0418081185e0e546bc8b1f04be097412c82bf0e4a3fbc6908d2905522eba6c8c0cd01960e2a5dfc2bf177e1c926bcc6271fe933260418081070a40ac872434d901220ac2d688190c8e093c1a64bbd8bde3642587c25917792be6587881915f2160c75d8834969f0c3c6bc4b21810a020c2f04b0f819a032c0418081161e2c843138647185d2c8658780cd0196020c040834d169e16843158b20969f033c066808501062f1a1a6c0cf019a0d32590c24f185d2c5e0418b20961f033c06680cb01822c3c3238b4e961f2cc42c08af906ca02145a1839f08e6020c591807f158e1d8c18d8e9f15d205441f686c10d8e197c764869d162e095c12d8b0f176200fc0fc8214969f093c2d3862b1dce0d82568c2cf03f600fc5684b1f810602046644b0b9d1a3d047e3471f8e3e207c13e877a95872b0c58582ad163d2be69498b3315f22d3c71180cf019614ea5a7c0cd0196020c04086250c5218b42d38b41068a30ba57cc08115f202145a7529390324a46404904d8b5a20aa5a7c529169e1fea738cccf1ce2119a79cc2c3058a413479c528f805e132c5f1c52b17c61492946c2b905b20e0c0eb80dca517119c2178f9aa51300cc0c7912ca50f157c0178291062e2eec17983830916063c226528581060214179528385222d4416180f901510c0e11282bc824f0c0c093831ea503122c61c492d81fa3782289c513125a16cc497424183ee090293fc61d063949be216926f15931194564527d83fe489293dc02b07fd49e622b8be093ff27fc2dc8a02a4ef21c40968848a4eb296c53385ad14c149ce2d985b914ad49c652c85af14bd49be07d80f5085949b63238360a4d715942ee52699c8a0e5c854c2732151499e7ed8360a4cb0d641ae81db2252055a931c52b19461492930c2111f5d497e14683829a87006c6a151e9892247a292dc4452035466e0ec919aa3af0f6c28683d6a1870e0c1928317028932be01880290046006c89f487f8b7221fa021c04323ad30c60268c30973f430c1c14559a4b632bc5cf4217855a0044004869f0cbe085c2ac8574a4bb044c08b85269b830d8c6e0525b83462e7a92ccdcb0b0e355292bca7f09fa298291ec5872479407e23d901ea4ab03840354ba785c20a8a5cfcba7033a2e7a657c1a1195d3fbe404872504221d32637c2e70bfd2cb67f7817102ca31ea572cae502e205946374ae595ca059c5965253805a04fa928d017027d493e103829a82ab075c1bc8154969f2d5428a8b4ea49b12247e44bef82ca2fba925c5110325492620c86aca48f031406c84b6a48711fc81251d58032490a5f1c1d9032107760ee815a95a72f8c8ea8ad2a467015401983bd246549161678ad09be337c44615243805e0f5a920c15f17013b7676e82b9041548fe0ad8159018a00640394fd9890e0ea41ff45c18b0a3f6435386df0b8148f658183e92477003c91cc0111d8948de201849e96a70e8c8ae4ad195a22d4a91ac4450a5522ee45e9235184622ea91ac8bb0a0622f2919c055047146662dc9198a46304ec75643b18c52149c29583b122b948be244844ca45b04ec40e4e25917e3892915c24f0c8e15942d1522984e61aba913c44b0a49489602a8b06a44713ec63352218b1616146ee4ff385963fca770c1cd01020414770521f839a0642141c39f08e6017c03e81c70d0a3c4c36886c30ce610cc141817501253d160798f449e4701647914f47820201840ef8f46a43b11cc1cf83e6a437106424c5219821a07040bc4bdb83962f6a90bc5d71f292f8e0b5816517c548562af85dca42708e4135521181d601aa907c0e10d6948362b28bba99df31f46778b3aa41710bc2ed52098bae113a903c64706c63f92902c16102be2c22901c62b0c460d72333c66700d548061828338a3ff191c7f251fd852240828fdcbbb052243e2566c0e5159940a60889028954f2a9c1cd51f980a63a5c0a051f7845216a28fac04500e547ce87a8f8ea3e3014c1ea51ef86023c828f6c4bd23d704ac26b51e985b638027b5c55d1ed53f8e18983110c8e3f8c7c751e798362ce40b08c7a9c77035c06c85fe9c470204042852a96d738ec711840d16d547961a4862ea3c318943138122a287020404180cb019a32ec8a151df8aba4766323824f222d475e07a80aaa3ab05ac0af8ae48ac7) (ReplayFast.packedGroup 6 0x160c202846d1dda3bd40358f53157e2dec12c8b79054e2df461685c506861b8436984a48d77101430480f308da1cdc35d473f96fe0b340798407203e2dec39f825717011cfe5bf84070c1211b40798b7900761cee035866f0e6f1b6c252434f88f62e441a784968e5f06fc0ad472d9a6e2dd2343c0130c0a181c5c48b7f05b239da0bbcfc50d0e05da2acc55917e517ee2fd82708e5333b457e816918911c7e38f82ab054e2e5a38fcb930552315238cc46d0806129238bc2d30cf51c4e78784a08e230e0c0eb837c8e1b21b409688448e0b047c0c84703820247d237fc04900e51bf638083d28df708745cc46f996ce103470f46f78ab63c2a37ac13b1e490d36127826e84ef1be43884075811609f4602401f84c610b2009c07500fe020400986fd0e764a1400f8277069a1cdc3a387410e9a16cc0da873f0dea15745d2903704fa1c321a6c01f0e76004c03a834d0e9a1cbc3fb85b30b521fd21a6c73b046609dc1b3928500260d3403a4277803e004c37d8b1f0eda09dc37b875b0ed11bee00f86fd00261cdc394874d1fce1cb200fc013004e005c288801f0dfe3b4c09f401f803e1cec03a8b1f0ef616cc7b58772803f144400f86fb0dff004c03f8081036a1cec94286fd0e261bfa37dc013003e0d9c39d928500ea08cc1a6c71f0b663dac03f8081036a1c0c4078bf10e2d007e37e8013003e01fc015801700521c641a6874720e61c121a6c7190e761bf40098075003e01fc0158027002e00a42df86fb06991cbe116873a8df71bec1e2872e8df704ec37d4719824a0d9c39d8027002e066c0ba813f02820f2c2889285034a1c641198710834b07a40d2473b80ea1dac2dc873b0e0a1d8c3ca473b8e76004c13b476b9e8601d239dc6fd00ea1d1c2dc873a8e3f01fc04081b50e0a1c7c5d2472d8dea1cb43b1c1e907311d7e1b18eac8eb7004c58f874d0eb61ccc3b5812b03d20d8c5fd475b8e9a0334065838b17511be637c87198f321e3c3c2876904fa1c62398c07f01062ff238cc08500fe020c040808b17822e7421881750ee91bfe39b86f50e621d04218808500fe02047c086ff1966068c5d146ff810a01fc0408f8117ed1bf600980750ebe1bfc18d8017004e051403f8081036a1bf471046ff80ea1c642df875f0dfe1d6c71081290df70f1437d46ff8ebe01d438c85b90026388403f8081024a04a40da86fe8ebf01d43d280750e3216e43af85030fad1d7e1e287ac8eb7004c769471980ea2b04009871900fe020409281b510311c6671080748027004c03a8e530fbd004e3c480130e261d8c03a85b90b7e1c643d8875b077e1f223add15500e91c661e087af07961e7c3d4471380ea1d1c2dc85bf0e760f0439740138f12078c03a80130e8e16e42d9873b0e7e157481b870d0e5a0bbc3f34013819603040f98cb10ec6078c00987950eb61c4c38c831f06020bfc3b78b4f0ebd1c6654387188eb701d43fb85b90fdd1c4e389807508621c64402881f0b5e2ca4409471980ea16e42d9880116521ffa389c0750f8616e43df401380ea1d8c0f180130e261c643c287c30b661f042ae903715ba22ea38cd28500ea10c43cc881f0b66203c1cd855d05de40dc38c471380ea1e3c3fb85b30fea157481b8add0e25004e9428075010a020c0408797103e004c2d9831f101e0bfc127875a8f2f01d43cb8e211583140c3ef479780ea1e2406081e3019a021404185b315820e6c3cb855d206e0bec3888da31afa0d9413e8b4f0ed12b0630390cd063d2a1e18f839b0c3a181c2e5481982521c123f3c39b0e591f1e28684e48f3f1424740479580ea1e542dc879e8f131d8c06580c103e63c9409d812500ea41b43c78e8f0f111dbe03a876f0b721dea3d2c5030a121f1a3b1c5471ef11d36399801f00fe00ac013801700520d360a09073028909de00f807f0056005c0149072829700ac00b914280eb01d45948825105620d440b863d0fcd03860ba8f0880eb01d4067927a80eb09dc58f80cd01960e4403a408986c60c1c5e7407584ee01d41b1830719ea03843928819163e1dfc06780cd010620d40449285104a180c13e8bbc81130384949407581c20334014825304ee2c7c74f808901960e2c1a687630e9a01d42c3814b19051d3613b822d25210d36070881884f302140418fd084eb096c15f40e1811201a413b834d163e01fc0418bfd1d3e1dfc02c80cd0182021403f808301021c946c887a510560bec1778cbf1af636b45e28daf18d609e413a8473073e038401b8b04869b2c7c3bf8363060e093c67a91c104de09b4392856505d608347f6882484ef09dc3d242818ab6179c13dc27d0b9909de140808900b201a406780cd0182021403f8083010220ac3a6872505f60bbc54388190b5a202494288250bfa179c6e18db91b02330c5e5834d08e60e7c13e827704f6038401b8b050efe31c41a890e0950f005c0148647049e3f84909474d85022d3c3bf874d00fe020c1cb8efb05d6083415f4667978e177a140c74d0ec60a0479d8708870b339c0b28c728507058460a42818e9a1d8c17f8ef91e49052e0a887e680eb0164042807f00ea020c0408d4919722ee46b38c5d1aca34740fc80e1006e043c206839f0ccd02260a5828315a24a144128725050202243bf827d070902265a780888503052c1418ad10e4a4a144128089169e1dfc13e8a870502)) (q (ReplayFast.packedGroup 6 0x2c160e2880e8f4b16141698f530d4e1b6c3d24023805a0ff43d68581004609245bd4023960a00a401183fd162e01ec03e8b7d170e0b542438b5983a6037455f8b4382062d060b28b76962f0b4c23880ed03ea3b12582c0290046072c0e18b8d16ee2e0c2468e0895ef0c4487d9106958b11c423d847717122e145c380851ced1b863368b77091e108c5b082cb01de07dc7a98ec9201e2e342378fc300fa1b82560c2db1e0521b62f283df0b491ec603d82a70d651dee2118e4287fb1dec5c483fd08de2b121fec3fd0f622ddc5608abf1706076c5b98b170ef62e240768b05170a21b45bd81bf018a059c9208b8b084637841338b791ffa2dfa561c167171503b607680f115ed0ff62c08b05170a2b0c55f841d160a2e1406c83fc958716045828b8501b20ff45618b0508362e12582cb05168213c45624b418ef62e243d88b7701e211b44368b7b00ba06fc5c181d716ea01e45a08b430cfe3bcc3e483ea968721b45bd82cb16fe1ec45bb879982ca1e625a0c86d0f822dea3ccc799157d1dee3bd8ac1970607440ed8ac116ed2c8e20c8e42962f01e45ba81d717051c5e1698716961f081c1514b0d8aca175c2d14ac5958a2e32436c86d0d7a0594582cb7303b62e0a57ec0ef01d62bde5bb866d157d2b465768b84958f1dd45c14ac583be2e0a561cb8b1b2605c40e78b7690db1ec45bb441f88f611c423b8b8517122e1c20f8e428fbf13c41f5474d82ca1af635c8abe8b272dfc24ec25b17010d46033801301ba35c416382e305b22df45bd8b7f00f607ec1a88f5301d63f7c35385930d7a104c24e8b890b8e1d345c347a588d212045c4841301da12923cac59d091e0ffa349c40d0b0e1a4a3c4c1031a591b6612e879516fd1ae612f8b808cdb35d45c58049171e03f40398e69083a2e243d28b8486a3004c2c38585170a3e845c842f58c1203cc16382e305be2dec5be86d916f21a74748878885a301ec2ce8b8500be2e3c06f80c9018a031c06082d1157e040407e81d317122ddc5bf846d0c160b2415387df0d650b462ce8b85171e160406f80c90076103403586b50cca19b45c38ef705a21ae45bf82c9054e34fc17a85c50c160e8c5c4845f089d0b460838b8905a211b42388b850b3a2e42168c10316ee037c062807b10da0b445c18b910b2a166c1a88ac182ca2dca1a8c35102ba2a1e08d912690db01640b286e316e607045ba8b8306a234da422cecb00d5207e27887ac90331afc3ba8e570d622e142c083eb102710345c7480f88de3c42253ce55094e20162388b88894f0b342008e551712182425284a70be520060ef85d718551ffe5c0825716f11fde2e282a2894312845bc41d380c203fc06e40b3816602ec236846b08de11c45c28b87171a2e440428fd923d2074c5bf47f585960b3c5bf8f3d16f91fbe05980bb067e040c236846b08de11c45bf8b85170e2e345c881d31fb11f9e7b98d6e86972e041a58b728fbf06fc0e181c116e62dd43ebc11902ad1f262028b8e8f870fa43e0c587171d1cb60e581c90e5a2dca3dfc0fd067e2afc3c7803b0f511ebe01d86b48f5b05745b945c388f2170c5c647a981da01aa3d2c01301fa01843d4839f170e1eb43d2848b0f5e161c5bd82e501ba1ec60e88b828f5f03f43c7806108da0fac2738b8d092e2e0a3d4c7a90f5b2e441a1879e8f5303f43c7846d0f4a0fa41f3858709d6139c5bd8b73171a0b940e784911dcd1e9677986d70f1e11b43cb879f96fe1e661338b808f2f03cc30584a48f2b0d0c5c7478f880e100c55f8d7517151e2615382f48f0b0d2c5c046cf873e3b6c3678ef31a7a10343bdce69157d1dd61a28b808ee701ec71446d98eda1b623b7c011159d1db607982d3080e407a3b5c45f24851da624b85f180262e3a2e1c47308da2e1c5c480851e8d164e05785850d3a1a9c35e85c30b8a171c5c385931475170e303858500260b2c24e85f108f611c423e8b8517122e3403381df0b8607ec5be82df0ce23d1c5bb8abf0ed2090c36fc3350725170e303858505963d4c35386df1d62170a3b4c6a70dbe170c0b88c668d47181c2c282cb0eb601ec03c800d16fa2dd43518f5306f20b7c15286a7053e1af42e285f28eb70b2c02e8ec50d061acc0fa81fb0d320a945be85f31a6639e42e2837522011c5e2c280030e2d164e0df80bb076212543a6833f16ee07040e285928e9b121c03386070b0a0b2c6b88b7d0d3a1a9c35e85f30b8a117c84d46d9957e12861328b80876302ec5c48343170a12841d88b828b272e342908b7489430ea42438607147e114c22a85c509421274253c6990db10ec65c48343170a0ea40338585017606fc00982cb094e2dd40e381c916e62e3428e8fd902ae056c00c83352282090c2b286a707621b6c22a8f44894f14845c681cb16e62dbc5c040038006003474941d38b02074c24680670b3a2dec5c782cb0026129c33880dd171203f455f84130e8e164c5c3474780fa11ac33d44a7971e16745bd82cb0b020b842fb8b7d00f607ec34e8ec50d4e1b6c25385450e832e2439bc46b0dc3390c5c344a7880215145c4860b08d6129c5c384552135164e2c985991706074c173839307220c3c317851d1d6d1aee5b9835102b90d0e2c184050c1203cc236834307d23bcc35d43438c1203cc202846d06861aee36b84a4868700440048609059a03cc35d82f5054a) (ReplayFast.packedGroup 6 0x10e608c8b7503820da45c28355170e10e4276c5811fb110e605c8b7b00ba04645ba80790162009c01083fd03ce037406f86830d321a0476b8369170a0d545c382c717222e0c085802f0d4a0cd41ca836702f6144422985c50be61a1c5c74369858e2e44013802107fa079c06e80df170602e45bd811916ea02c42c5847b08722ddc0e083688873037c336833f086f1e3c80f8abe86ab10dc5c282c7172211dc217802700420ff40f380dd01be2e0c05c8b7b02322dd408e80b1021600bc1ff858106aa30ac5c64437858e2e4405c8b7b0b1610da163c1e70c020ff408c811b023a2e0c21c82c7170e16045f4843717090b1e2e985d7058e18ba21cc1e70bfd10de013802107fa079c06e80df170602e45bd811916ea02c4239836903822ddc336833f0f1e196c55f436980f21a9419a8f3086ab017403c81c90d4a1a0419a8ed7072a0d9c7e342c786aa30ba0f3c0b916f6079c1638b7d03f611a408c8b7500f202c41b48b85091a123c5c68b91039219847624369886e2e2405c8b7b03ce0b1c5be81fb08d2017408c8b7500f202c40858439172212442458b8d170e07243e486810cfe3b1476b8ef30b1216347e3921d06d213b221cc1fb08d204645ba80b100322b3c2c586a70ee61b240e48439171a0e7c2448b86886f079c1638b7d08d203245c180b916f604645ba80b1004e12043348483170a2e445c6858b03921dca0f3c0b916f604645ba811d01da1a445c48b910902120c23f8b85171a14b45c3858b0a2a079c55f80e916ee152c5c584e710da29b20f3cb7501da2e2423f8b8709062e3428a8481172219b40da85a50cda2ddc5bd80ed171212045c2858b03ce21e2163cb83058e2e041a3872e858f11a405c8b7b00ba04645ba80790162006434086830cfe1a1476b8ec91de61b441638b91086e121c23f8b851712162c3b7843988d203241f486f1087110de08c8b7500f202c423480b916f601743408ed70d0a1b441638b910cfe3bcc0648b83021600640168b87086e0a8c1b38fc7171a12342418b851712162c1cf8f2907d210e655f840100e510de5c38b9108d201e4058805d0d0a1b4433f8ef30d061a642e28c9d086e14545c6848d09062e145c4858b073e17cc1f4849b086910de234802f003210e421b839f08aa2e141eb841d08362d9c55f42c788d2042c016848f0922122c5c28b8d170e14547e3839f058d1a46010802707fa037c07680dd090a2e22335d23907d919862c28b8e895300bc010802707fa11a4238847b089e2e245c284a91a8102e63c280b88a3b11ec36c8abf080e1984167c583171d02e608e811b005a094c05c8b8503a7165c2cf862e8173047408d802d04a616545c8858102322dd405883df01721ae455f82cf03a607245c6848909062e1c5c487950e7d0b3e23d810b005a03b45c4847f09062e1c5c68b8f073e145420683e90d9e1b045be868f0d9a3f1c163c43906ce1fda0e9c5950d722afc5c8847b0b0201e40e940b9823a046c01682530b2a2e44010802707fa037405c8abf0db204045c440b9804e00841fe80dd01be047408d802d04a616545c8847b0b0204645ba8079016202e40e9c8130cc102e6013802107fa03740e481c1171a2ddc19f8e010e7d02c601682c703a61a445c887af04a602c45b9811b023a1652058c027058e00841fe82cf0d222e4401681d30f5e094c2fa80dd171e16043628b85017a02e408580b102a6147455f840d02a205941f58b8116ee1b2412b866f0f7e2de228ec66d04be49045bb415397b6054c5c684eb171615043a68b768163009c163802107fa0b3c3488b91005a074c3d782530bea03745c785810d8a2e1405e80b1005e006434586890d9219ac563840507d21f7c1f58009073e2e34275806b170e14ec5c58abf0a3a148491a8af923ad2b1e5c4833f020220065bb87c382ca2afa3d7cac703a51e565c2825304aa16048858b79157e1ebc5c746c583a61b143488b908d8b00bc3ca46918d22074a167c1d3059e2e44348c2cd0b25180e5c685fd9f8e2e1a168c60302a50b3e0e982c7021600b41678485091e12442458b89170a2e345c382d104a60cd43e485fd16e613c45ed86038d8a48722fec02d03a60b1c168878504a50b46167848f170a122c5c3839f09222e342428b8903a602f4085802f003200840138581171e10141f486c10d1e0b441b391251f8e16540908b7485a30b3c2c0848b170e12445c6848f170a074c163810b07fa2e0c1ca8f37066a137c5b942cf83a60b1c0108027005a0ff406e82cf05462df42fe82d10ffd0b3e01382c70042074c0178019224a0b3c2fe85958b2a4712167c02f06ce074c163810b07fa0474266812116e6114c5ba8b870c0616042ce8b85161614ec5c641d3858e2dec1698b910d2217fc5bd82cf16fa2e0c3e183790d220b4c5c883fd03a62e343fac801099a14ea0e9cb7b059e2df41698b910bae2e1c2e28b830f860de45ba836705962dfc1fe8027058e1a440e98abf004238245bb80bd021614547e386950da210e41cf8b8515da05c45c547c396f60ff45c182cf18be2df2348cb7b17060b1c1fe839105a62e442458b87091e2e141cf8491171a00843fa8b89059e2df45c180bd02160d9c1bc8b751f8e1a4477987c90f851fd61698b9107fa12143fa4b6787fa364c7778b8096c3072c0e48b7316ea046458bc3fd02ad))) (q (q (ReplayFast.packedGroup 6 0x162c1a883fd0cd6129c1aa833507162e0a335c15316ea060c2548b7f02060ff40f9466989522dfc0578b73039602e45c284f102a62dd4058810b07fa0b6c348834f1dbe17f419a8b771706040c1c5818303e50d3e0a98b75005e00b403d807d16fa0d3c5c345fd89522dfc057879916e5170e2eb8ba689532bf4253c0af16e6072c05c8b8509e202c4229c7c102f50d3e24585d70546063c229417b960648ec1f6415381722e140578b7300b602c403c81c702a62dec2538b7f0b862bf42c0817b171a13c423c86850d9219aa0bdcb83004e129c01085c302a602bc0b991e101722e140bd834f0b4d05ee5c18027094e2dfc254802107fa2bf42fe80dd015e2dcc0e3807900b602c40858f130d1e19a419a839506ce180c0bd466980f2054c5bd80af16e6071c2538b7f15fa170c2c080b10d49129e2538b91015e2dcc010802707fa0b6c3488b590bfb129c5c880af16e6071c03c80b9170a016c0588469091612442428685170e2e345c486c90bf9170e2538b91015e2dcc0e3807901722e1402d80b116fe2bf433d86850d92170c2458491090a2e1c5c68b890bfb0e7c27887c907cd170e2e18b83066a12a40b9802f0032008401383fd0cd202bc5b983fd02e6129c5c88b7f0952170c19a8b830d0e2e34013802101ba2bf40e380b100f2016c33d8f130d1e042c1fe8fcd072a175c1b385fc8d0f009c01080dd005e00647e68395224a1fd41c1467b8b862e0c19a84a9094e2e440b980b9170a00bc00c8021004e0ff4234847301ba2e1c7e685d70cd30e548928c2e8b8712a405c8b85015e2dcc010802707fa2e0c334846908da170c06e833f100119a65bf8afd015e2dcc0e3807901722e14058810b1dbe13c42758b8d0a7e2e2a301c511230112a621c84a782a62dec0578b73038e02e45c280b10b1611ec25484a71705137e076853d171112a605c8b8502a62dec2c580af16e6042c010802707fa12a426f80df01da03745c4848308fe2e0c5c68b871db22c2a26fc0b9170a11ec0a98b7b0b1602bc5b981c700f2016c05886830d0a3b2436484df159e00440a883ec89bf02e45c2847b015e2dcc0e380b100f2054c5bd858b0d4912a605c8b8508f6054c5bd858b015e2dcc0e3807901620cd4352835581722e140578b730216008401383fd01be03b406e8b89090611fc5c684df170d054e05c8b85015e2dcc0858021004e00b41fe835502a6037c0768afd17122dfc16b8f3515823d24129847f17222e3419a8b87171e160c26f415382e60d5425480af16e6071c03c80b9170a02c40a98b911702097c5c78abf0b063c7a0a9c079015e2dcc0e380b100b605cc1aa84a90d021a2405c8b85021600b41728253066a054a254c0b9170a02bc0108027005a0ff4234847b08f22e445c682e504a603741898123099a46021aac173015e02e41aa84a917122e0c17180af16e6008401383fd090a2b1c06e458d82021f0a254c24f02e62e0c17184a90b0202bc5b981c700f202e45c2805b016211b428e868517221b245c784050b131f7c5ef8b8c895302e4057869106a90ffe2a08b7686ab478486885a10c52048a05ccb83015e2dcc02d83ff06aa16245bd858d16ea071c05880790cd21a0c34c8f130d1e2e3c2ce8b91049a16042548335021600bc00c8021004e0ff4343838b06ce44940e984cd02f617cc05c85c5147614ec301466986aa16245bd824d0042009c1fe80df01da03742408b888b1b047c09081d28b1312a40578b73029a12a45c180b106aa16041ff84a7066a0ff41c944a785b20b7c5bf8b7d15fa1dca1ffc3ff1705107e35c8b7a87ff0ffc55f8469005e008401383fd083e03741738b911cca201220fc07102021d021ffc469015e2dcc010802707fa364c0b2841f16ee2e445c182e70fde03721aac02f07fe12a419a80af16e600bc01680db08d21234240848f04a62e345c48b9116f6072c07683fb16e610042538355157d12a60578b730162042c01784a908d212342438481171a2e1c5c481cb00fa03b476f84e91716162420d83fa8b1312a42468b8d015e2dcc23481cb09022e2407680b1090e2e1c03e805b0d0a1b6c2478b91019200641f98073157e2e3c2098605094912a601784a907ed13b69088007047904160828b90895302bc5b984a7157e2bb46c944a78cda108c5618b76894312745bd40b9891a121c5c68515170d02be05c80af08732e441d8c2e7170502be05c80af06d32dfc1a8c2d9170502be05c80af16f60b1e1718b82815f2bf4057811916ea01e41638b8d08fa0d4455f866115fa3ff425043558e2e2e3a163c2c708e211ec5c4921b17090b1e05782c717050d46057811916ea01e405880b901b600bc1fe8351170a162c6ce86a486a30ffc1fb8581080219ea163cafd0d462e3a057c0b901b6031c08c8b750162008401380af017607240e08b8d16ee2e0c24b866d05c62e4455f8b7b03ce2e14409901e83cf0ff4082c351171d02e60178021004e0ff405c8b7b03ce037406f82c717220d545c38369170a10e45bb81050f122dfc25383f708020ec45c744a7804e00841fe81e701ba10e45bb833f058e2e443c48b7f0c1211c406f8b8301722dec08c8b7500f213b43ad443986d22e141aa8b87058e2e44013802107fa079c06e80df005e13b421c8471158a12a45c48b7f0b8a129c6a044ed86d22e141aa84ed170d) (ReplayFast.packedGroup 6 0x1060208b89002200d45bd82cb03862afc57e8b7301d216045c7835508f202e2074cb7300822e24008803516f6070c55f8b8f0b0e06a477480b9971a15144004041802200d45bd82cb03862afc57e840708da1f0432d4035858e01941fe803517123b8c5c380b900822e1205cc035171201941fe84810171010601a8b8900ca0ff40208b8d090602e62f880dc808300d45c48065171e00440e18abf07fa004c06e84851722160c1668b611df900d6032801105d6070c55f83fd171e004c20980dd006a01045c28343172207f4248848b04a62e345c3833505ea0d2c27882d1243a0014364866f004500d60e18abf171e004457e800f07fa02e45c2859d091a121c5c88b8d170e093c124815d006a0b3a05cc58108d2070c55f841300220d0c5c8848b170e3ca477986d70f2d00d60e58b72802300445bf4023880e1ea2008cb8f0942004400983fd0b0a161c5c88b8505b63e7a008c1c3157e008c031806500ce2dcc0748b7b170a103401a8b83170209845bc81f7007601ac33286bf1da200447a98b91017a162201ac02303862afc0338b85081a01945bd806301d20cd401a8b7904c22e0201ac24100762112011c34f1722004c1fe802316f60d4c1a880dc804702e41a78b910026070c55f800f07fa3cd40118b85049e09545bc82d302ba03a2011c46905ae004c00783fd1cee0fd45c480ed006a3a1c128802281db070c55f82d700260ff473b8b8908261814076873a817302e425042d383862afc206803b08d2003c1fe86b500d62e1c33284890d7e2e341f587df0696207a05cc34f1722004c0e18abf07fa0b4c1a980dd01720da45c2847b06a90da60e18abf02f6364c1d0841b07f10d4e169801303862afc1fe80db08d20d4c1aa8b851cee12342438b89171a2e1c30284130e8e1e940e481fb16ea2e0c5be83791bee07dc5bc4355881a196a1a9c1c3157e05ec074434f8026070c55f83fd015e0b6c5c480dd01da11a4247848b170a2e1c79486c71d921ad401d8b7904aa2dec0e18abf07fa1a4c36f8b8283871e7c0e18e691711070e20f800f07fa070c0a94205859611b420285870f2e1b5c7798ef50ced070e1658afd171e19b45bb81c3040a2e142368405247908163368b7703862e3c57e82051716108c39b8b8317021a8c1328b910dc22de2102c2050cda2ddc0e182cb00ba2e3c3058afd081e203c5c6841d093108161658b8f00fa02dc0068b870752121c1028b8b081e1e5c36b8ef51e5a3d4a102c07d0ef62e1a0fecb9109162e1c2488b8d0f920e7c03e805f01da11a411d81fd040a2de45be82c9069e1ec4341867f0c163c6c7798d3f07ce0fa42e484ef0b210d3e17a872c80832dfc3058afd091e121c5c88b87069e07f41028b7900822df21a7c487170e12345c6848f17222bf4007825305ea1af4167c413059d0bd60e5834a859f01f416684691e4600d41d08e868487003c1fe84eb0d75004676886bf159e004469e40b18596003c1fe8eed1dea13b40588d9282a7055c5b940e981d22ddc0768153171105ee0078b1682a7152c6c940b995fa0da2058c33502b902be0838ac0801f0ff40138021005e02e45c2815316ea003c234847b08f211cc2368b91171a2e1c5c48521089a0ec48dc400f815e2dcc010802707fa003c5c682f502f62e4424880dd158e0bd40078b8d059e090c1a98b7b01722e140578b7301620d3c5bb81c308a50d3e05c8b8506a62dec3c78027004205ec5c8800f171a47a45bf866d157e1f047f9417b85ea003c5c6802102a62dd41a78b7f1ebe2e2405c8b8506a62dec2c582cf048602bc5b980b102f6070c5bb866d086d0d3e05c8b8506a62dec2c5800f171a0bd41678243015e2dcc0588021004e05ec0e18b770cda19c455f876d17110bd6121835316f602e45c2834f07622e442c58b8305b20b7c5bf8b7d05ea1a745c486a70d9238647338b86869f10e40a98b75001e2e342908b870a22090c1a98b7b01722e142c58e2d1706171c16f8b7c8487003c5c680b9170a02bc5b984eb1716137c05c8b85015e2dcc2758b8b001e2e341aa835316f6090c19a8b8301722e143e0835316f6054c5ba80b10ee62c445be424381722e141a98b7b04860e2c5c8834f0f8202c41a986a516f50e2e121835316f602e45c280b10b161a940078b8d02a62dd4010802707fa01f45c384890a42460406e4243801e2e340a98b7507fa036c121807d170e148429d424386a62dec0578b7300b602c433f8ef504862e441708ec316f9090e05c8b850162162c1214353858e003c5c6815316ea008401383fd06a62e4424880dd170646040c7839086a70d4c1c58abf01722e1424e873e871702e436c8b8486ab070c1ff4353801e2e340578b730042009c1fe8b890ce2120c5bb858d01b90b3e010802707fa037c07680dd09062e22007c38b16f6003c57e8592801f054c5ba8b83001e0cd4016838b16f60b8c1298121023e16545888b7d00f62e442c080af16e6072c05c8b8500b602c401086850a3a1b245c487df1d1a129c5c392411dc22dda007c38b16f62e0c17180af16e6072c05c8b8509e2054c5ba8121023e02c4085802d17b61a2c36482cf1dbe01ec03e800f16fa2e1c1f683790b0240c412985d906a618ba167c0b9170a1a445c882cf06a9129e12f8b8f081a2afa1c5c38b0bfa2dda1c5c4a916fe02e45c286691722)) (q (ReplayFast.packedGroup 6 0x1aee6b586ed1b1d1ae61808f688d6f300c9028c508d6b1ad467086071a291ad6305860519c91ace358825305ca48520cec19d0731081e31586270c5a081c8188ba70b451ab62388be08d4f328c90f8550832f047c0cb44f3897e14cc27946a58c7218cc4c246a39f7219144d146a181e21c6234fc441251d00962b8802488e711cc7fd43f580c20fd234cc1071b351a4e01b925485b30b647db46918916485a215c19d243107562158702833307540cc40fb81f62b22345c31522790c4e18991288d130064695443b89be10ea343c311220d1a0e72186ad08cd17ee2fd826e8cf7014c09f467788421c0a338c04f0746118c1eb466d8c4a3f5a335c139026630f2334c3a11da917c62f8893a8cc317ac306465f8c7e193a32ec1ff174d196e7d2842c8c2b094410545fd860a3aa228cc1750a3117c6729891c8bcf12442ff45c9897647aa2d8c50323a1164e0958fb4893b1274358837c8b230f4c1ec804f08cd16362c68ab30bde2ae22c6c5e90bd62ac21c2cab7157a179c55d4217870a2cc2093ccf31902059459f405d83ee0174156803f00ee1a7c10b86730cbe1974350812704290c6604582b48237046c18c4589888a498c2668053028114762848a5089db17842ed82e10c010b2e2f582ca89bf142c281850913f9114e229871f17290cf60a8833c89530a6410544a780a6138c74b81448943334c62d8165162912761718252891b075c1c941fb83f64912241d27f0aed12062a986151eda177223cc14d0c5248d223bc5bb0b7228ca234c16502ce2b2a0ecc067227106460c8819703b21492229c0870e3e314c1568c628873039c01b86e71e5110de1d683f6883f006c0168140881f031c66643ff805a00c48a78c8507b10ff609b813118790fee029867c87f31c34095812912250fd607e8fac87db11d46c443eb8372012c0db43e980a201340dd43b185224a1c505909687173d5c8bf837c86d3044c0c94223899a132c1114355a21218ba1a9c5e10586122c7e54035806a341c1a985bd0b6e2a821a9cd0706a62aaa0c0c53903010d4e2b88d070b610d46018829b05420b845ab434f85220b0a1a1c13706850d2e8848330868b08946e043438462003a19fc62f24da04740ab433b805e007409f42f5810a019417290b2816702cc5e48bb5054e2f0a169c88d025224f2168d1e705a22f940b78ae685a305a40b18ad4859f01dc16482a90d650b2e2d6860c858f2cb439442ab861a04c458d4243867613a475542418a06319a11ed26b057a17947c541fd884a13920f3c15b23c1070e14885e082f70ee4019856d053205320a9c13d029f0154007414d888a1782082c231027a0cc2076c1e905de337c67285c719ad03a61dc8032814f03ec05340bd85ce381205dc1431fd102e60308429219d02ce0598d7f055634ba059c2ad0552349a058c1d7235d01060788dbc806b285c6eb8a1b145d008e2fc860109161782008c43f07c5001e2318e7c800705ec5b981c3157e2d04003800302062dfc5c182c916fa0b345c882cb16f602f40bd8b7303862afc0088b850046199440c824309e200d45c540238006040c5bf8011170a001c1658b7b0f7e1ffa008c00717060b245be82cd17220b2c5bd87751cad001e0bd8b730006070c55f8b43000e004424a80030186070c0598108802305ec5b98ac70005001e0038b7b1706000c5c0834523c5003e1848330800f001c5bc81f7001e1994768823d1706000c06f81c3157e016407680410dc5003e0038b7903862afc01d817b16e6000c0648d9302ca2ddc19f802315a1001e00180c3001e02c433280070d4e3bd476486c9002201ec03e8b7d24fa2e1a008c1c3157e000c0bd8b7302ca2ddc19f8d9301be016433f8fc301722e348078b85080e1adc0114007800605ec5b981c3157e05945bb833f0162199402a800702062dfc5c18d9301be3d4c11e858101da05440088b8f170a1a8c1d0841b1fa62e42003c1c3157e000c06180c1001e07d4003803300460e845c240b19706070c55f817b16e6000c06f80591da2010437180ed038e3b0c5ba8b7d06f21aaa020c07b00f200345be8b7515c608f201ac5411719004600180df08a5000e0208b85000600442468b61171900460208b8503862afc001817b16e62e0c05d83fd038e2dd4040806703962e3424b8104800705345be8083017601045c28067002200d45bd82cb03862afc57e805907fa0e84058867f00fa2e1c24380dd05c22e4407485810006100472140e9806a2dec33081a8816301045c280b107ee02c40748b89017601045c28011006a2dec57e848f090e2e445c3860900fa0fec2c0875b1705053605d8041170a004401a8b7b0596070c55f8afd00b20ff403d87730cfe16041d080b1199e3f4c1fc8b871722036c2e38bb3170502c60e18abf002200d45bd8041170a100420d80b081d303a40208b8500ce12041fe8b8f00260ec406e40e997222e0c0208b85090202ec0e181e7157d02ee05d80e9171102ee05d8b8d170601045c2806708e211ac5c88b87010a125a074c041170a03a45c8847716462e1a074c0bb171a2e0c0208b8500ce1da205dcb8300822e1403383fd08de11f423a8b8917222e1c1738ee28083003c1fe80e90176055c02040ed866a003c1fe814d0f5903a60e18abf00222bf401a8b7b05961f041aa8b8e8173003c1fe814f02a5) (q (ReplayFast.packedGroup 6 0x44fa543c01523e529b600a913a94a300545834237802a08da50dc015219d286600a9108942f005487e49fd802a46e24c2c015220924ee00a8ea0923b00548d548db802a4492457c015225922b600a8c8490f300547ae486d802a4232425c015192520c600a8f8e905b00547004827802a35c240dc01515f5205600a8c18892f005424b4811802a3d7a06ec01501b9202e00a8e54806700540194807802a3932402d04711fd200e0f4839a8ffb31b48608d0a8fe71ef45dd47f1945e1fa64e787e39b2e22da3eec0a505851f6661b864c8fab25942dc89668fa718ac1878bdf0bb91f4614890f9038517662ec838282f700541e6817a856318b415846638cc60de491a4663888a05342ef85650cc5055664c925b0c520552010d22d027600821f4c015030e0fa464b813710890556222814d02aa14a23e7c0150f5e489c01943e9801e0c240c3925b07d233148a947cb8f7a18ba3e2c317061204fa3dec01516c51ee61a1878a8f6b00548e747b3802a086c8d5856b0f611eae04c87848f4f077469b8d008f230a3405283a5002a44ec019837923791e2e00a9019192e0a343d74783a37606f23b2c1cd035a07ca3b0c015026e44323abc02d051a46ea3a4ca8702ad1c6625d84d681ab0354196466d8276035460446658662035631684e481a715340de40d1841a2e62030ced10cca484202bc51108990056068805700c2005427b879081a30054879805780ae0054286878a80cf04ac626405780c2015c3c187b280cb02ac0da406180c241ec030801509ee14343f187d10976019403385a50bca03443e88ee50e910346903876120d620c2031c22518110186030801509ee019403385a501aa034c05f86471c9e1d5a030c01509ee308a00ac66d00ca019c2d2805701aa034c068806300c202fc3238393002a1ee43b087e3085a05446448ae90e3205c464585451895005600a80d300ce01942d280d5017e191c1b285ff0eca20b412087dc8ecb015c3b287a70a061eac4258fb3078a1f523d3c5030fd11d96323806318ce1d943f48151194a16e440587a1845a2e62336c66d00ae019c03087b3102210b424a881b0f42319c40a47a18f421f2c27e87d88f43015c3d983c50ffa205403280611b6e16e41068ce90c251e4661187d88cdb1e44336880700c2019c02b87b9085a125441382cb10611e463368783078a1e2e3f191910fa11e0e336907a8e6b385c6b685871bfd19b631a8aef20ba015c3da8803078a1f6c3e74145a3423912061c20d001d00862a08fe6802b019c031806100420054061866d09a205141688fe90a821cd43a487e3025a2f9460b84f118391cd60318061002a0084268814505a213dc86b8e530e6919b63c8878300c6018433687d10a1a2cb41cc466d81861e4403180610cda1e2c3d0466d80c601840108015028a1f4c3f982d08187018c03080c30f4e0b1c27b87bd0cda319c3e9466d8f4e0184031866d19de1ef416384f718ea019425080d301a2085c633839323fe206c2c58663024d1e6e18491b08cdb1ef403180610f4e0b1c27b879b0a5e1ef401080c3002a1e9c6688141024a31d4031806500c2128406a83570cda47fc7528c39192e3a3c093858b0fe11ef606187d10f4e33440928f070fc51e9e3d387e301861e9c3e887bd024a3c1a3d3c805066a034406180d307261e9c0a887c520de1fa2402c0c3100a3f94318864f1097142428187c4900b20143a3864e8f7b018c030854d05a11e9e0318c7281871e4406880c300c601843d381f30a1a04ec16847a78f22018c03087a18a1a0b1a3cdc8050c9d1e463c5907b00ae018c03082c709ee319c3de478ba0da1e0e3d3878318ce1e823c3ce2709e2329a3c1c7a10f361e2c3c184fb0f0e212c2dc83c50f21212e3c5863d0c99211631687af103f0a641c1481980a645b2409c291198a0e04315830f03be3d445dd480f898a3942402c6370c721d5a400c3851c2d1ffe2ed85e105c2493a3fbce171c0e171c6c74531805e00843af85311b811fd6302860b1b911fbe81882bc8fbf271c2dd89ae8f932864554907f1571068e5e981a319e11f0e4578d1311591f061d0841d01920fda1c8c0cb163e0e42352c9e113ee14cc4f4446b8c6e1a92048c46b08ae127c78780908f7f0fc486847b18c5e1ebe26684cb00651296238860909491eb62af86c909d91ea60e1848b17751e963b189f48f3f1e7c597860916d11e7e302860716551e663cc81c1038e311a3ccccab18811e562b6828f0bb90a0e1418b308f1f01ac349803900051e1614882c08ef7122c9044775831e1dce26681228edf020c808476d80f23dba382c03b17c10dde0eb83770e091da649184fb12311d6e46a88d91942234233fc4490cfd1d3627a8a888e8f1d1c27e850913051d1e4b8850312f51d0671b86071b891cfe55b8abd0b5a2aba39dc38d224a336a39bd10523c91cbe46888d50b5a2332376c2a90dd91cb61738cba8cff14dc294458d80f60b2433f43858b1a0e12394c29124291c7e31684c7099246ac604451f8a3e328c272471989ce13a464147178c4e18ac2d1470d9b3e119a378c28f0ada4722373c28f04151b86245844c8dbf2b5c0b48be68db30e7415f46d1804e04fa367c27324d51b262fb83e28d8f43c47c746c591b6212c09789428d83086411380328d7f220c2dd888c8d7b49dc0958129122d) (ReplayFast.packedGroup 6 0x1ee44fc808b1452246401a822d139a3df449a800f024a07a40d547b9806a0f2c3dc89028f631f0c2db89628c87060c2a681b689bf137c2db87c312321ec432189639232393c2818a088c8716cc51482ff0c8623f625c90e68b6f16dc2df87c30482265c31c864f09fe29f2458cbbf0579137e26f88b090c723f427d88fe90c321842d988629173393c48c48b1916222e249ac9350b6626aa48cc24112c616cc4b248b18a1622c245cce4f1171240e50085b3140522e63e1824121b2258a458c5b70f860904727914b12ed1f0e3e18bc3048247dc23b47c39786288c120847711621f0c459c22d142d1f0e5e187c3160522c65e188b104823dac23b48b196c21f0e5e18a23048211dc1e587c3178622cc48c8d9712051f0e45887c311712d865e18241144611dc1e5889b12ca252c427895b05de42e418c4a178026285a581c24116c122ce5118bc3048211dc1de83d10aba2c0c87347c38f8622ca5e1c50b048216fc5c8c7210c9d2c0e009862516052e2e1de830b17112cde8918b37081a37625aecddb081a2ce2531c17316b9289e8108e6d03ae4692511c4df04822dba4ffc5bd0b7e2ab24d6c91d001d24e656a85a2926b27042db89ac923323bc2df88f6916b16dc2d988b49227032417d4901a02e050219fc55d1fc20e8488b432f877a2f22120c9ff067e0f14120833f13fe0cbc3d883bd23bd0cbe1e5832e8f631ec42d989008f63240c2db893484830cfc4ff83c50f6216fc2d9833f13fe0ef48ef8a090482289a3d8c31b067e27fc00987b117320ef487a820d078a2f2448985b7141a140c5e149139446142c72547b18f6227fc1e2833e8f631ec42db8805941a090451847b197e22e4219fc9ff0f620cfc5cc822d100a2464120890c900b14244ff833f173208b43d89048867f1ec44ff8a630b6616fc402808912260cfc47e480593fe022453185b30f6220148378938900b298c3d885bf13fe0cfc4024a638f6227fc53180891229298e4ff80890f62276e823891e8f6327fc18d8b8b0b66298c5cc820d0f6229245e147b193fe298c5cc822f041a43d42af90371716004c323824f223a2da47f08aed24920e845ed898523b22b1c5ff83130f620f045e0811d04c228fc179827317e62f9c56f8c6703c60e644ed4bf3825a142461d860b1825298e5c585b317e229245314bf193fe191c2ae824f067e3f841d091d897cf22fc7208820867f093c0098fe3067d2e2e8aa8b8a97cb1ebc2924a63a1ae319c5314bdb80262f462d48bcba1ea08bc019433f8aba191c7f085a307e60cfa5e1c64f18ce2f0a19fc6471c7631bc19f436198de0d825e4c55d07a22ea25e2c01310612f0e30c8635063a24e25e0c41d04b23f82197d0f500260d8c183822d0afe0cbc2b08b8923e12efe85682c0977b004c2bf8ac387a22b0a456c3bb115909461289116977315741dd91d88adf15bc80b4a478a0614245234a498a12140c5244bb5876a286a5d9cd0109122ec6262926284a309445d44b2d820a2cb25d7c4c50c5d2ea64038ac6974b0e1c1c480dc90f32e7443c4b89827a2e22335c6290cd613925d1c76103792e7602984e4972f01548a64b958a1628425c9c5090a06243228ec5030a392a2e1da803293ff27fc2d785b915162e467298a7c971b1f6c5264a8b951627fc2dc8b8d171f1d8c4ef4b8d8a062f444ff4a8b93fe16e42de8e5310ea28345e88509149a2e342f285b9233e16e432a8a8a971b093c323801320d2168c314866b083613925c5ce5314992e2609a80328a3312fc299851886bb093c323830706c60d661ac835d03b6055c0888eac970f2dfc2d98e5314e527fe5bf89ff170b394c4ee49ffa36e18cc4ff839697070c3c933837e970309448e04773830a1dca5bfce5314ed2df6089814096f7112c0e147b9a08e28321a1c309068633140c187f28e3f061c184879b0f72077c66d46f58dea1c7a4b0c13b0dea25825bcc0a50371197e32f847712ce28cc4d78b790faa284a5bccb65141d1f567558f090a5e05cc68044778faa11dc5bc85b9048228325bcc7d508ee090450349618e3e13923eac38f12d211dc7ad465f8cbe28cc5178967135e3914139906b0bca17ac2f48a2524d628aa32fcb7912c211dc32f87d493ff181c32a49618a1227fa3eac7d512c111de50f847714612de6326838f0c7225a25bbc5f50bee03725bac3d307b20e8c2334b738c16382a5b7c46b0c9d2da62fa8fcf090e0f8a5b3cfdb1dfd22c644988b1098a439a5b1c45302d209fa5b0ce5312bd2d6640384e48cf7497433d412382460f340194b4385ee0be406e4b41903a13942648782967f1ef42f14b2f8592351a3c1c78303752c5e40e84e50992131c1eb8b17009e1e0a596c21f100d2cae09d8c0096473f6c8774ae595ca338a58bc81907ad2c1e87b8c329607201c124911695fb09b41348afb81fe01ca57cc13b0ebd2b9e2dc8e4695c7075c8974845883e0cc200ac01510891dbe00a876e8f6300543d847af802a1eba38fc0150e3d1b0600a86c08e6f005439b473b802a1cea363c0150d8d19ae00a866a869700541a54223802a088a1ffc01507fd2b5600a8c3c87fb00541fe4355802a0d52568c0151dc51f9e00a87e69597005491240af802a02ba05ec015017903a600a80e8959300549464ac7802a4502562c01525112b0e00a8c34958300549194abf802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33f43048cf69a5f33743058cf697f32fe48138ab089af437426b4d2d8b5a23422c9c59311a934ae3158ced143134a655785e915512a9655c8bf91555247e48f85b30b722a92693ca4505662242690cb770b493476256842c9a2f112c5f14d1594ce22348f68a9a8b27290c53385931119343e5248bf48e9b30ec3a64d079f72195a3a6ca670e9a267a682c0dd10160fcc2164cf38ad631d4743860099db110c2f04ce98912177a672c42904dd338e038826e97eb2a5c5fa8a6099c32cf4678816518fd335e2fc8cd699bf0a6c6414cd79c7e474c1c24cd591aa2ae44e38f7d133d33466f08073008a0cca666c477145e28946508a3285070a0c6394cc9919a16ec46a4cc38fbe26fa65fc44305e532ee4418a91137e03844c94ca39946267265cccb90dd5317e62f83d89973138c8fc46b78d6e2fbe0b58bee98e3141c2858870975b3f24276492d925a31c25cdc96107a511a65cd8469175932ce06d829f041532c69028af29957054422942e18ad2169410582e11355329e23b88b713f60acc4324c47988e37ba652cde70bc11f9e32487e69947222c4e280e11531325661d8cee99272a442998a7894633af446c4a219462288261bca19186d322e6ae816918b52c761e983d907462d5c017856b0bc20b8414d814118012c6672191150bc51bce3798b190b062c7259fca510bc1111e5bb824d07c6111c06e4ad1896e121456880cf167d321625b92471cee12142d24c83804617725b3cef116cd3206170829a98f331d473780230ad63a1a63ac5dd0bbe02143de4c719d160cca5b6cd17192a2db2635c053120131a602983d8875b16641d64c6380620fda379c5850de5317e1d086ea98bb00bc00e8140982330441994c558612003c8808c5380a62df215bc2b722ad28c66828a30989b14044614c47a00a2cf2620c9ab0b4930f661d85bb14f22a442998aae98772a2454d853315792cde59b8c3a95072a0c3da47418e8238fc6e386091c6930ee59e8de9080e377261bcb89065928c68288a30986b00d46fa4c2f86560cb40288e74985717245324c239bbe358c2c38df497e72fcc1994a2da07e15d2510ca21145930766408c790c1231a260cc50314f5304e40a83ea981b22040ba8a8e963713145fd83a30a552c3e6a88ad5158d0b5663687dd05aa2c3a0cecf05033a1aa248cc20d1f5d243626f838e90c7186c26c450594da246401944ff90c6141427f890c846708cc58d83bd07a22862601c3830e220da210fca23043e19925fdc4c519aa340248cc18315c61cea40dca51216d15be2b781408d8f103c40d42d785ae094a032c15b1a6e3e2406281cf00c90aae11982ab0d8d1e2e403828d1fb91a8e013891886872c7c1a144a59ef21e2a1f4cf7907d10086010900a81e703cc25244f38c6e1a8a1ffc63d09e500a601483fe957f03c455f42438c7a090a1a9c3530bb90b3e07282ce8173012405c4ac980fe2b22345c0290d1510e622b843887ff006c1ff4041838a01020bdc73302f52b168958ac49493292492b4abf88da48da422d12b157d08de11b884497ef491c0ad4bf380a630424b8c71112e126ce284850313652fc604e902e97cf1c448714bdb858a2f6c1614bdd8fba31b45edc2f705452ece5d8844f01b205245d94bc9974e16925e1c815036d2e461d983c306a92d8656a820a9607086c115832916b10e460668390956b13dc272843a87f70ee4541414f861219f41fd814e95070f3450c4359849e0d6253acdc1026a24721aec35d1401288e1e383b51712201c3e34a0189be1fd6235864c8e831fd43a04971a34a0df247ec24916c116c67ba85b080c7018c7cc830b078e2a2a26fc24109be280447e83c50e8e452c611897091fb090447e85b9140225fc31b8a230c9d2806500863911fa16e453a8817236d29d67298a749403137c5008a830c720f1432790c917252a0e26f83c511fa16cc5248e4e9403137c1e2822d1c9e16a447e85b31491247e55685af156923f612087211722090450084df0a1a2e345e18b03177e1c841b285b1150629dc48f855711fa2b6a5e1c4df078a28025dfc50d12c12e3e8238a7c85770aec6874b03971e21d42818b029723285c3274b8f84821c843278503171d2e360ac8f890992139253eca770b5e29f2581c24120b121fe58185b310fd2d86146820a94032804526c5030a122932585c7210c9e140c5c64b03910e16bc440431985de0c62514c241132216bc4cb4a238a0625fa50bc5031301280e52b8bdd14e528061208b90807737e45a38e131a722f5c701803b0b06483a4fcc6250c5244d24e6c0130c4a45644034975848225e42dc8974935712142ff49a983ae3d424bbd2490b4925962358c0c92c7060c0194959821e2c2a118c231012e0b1249ac42d07e20f6a3f7c7ef04d524660178019157e22bc144818901b9240e8cd8cda9173193c30b84d5228d22d6185830d10611dd618b877491670f1c1da8a1890c325644f185fd13511f0e422822b04361f0a422c32b066604dc50c47c38ec2286419647b987e21d82246c3091d121ee42468e6c8f730c247448b5b06f91ec602880328b6f0c2c4224561863a15cc47e862089bf004c3e184df006a16dc3d890f1206e18ac2b08b1b024a2e24481850909b51ec63e185b709be00d43d888b31206142445c47b18b6e1f0c43087b10b6622d42db87c309be) (ReplayFast.packedGroup 6 0x17d47c4850f04e2478c6f0820484e3143c1be829706fe06b40bf85f50a7615444fe83d2840b02f416341d580da07543e18013071a374a0eac06d04e20cb409d838d03aa0fc421d850f1ba107560368567140209c41958cf5065a04ec0ea8d4d071a37444108e251d6a0bbc6d041d584e233d419585671a9a0cb45e78689071a35fc12c81d50409364653387191511363e4968a311c2935fe2a682169a9b09545e6c5a5167f35146cd456780da09c4196813b0ace0fc42e4c43b0a1e17222b3c56700da09c4196813119ea0cac115821b179a09642d285f705362cfa5e6c56700da09c41968131065608ac10d8cf51b1e09bc6fb8b3e8bff0e942ca427180da09c43e18b290507033c0668a010bfe2092138c3a104e20ccc6bc8259050510e65a58cfb02ca3232138c3a11ed643446bc82e5087201b450089ab06162e9c2f28327003a0bf4138825d06062e2c6bf4271827628046a285e5024a09c46cd8bdd07a624d427b8964887343446bc82e500da00ac1868159071a17d440a84390e12172221cc06d21a217d46bc82e5005618ac185830d003a04ec19388151a9a10a41868d7900da4344172802b0bea20540ac82c7064e09c41868d7900da4344172802b0bea20540ac838d0b02066c5e682f9088e152429f81e1074606c421c4bcd871a066c17d869901f20e8c21ccbcd1696381c6fe8e0f08722f626a6c1590a1e0b1c6a68d8f9cbe2cfa415c5ff105535fe55d89cb041223626b2c1870996112c2954d0d8ad6176a41ac0db21052096009808501060e343fb88249057020c1c688250e4a1dfc41a8d0d10552d3670b8dff081a2d325eec22517b9160e2c285831ac917ee06385fa99e702141d487c289ab3eac26a435186a233b262cc0c7019218022eac5f90f7a17540668cf296ab380c7058e111e9e2f5a4ffc9ff18791be637c841318b22d52698ca6923322972693c69904dd33be2bd8aaa99c32d2c70784071bf92d265a48dfb080e383264ac0351c2d307653385e914d50fbe1d483ef09d92f365e68b311a62372c6e6803f241d200601a880097e738ec057496589b62e2c535479f95562abc6508aa28d6b221c4e08a9501c2265a210d27114cd0b5e13882d704d90eae2b58e4307561ffa129ca01070a2adc8358998824f3a6453240d58bc232042ed406d80da035412983091d12300467e822b16fa35fc1bf838323360c2467a8d331d1208ac6008141214209cc0e88ec1024a259421084af08ce1544214869119c2325435a8c1d024e05943cf4421841a349c5f982c70aa20964210874d19de38946cb882097e71d3427b820d1a4e2fcc5c580ed04b2108c85a4d279a4e2362677cb8b216a03b25f9ccef1462349c5c582af0c0e33824b2ce8903a20c2467a822d12ca154424a846b0c9e38944108ae7949a2b9c5234a59951e2964827888084a70354129822517e536065268a471f661472102cda11ba635546e782051b95329e71288211857365c75a4b1d97ea30447dc8817150a30ac4454253963a08b434480d5071a094c2e4882118e629fe0b383988b930e346e8425380da035458e84f704a62dbc12c842317ea2e2c2f285a51822328453f88890b922982608ca8914ce17244464bf5951a29ac2e4889084a72c7406a838d0a9a094a5c5cfb90ca9247e7088db11ad2382c1028df88e7f247c39f4b1d81aa2fca13bc2591af1094e10b8c2f064e4202076cca117e9035603682530436288c58f806d04a6086c5118733019e033406580850106143406a8225163a01c413181f30a7615442578bc70bbe280465180ed04ed2c7634f80c10196004c74f81f319c12a0e29d8550925b363c6d982a917b11c26673816718e51a7e1da8b8886bf15ac690909084a701b419582530e6222ca129c32b061618ac313806d1446030406680cf05f609c4134841d04a62ca489a406d8e1233447ea892d018a01b40808a830aa22e2c6088d7f0436089411683d3163a0f6434f835e97171c244968cd102022a0c2a880c923c601b406280c11716086c1168c37100e0ee42728327044a08342a88d8106fa09cc6538dd11b13140428588c3151228d4888887697170ccc1958e89171628641dc8d819ace14ea541ca830a1d35fe1848c0116fa336a6b6c99f02a22a2245eca43117a365c4e84a839506138c1964a838e1233448f180c100da2864271833307420ef412c8d79006a374a384c70918023a241168d7d0e123a2458f821b150630045c483b9045a0c241d08cfd058e42147b286eb08ee2fb64328763139d2a0e287870909c63002384ca83019603040f98e9f058e2a0c06580c103e635b400b802709c60502076c7250e1203b44154a8397da2a0c1c68d7a9afb317463445c79c06362c2e38e129af710ec6e84d6f870a37525f6c50f15072a0c67a8f85027a35bc5c581d90cbe35f42a786ea950735bc06a8d6f026a04f45418d7b07ae359c6a183a7074635f4207829b0bc228041c6865f1ba214045f68dcc9afb35bc5c682c69af72e2c5e74d71806a2d2c6fe840b1c212a0e1dc8a829adf138c1968283861a05641c6828295a3491c25b80db05362b426b6ce9f1fd1359e87b8bb09aa7031c1294d4d99a23f5407f82c49a570c2450c83511a551a2634481589a93374c6e584051b9d34f60178d169a67035c06282fa8327064c66d4cfd9a6e3e9c1bf4cdd99ba)) (q (ReplayFast.packedGroup 6 0x330c6648c3d04fa36321fdc06d1a0e075c195819707f60894341800f0662189c31582070fde35e412d83028fdf0e8488b825b0fdd1a0e1128f99064a04f427184e10dd60e841eb873115aa2e240e986831dba09aa1fdc1d7032e341c036832b07f619941c68cd9116a08ac12b8c4f122633842d285c91c7635143d381f316a9244e1d08e4315da475c064870c916b065c0368d0703ae0cac1fd8665071a3364408c54d1f320cc40ac820716a919960368309001e336410d825708a62bb4513445381b620d486a43fb80da0ca4192813d026a138c27086eb07420fec3448ad51712074c65983f687f70e8458f88b503a62b541fb820b0526244c135432b945e28cc4b3916b1455075e0cb806d03ae03ec195822516520b0c162854905160a3c12d81070cca3084642432b83ae065c036832b07f6114c31685d58a921392229c1d7032e01b419583fb0a922b821fdc56506520c9409e813509c2329c655862e8657075c0cb806d163e0cac007854916050cae036819706122d9c58f8d070fe2075c07d8329026a138c13f837f06fa0a5c14c8c21248e064c6c48b070a5e15144088c65184909fe0368329163e478c5f78dbb1842092413541d78aca065c683806d03ae08942838f99071a197c2ea8cd90662137429f862719e616842d38ce11692096c61e83030d222f8a0ebc565032e341c03687f103ae0e342ea8c450c4e0c341918cf302b2169c670832b04b6397c0098cc907f602b4229816104fd31160cb806d1a0e15943f885d519b213740eb838d194e3384198822b04ae16942fb8de70b9234f40a683d68b931afc2e48cba97db159472f85950bb9175619285d483af01b40cb8309163e2d9c68385d5001e336412b84dd194e16942fa81d706fa1a445efc53f0f9b30cc196cce1187a0cb20ebd1e3234a2f7c05e81d71a021adc61e86f88bab138c2708ca70dd5164612484a88a0f0c2458f8565044a2d445dd829105f21c445bb41979a0e35340cb859101f6141c112802917b5141e5f68507071a143c6948e108b233534683850f17da0e34283892c832f35f46a6838d1a0e15940cb83d301f6117c2f082730b220894198854f0c5a0c340c88ba110b6391442b45918aca03541f78028832f15946be806d1a0e2fb46a6838d188a18b4313830b061a0c8c0cb8b290b2228640ec8c5f1a2e338427b8ca50b7634522c8c01d009e164416182c504b62c320cbcbed071a0f4c06a84450f9a065c65d8d7f125a34542a685bb174217526bfc50717d934a66948cc8988b35f46228d0717da35342b283d306a216442878e430dd5289e8198a269a5334a46b7caab1b2e27b26a6cd4d00da35f4287843b16ce354e2a78ade9a9b341c6be800f04562fb4695c50f18bd34a62dd87a49a0f11ac23b8cb10c9933460b58cfa95c333445704cf387422da41fb4cd989ca2b843168cd184ae0cc24ffc32d18ce27fc6704cb18b7e16f45bf4cab8b36178e655826a8b3715941248e5f0b3629442f14cab8d321692653ce4317d20f8a652ca5b152247b44414c73814600ca626cd2915552d8e71d81928b8f0a842e38b63189931be6b68c6f18e32a340a889a298df194c2f48eab133931962348b13055a2b92612c8a51d562362610c3b91711141e638850718171d8c4ec4befa3c620d425b4ae189ca18948da47f78fee17ea35bc6b719622b82246c48d009e1e0a5aacad70f92330c664827d181633640af8c6495af2d2c5f78cfa945b2d2c4d6ccfb02d630a2496ce0b168e104c70848b5963e2e244d6482b86d2336a3d2c7a511191ab66138b471c26382c01c86ac8e13062c29342d78ada0b5a364ca0111b2280455d89cb1efa268a33ed18f05f50cce33e833307a51aee2fc8a01071a2002122c69100460914105468994020334067882a8bf724b435d45d5945a21c22e4c5bd0fbe16ec4cf80e115350fbe2b286c919490cce1ec862306a10cb67068dfb080a3852195cc21184a101c56b42d78f7a17540418c7483ab3de43d7852681db0b5c3c1406d81da0c240368b1f0f86075410240ed83aa03b42fc8a01071a35ba076c06d01da0cb409d8131065608ac116821b19ea0e340ea82050f863a1c041807f0182032c066801316420bec3148e230a7622e46c742058c923dca076c06d0c562c843e1801d01da1a24225830b061a1f3c1938159071a3054102816318e508160ea862b164201b43e1801d044a34ac193822d040a06f42a0854516a9081615d80ab008617ea076c06d21a618ac59080ed116a1722076c06d03aa18ac59087c3003a0c3418580ed0f9e112c29b84ec81db01b40ea862b16421f0c185801d040a434c1998125061a05641c68c6f07de22e40768a490e1206cc6e982c30d624962637c8b9194e04941c680ed9b22374c076873e9173360445c4bcf92ae22ac65589e08d130c9c112848d861a1e0c695915305af02ac0628eb8840b0b5c57e8d5319a1075603681d5163e0c245958e8918021f0c67a8f891a6a081424680c7049a159c2d283f10a1e3784163456781b631bc85f43ad9eee341c54f420580da075458f87c306123004744822b19ea08145ab83ad19e60f8a1d6cd350b4a09647c48271042d08160ea8e8904560c245e7806d19ea2c7c3e18c0116560eb46b28f89040a17d42fb8815076609c41bf821702fe01c45bb4271a3c646940559064840b) (ReplayFast.packedGroup 6 0x5ee27b864f09b60172091ca470b72293204aca4d1d69017660588708057478c6dd402980da0c941948e7b03a609ac699882a804301b40108035005228042fc86bb070a0c24015800f187e09941128e6d02462dc2015c02100521aec184802b14020e142fc8035026e34d467e8d191952059404a8b70805300ac0148fd500ba06f40f886fe80bb3f54381813702762dd2014c02b00da00840148ccd1e4a05ec10d822504560c8c02e82050a0905ee6668035001e0cc4315805d01d21fbc2a4854f1a162e6a0a7cd37036d01761c6803523ba33846b88f910a9606f2014c02b00da0084194813b026e04c4634802907a60e9c2218b570bc213b462c86b1090a09ac40d8d9a805701b40108035005628042fc86bb070a01745b88265001e011404ac07323c6200202ec02100561aec1848a0106560e142fc803500ba335c04a800f187e089473681239a6e0584654409589c635f202ec411081638e47358e2a805701b40108035005602547ea826704ca097c007838d009247740398dfd1a762f646d98d6b18b207dc02e8acf192903a66678bab0bb5025603680210056333401a809523ba03a4091838d1ae22d2c2a589ac824701b4191821b00422c7c09191d50fcd048e58f84ab08be15242768b030c46053a074d1dd199a00d43f791dd199a00d4375854d16ce1ada04acccd006a003c1c68b4b185247746708d710a963342015c06d00420ca4192802b008a01cc0608d7d09c23e6401dc7bd212100ae0368329004200ac3588ccd1afa014c7cc84e323ba1bac01d8bef1ae100ee22f82d70bc100ae0368329004209ac015807f22060ae417b8c830ad615b45c48d7c805701b4010832904d60c94015834f0e620b0c32f828f1afa014c7cc8c2117120b5c52883a10bb613b42428cb8805733346be80531f32138c0158d4307ae0e8465c85a1020e2b42015c3b905ae39c433e81070dd5008603680211faa099412f802b007602540de833103e2189c3158073003a445a04ac045027601cc6a28f8d0b4900ee7ea803b037a0cc479281ef03e22ddc38b403b9faa0114381813b026201cc2878b9b00523ef4233402b80da0084133826504be00ac500803b001e0e341958fd506620c3438b8e3b1a8a0a1c0f9815d17421afc6148c8d02be33ea01dc06d0042099c132825f005628041958fd5008a0c9403980c70192478c6a282c50b4a28042c0803b053e10dc1fb8e430c4a00bc5f185c90fed00ee1be8c63053900ae7ea82c50056003c19886271af215941d591168057011474583250e0601cc06291e30056052419984e309c215448c08bb1246a43da015ccdb16fa0da4089880f02f6329c271802b0fe2362448f402b88ee142c48f402180da00ec010822500563c940078331071a197c31686270c560c2c186809514020b541e9820701d2076452890d1226a121424887cc81d3007404f8275222d02560108225007600ac198830d0616189c007865f1e4a2da404a83d3162e15342a4853f15da06f43f786f9013e32c43e78c3c812b31b4685803f83de2d0a015c021044a0a9401d819b00da0c6c09d8137026231a41e98f8d006200ac1d2845518da1f74052881b04b60bdc2a781b9095615242a189fd08763e242d28f95193205fc32f8b6b162611a401f80950cea1a6c10a81f71aee32c461e4021807601b417081970dea25840108a0104fe0e3432f86e71022086c115826104ae0c8c07491d523ae2b2c1d08bde81d3313c79283b901d245d40ad81230ee60db41968f330b490db62c08be9201e390c5aa8fc10fee1a0c3e4427f8042065c1708664804301b401d81970dea0b84792802104fe095c1918ca70b4a17dc2fa8815037a19c41f7427f8042197c01d819712c20b8479283311f320bf4313830b0baa12348b7817304fe07643e7853d0fde32c41b68cc28fdf0e34670427f8aca3c9400e804f222e06f41268e5f102a2c647e7402180da00ec0cb896109ee1bd41708f2506120084007821b0456095c2828ca70b4a0ee42fb85f522de20540bf81bd04e214ec618827f08ee28cc5099089141d09fe4ff832c832f00ec170819704fe0e34373865f0a1e10ec496419787a60b8401d8565032e1b9c3f783510baa46541ec47ef801e08ac69542e1807604ec09b8f8d0a1e10ec170838d0cbe38445a3840d1bf10b8601d87ef140204ec09b850f1f1a0f4c17080250dd628723f7c06d007604ec09b8325065231a428783a51f1a0f4c0cb8b5718be16542f146e79f22153c0de45d5861a0c2c3158f2501aa111424645c78a6613d21fdc56504921b9a13fca01087609fa170c03b00da0c945008cfd1a6a0b842d0843b07f516860838dbb22c60bea1fdc08d15ca2aac4f682ef11990b8650084f704ff02340ebcd6f1199065e23b87f08077075c1fd80fb04fe08945fe803b001e081c198403b80da0fec07d827f17fa08940eb83250076492481882e117b500ee0cb84e109c604f4036832504fe08947cc83fb01f6075c3b58d0706562c7c67e884b15aa492431888fd18422fbc923837d03260a2458389ab0a5e2d3462685a1007616ec74245a198de323213fc3fb03ae065c2d085d507f6341c0cb81d7249201b407d876b06560ca42718f890bc6092412d824d185a26ac13f838d1762171c651427f80da0c9413f837c8b43189431484c71a8227e424285a08d07))) (q (q (ReplayFast.packedGroup 6 0x379c2fd80131605079e13c8b0280c3009c0df81e70bca018414e82b883cf159417081e6837f00840138029163e062600781098436288a075c5650bba397c2d14029805213dc08485e500c32dbc15c4029821217dc2f28029071a009c2e280210b0201b403080ad050e03ac13082571bce35a46d88bd70dda362a075c5e5015a0a1c1c685c50802062412d825f1cbe36c45a38d391b1603ac3c78f2f1a7d06262f282870bee06240388267084e02b41c681be831317941c6826b1a6639cc0ad8165850e0592030c1090bee1794014838d004e1604010840100da0b0c0c4826504c2379c14380399ad2309c6d88b471b1600e4030869c85871594124825f0b3a035422f842c8313008401380290aca0d4459483c306950426036802103120b0c12b8108858715942ee8029004e397c0f3c717066106262b2802903120b0c0f3871705c3397c2ee42c3804201b4115826504ae25dc49a4165991233e40b28b4683cf009c1984195820e19f20c4c0290aca0f8c2ee81891cbe189c586418984f200a4013856506a23ffc1f185dd1cbe2c341988de7123a035c0ca81e68053062427b8027001e08ac58f821b00523d84161853f0f9d0b0e5b7917100b907de1f88be9024224720c4c06d004e003c132830904562c7c5b3802904ae08340108935096a05ec5bb871104e6062471288211c8202520c4c06d004e003c132822b16ce00a40108d53126905ee0078b1f0aca16942d183f1123a47840c485dd052e202a014c06d0aca009c0078257004200a427b817b0836065e2d386310bca065a0bdc02900da009c00782570042042620d85a4805301b42b28309004e003c58f8b6704ae0984132802102f6389441084af085a0fc41f9891d0052168c1f185dd23c2118c14b818901ba04240f18add012905ee03685650612009c0078b1f16ce095c1308265004212bc21683f1123a1dd401485a30e8218c4327874c80532fa40908cdb07060314348870c804f01b41948325004e00a4594850707f60e343b08f8902f6153429f81f704b60b140d8809903c2111a0fbc02700da0c9409b832900520fec0bd8b29026214fc3e7854d09ee00843b083f11f12141c1c685650b4a169c2fb85f50c6224ec0f081b1058a0bac327839713ee278484489e882f700840138029165201b4192832907f61d841f88f890a0e0e3409d817b00e2099c12f8d21058a16940d881b30bca07842a181f7050f1d1c6c0827197162a342fe89ca82f7009c0148b2900da0c9419483fb0ec23e24283813b0aca0e947b983a30c6217842ed82730bca17d42ca826b168606040bd87471c8a36044dc89cb211226da0bdc38d0c9e322432a8c70805300840bd84290051065e32782b8805300a40138131026e04ec036832505c20b0c010802705c20924143824d00da096c0bd84f7005204ec09b832506522c7c0cb8d651a6a09c41bf8173036205fc405810916ee03747b983a3092618c4297864f07590b860bd84f7005201b4013813b026e0c94092802107b63dcc20d86310b4a1794327896484eb2d14643816519ed065e58f81970ec105ee014802700da0c94194802102f609d412f813702760f6c20e83a3006216942fb85f505362f1a16ac815037109d60988137027624d413a82c387b6166c7b9428787e235cc13c876084eb09ac2f18699020e0fc413c82750ec105ee0148027026e04ec03683250652008458f81970ec235940bd825f126a399c1d285951a1905ee0108027163e01b41948325032e1d841f88137005204ec0bd84270bc505ee1f885650b4e18942d285f5126a01c41af817f2336430c1bf83f50aa100a6013813b00da0c94194856500422ca425783b30ec2092410584a9052a0fec01482fb04ea10a4257841d02f607de1c6891e8053031404d8ea308ce111469140278042009c28680210052109c010806d06520c94014825f004e0efc1438267073a0b1403881f7083a16942f282b9004201b4014825f083a16942f2829c85732e2c8e5429d88d619543268c190b7221843b1888e83ef0e341ce81bf883a16046fc8e0b17ae384469c8db11ad211b403b80e7002607dc7ef81bf1a410a1e58f81971445009e014802100de05040138f6084ff0bbc75a417b9c4a20846c08c2a804f0084257806d004200a40378141004e097c1338071064a10a420e8d2116fa09fc1c6817b123d09fe1bf8215a3363a742a8417b9042360402e84fd0ec621da014c06d064a0ca42b28021005205ec10a8135027a0ed427084190c5e32ac59483fb171109d62b2824904160a54258421582f6008462e81d980a60762102ce2510422b9c615417b805201b419283290aca00840bd8135027a0ed41df84e309c23eec31781d317d218c4135827905d600cc10582950f2a0bec70e852f072e195c430417b80520e3403683290aca008462e805318d60f6c0a08b7d08aa1624013811102f62fc41a982730516081420d854d0a7e078406e8b77087e124a102c38d080210b42cc82050e8e39144d989b709fa26d2102cb471c1634e470984710e0905ee014806d18ba014c1ed85890aca31ac3188625083e0c94194812501aa2fb421f826b1a6619f429d817b1c3900a603683250652008458f8053032e1a7c62e802903b312bc1ed41978aca1642014c0530a0e04942b2802118ba31ac5be83db0c4a18c491a8029085a) (ReplayFast.packedGroup 6 0x2ae452188d508b62a6a01cc961014e00e2046c0270042023428681f6811b01b4010802700c2086c115826504ae02b43448c4f04c20ca42c08a2314020e3404680a71c2236c4705860b1821029e7128821012a0bbc14f8c0e811b100424a80a7040a0232056c06d00c20c8c12b826504360ca40138021163e39b42298d3701d6035c2b385a507e224743ba853b03061694207841b144602b42a840eb96b62f9a056c495040a2b7a030c06d004e0084030868901d602b40df824904b6097c126827506620c34316841b21a238ec6a282f50bce14943c1804f1cfa0ecc50c427594020e3427b8689024a0c9409d87611f1217fc2a4854d087209d46c8860b0c0a36d20dfc02700c21b2405680eb0d120084143829d04d6108c7dc81659eda1692056c0eb00da009c50080610d120e340108961037e092412d825f185a02b4198830d02b205947128821012a1b7c177829f82de2c9a056c1310ec205641f88165085a153c05641bf81d625840138a0100c21a241c68021050e0cc40988159053a09ac0df8230853b0cc41fe9193167e082c3dc85a481d7009c030802101d60a74286823b09ee280466a805d0d920a7c8f5888b1076215c7be885a853f185c30f88170672267214ec02700c2008414e8689050e0cc214ec0eb004e0184010829d084616942f28a0102f50a76344828704d6464c59f85a503ee0fc409a813d16c22e220fbc4f714022c72075c06d004e28040308689071a00840758325040e0a1c12d88b303ed0a1e38b8d791a8a0fc46cd8a1904e301bc13541f7837e309c899883b02562302075c06d004e28040308689071a008419880eb0492096c6168f8902ca1a7c0dfce25037e2082075c331004e01b40308689004203ac037826703ee04d456a8a23077e00c41058bb31cc20a7c4bb80d701b6103c54142319c2232246d88e6916e635b20fbcf0114020e3420f8d0305422f3c0b28e25037f0254177827882cb44cc6f88c8881d70cc401380610d120e340108581080209ac17591032326023413c8135027a2b54105869e811b35a45a38bd71b161a4c765869c80c3009c06a802100c202c427b808c81ab2804626899320d62aba058c309001e34d401480b100e203542d285671356179c2a840d5963e003c1fe830907e20fcc33b87610aa2466c34540b18612003c69a826b0b4200ac699842d0aa21e6c1f9853a80cb222c42b888d22c22242030c021004e0c24014800f00ca14340304065883e44045be806f04d64484015837c80c3009c1848029001e018409a80650b4a159c71d90570bce30cc0c940658042009c03283090052018458f800f026a04f456a8cfd07e22e241058293083a09ac0158e73015b02b40b8816715d102b657f816918950196184802900c22c7c0078135027a019431283bf015a159c71d8d4513562fa48d28d9b123d02b605680291402169484d88bd0162107413540b18b4200ac7058bd708ae380a032cad5175e2d8c49c4061801e107c62a4029849a30b45f34027816213dc03680210052009c7928061044a0cc403285e50a0e2dbc0bd40b180da00a40138061044a0cc4186802102b23c9403285f70bca141c1c6862716d2018c2b280b106960fc42d3825f102a0592058cf25044a0cc403285f70c4e2da404f80ea80cb0c341858627044a15942d187bf04b600cc04f82c480c300a40108bbf016201b401380291e4a08ac1308265041a01840df84f701aa01940fb85f70bea20540de8c31071a10e411881971556135453341979a5e065c14e423198ce452c69841f7805201b40588323004e3c9411580d500ca095c03080210b4a0fc41f9891d0ee607da06ac0290162086c01381bf00c2159406a854d08c606f20dfc0b1043601840df8f6115960fba0fbc44d07dd06fe058821b00da0c8c01380291e4a0994030838d0aca0084200845501aa12bc2168463037a06ec0f181f70d5a0e6441041979a5e182c569417b84e22e2c4d140b1804e00a479280210052009c198856500c2189c0588a1907e2169c72f83a30bc102c619880b10bee17d402780eb902a06f2058c62701d501860148021177e01b4010802700522c7c007821b0456095c2b2806109ee14141f881970b490186013800f045600a40368021163e086c030830904ca24d4618817b0bee02c41bf817f101502c6058839282f701b4010802700522c7c007821b04560184132893516ce095c0bd406187661412014c027004200a41128b29066222cc0148225004e0cc4186862d0a0e0e34036806109ee06fc2f281590a9a1524143825b04be0c0c3488be304622dbc68a8ad71a5e182c14ecbeb16890a1e0308029044a009c19881bf0bca13dc0108d79084609ac175823196de0e5c4ab906b13ed06fe03084f70052008411280270662189c5b4830d06160bf4316850716521594036926b0b460f8c3df82730516096c01981bf0462113406e85390a4e05cc5b7837303cf216c3b189a680c300a4112802100da01840f3825b04be167493782c483cf00a4112802706620c3401081590616141c5948d7907e200cc037826b05d6079c13cc3971041079e1c69092837f0cc4313862d172101860368029044a009c198830d0616189c59485650042168c3df825b0066013c1624029804200a4286806d004200a40df838d077e17142c080ad00c2098412b81e70bee)) (q (ReplayFast.packedGroup 6 0x8650080210e7e2aec55b88d922d227da010ca011942049a007c027004201b4007802b007600fc39882251f32017201dc02b001e009c010803b044a1cc4031805280bb143410f8325027a288c3de8795051e09142f0405380a6017439f8f5b1341017602e8aef137a26443ea8c0d1e11017644389c1132e1f5478481751529014e4cd80d51336416c0298fb3131e49a44dd40539ee227aa01dc0271336003c02980d500762dfc2d7838e80a7009c007803b1336417201dc99b00a600ec4e0899713de0e6463383051d4d014e4cd80d480773ecc02e402b801e009c01d82250056014c05380ad939627dc93489a2814f32844fa899f24d2271a029c9f1133249a44e1402b804e266c06a8027133600ac32687db084100ae82d802b071d00ee0078027007600fe8e581d7024e18ec32a8ca111aa27d44cf89c7240205142c28cfe8077009c4cd805301a900ae05385b920de295a007c021007600ac5df8027015a003c39f8ab714d62abc2aa8577007e030a007c03b005603ac056802703ae003c09385ad0c7630ec32b412793e22acc082cd9711a1003e036803b015a075c184808d004e041401f800f041a099435b81e319fe0e644f8403f807602b40eb8125007d04164608a671b2e2762075c309030e240c1f440ad804e266c06a803b004e014e1c780530b72029e5c7842080a7014c02e85b3171d01764658aa11b2e27aa029c4211942295a01dc309044a0a445a882f717cd00ae58f8027004200ac01d8053031100ee184808d163e00ec0078775076a247201dc4c502a60c2458f81350075014e1848b1f026a04f40c987bd0e220a64029402b80da0c2404680270056003c13280ad014e01740eb80eb020a16b43d2410593e21d8c44440eb83ae1adc0f180eb025600fa075c39910bd035639f864c815b003c1158309011a2c7c3ba86490f65029e4cd864d014e2bbc2dc87db14bd029e52c85b31405023669b8cdb03b60dfa015c309004e00840368329005601bc5be8cdb2336050485081251172017486e84d88057107c24e826b0056029a030c4290aa1014e4039090807f218c2ba4039a0a627c2013c021004e280401c822500c2014c1418063007e2a348c88a6a807f009c030802100a60a0c01c8fb9011a0c2c1868207007e3db4868403f87e20fcc019809f1f0e00fc5d1408d804e01840108053050600e41128063066202b409284f7140202346c840ad80a600e41128331026e01b4010802700c20a0c06a8063015a03ac1ed8031074a0e8c04d81810a4a14ac29b81b116863e1a075c0ad004201b4013806100a60a0c01c8225066204dc06a806307b600c404d80eb04ce0c0a075cf891f720a0c1c68935095a03ac12d824d057e205449d81b123120782075c5a517e609aa056c02100da009c0308053050600e4112833107fa03540318a0107e20fcc84d87610492082c1398127015a06042958b4303620b1206ac22517ba2fc463687dd095e42dc00d802d0492099c17b86910b4a24e420d8a3b0c4a0604682405380da009c50080610042014c07580d5151a272c2fe89a281d718b419287c681ab01b402980271402018401c822500420cc428683bf020a03ac1da80d51766059465140d5844a03547dd926f1f0e096c17b8c4082cb09cc81890b522f9041601080270072014c1128331077e04147cc8a0100c20fc45d98ca301d6079c2708be903a620940198ad5041609cc8be85e91c8a267a093c6290c4a40c48c140eb940231345c5409ba0622f22029c061007208940138a0100da01940298207013635e412d82bc8137026c20d8020813701b40138a0100ca014c31586270042026c6bc913504be347204dc06d004e28040328053061a0564192862d004200e4030838d07e2026c04a80eb21362f8c0bd85e9194503ae11283c30e620d2a04dcc89184e10748114065951a29ac27e8bf480a700e411283310042009c03085b700ca014c20d809a81ab099c36c409b80da3ee411282bd04b60592029c06d0042009c01c822500c216dc0328c5d14020e3406a809b00a60f6c25782bd04ce10b206ac02714020184410809502f60e642f481e91115026e7c48e111912014c9248d6d0282382c5ff86051c2501967c48a01071a40c41518ba705ee103c2d2826b084619dc1188551104202542978cdd03d20192030c039044a009c5008021163e0c24007812501360184604871f0ec20fc44b8827301aa2a347838a6a81ab2804056c0ad01aa45f42f4899f15122a6c75a8d8481ab26745328a850b8e2a62056ca5b13262abc53c8c9309e9018601c82250612026c58f8021144601b401c8225001e0c240138a01004201844b88289015a13dc58e40ad98ba02b42d2825f03b210b2056ce3b1a8a1dbc4d5908e813715a447e406180720894007806d00c2096c2cf85971202012c16240618042106c030408d971617a4093406180420fcc01c8225163e0c2400780610512026c04640a798a60dfa04dc06f00e219dc0a080dd042a1a8a046c02700720894184800f163e09ac1758b43233609e40928a0100ba014c0a090a109ad01861c1871116fa2d0c1384039804e008403680d500c202b41c686890d9202342008581065209941308257189e00e47dc85491eda095c1308265065228042d282e907e20fcc48e8bc3102a34dc0c2817d037a1adc06e81970136) (q (ReplayFast.packedGroup 6 0x5d44ca4271848605d40298932848709d40ba805304e2319c13c827f048605d40298c67033a0a0c5008991009e0a1e6cb88a085072514121c2ff048509fe1c7897f072e41ac3038a7684f30e3c471839720d6181c497427582ea014c421805302ea214c17f8873110a090c633427184e2090413a427182ea014c42e827111e909d60ba8053221e2772138cf3b12a509ae21782730bc1097e7578b5080a7097c02942678aca2b1a12fc2410fb1096e2888a3e84af09cc1b542458e420912029c053001e1f640ba824b04ae16e43908a01048a255442a819d128e013c8d688a284af16e450085810b8a211c47b82538e8a1d0c49f81eb87320e5c0f281eb1d7e3ac4166847d1e29092e2dc87210496094c8aa8a6884a716e4633825312ea3cec4374253a05a4294269885515b615cc7a6424b93b62452029c00f02ea014c2dc8a290a2621fc39090430842091617f856080bb090402e423184820e3a116c50314ed08ae45f8a4724c22e4a112c38f183104f62b4813c843f15ac67640f181e22c1210dc0830f2108561ba87d284173de43e741558cc6055206dc0db0f59081e08986a681730ed405c420581f22b220fbc67b103907860e187a9089907661488bbb0e222ddc64141d78e66131456341758b5205d20dfca5117c9065e02181b4831303140f7817f1cfa06e2048c0e7012105f629b8449186505ee7bd8f270bca482a0bac0891b4d05962818b9482a7006409c8782828b191c127833e828314ac5a98526827b0c4430a4137a446260209aca1b0066138c3214131830645ba095c1871aca2064457801503021cea065c175124d030e1488352809f4a0c027834e80cf142403340899732137a032d215193a0a6c06d8fc8807f0a3c1a9403b81b2113a014c04d057500863c1803f22dd003e010803b001e0c1c3238358804301940078dc104560d8c756812501120d1458f8021018600a457c85310f86032c012818881971ef45ab8443076613b424884850a1e3e740d98550805301940078dc104360d8c7568345061200a458f8e6d02261ed406183850bf2022462e8a23186900a6032800f018602241a28dc10456086c10683631d5a0c240108029024a05045be8117070648d4139875b01960abc13f882081d70a44601406580420194061800f068a0d8c3af80891b8204dc098820d043604ac09a406581860194075820d045a04d61c2879f03b21cfc084ce2f0ca90196010800f068a030c0f08135021204942c4814502a601946878ff10bd628c48b3817c826b00840078363068a04d409e812b043637020a9c19702a616b45308a97149247b2082caaf1522422453c40cb89ae298452d902714cd01b6525865a8073030403940218196008401d9231001d0086036803b00423a24115822d041a0c2467a8c0101862df41c18273007101b6010803b1d12086c58f80c3061233d4116820d144600d4677857b147a220c4669111143900e601c875b1c820592010c1e1004200ec0368307020a05ec0df80eb045a08120bdc10503c2008431281d718ba05ec0f080210c4a04140eb80311c46288a0ebd263089e457406c81490a4d041601d87a1004207840fb80c303ad0356311862501aa0412102c22b0add07de03684c50e6634f453a417b82f604241e9417b8042078408484e31acd042601d808900d9032e075822d0186078410681250211008606180cb01d608b4106817b0041032e06187a1019607840ebc12501d60834084c1d70f3d032e01d806d03c204d406581f7021203aa0fbc1e1027a00ec036813501961ef41a281f70436079c66f80c7231e476a0fbcdc100d9079e123824b19bd078601d8ead00d907665fc8aa483af15e430d855509b229820dfcbb31f7e2ec20cbca79194a13f452d41938c0a172a0c4ca5b1e0e29e20bec9e11e0e27620bdc5791b3215545584039807227d20b2c88d03d2164a0a9c8890b5a220a0a2ceb51a2900e601c89ec8257032c3de83510065041683b91c30a4d03b6120864c8197032c1c88b2102ae0d6a075cdc1001d030e00783070076030c00782411b4d035617382df0bb9030e323824f06ba159493240b1892213b2056c5eb22cd018e120865080bb26442d9898e804f3c240138e4480a7266c326403f809e03b201dc363001d00ae523919c80532c7c610402784e605cc23c4021955228f45518aaf22362a42007c02b004228040078abd133e0e14835400f80422804013800f045a00ac014805d015900a602986c8804f0084500800f007e018c01d82ab004e0e140148d9711b100a65008ebb0209009e007822d05560c2401080b10052009a01dc03f00422804015838500ba2adc55d8a330186236401d8273226d030e2da9166814f28ac4fd84311425018e01f80211402017444881e9157600ac1c28ab70ab62b7446c803b04e6173202ec0210056014e6508252807f008450089f313ee45ac4ab402b9ed6003a013c42908362f3413540218f42003e013800f14020e140158027001e28041c28021071a17e4029803f04a5014e500879e807f16b470b4021804e003c5008385004200ec139803f157245f4555403f804e003c010803b04e628041c2803f157645f4557403f804e003c010803b04e628041c2803f194245f4558403f955245ac4c9403b844a0c245f382f7057900865008385004200ae5598ebb1579) (ReplayFast.packedGroup 6 0x357c23783fb01be032403b800118b6016c0e586e30d0a1b4c36e849f08aa115c6ac8a3f0a2214d42748aed1ab900060808d5b1abe11bc1fd80df0192031c060800119a603f43c48b151a9e00dc035866f0db601063cb8d6080172c5401b81011ab611bc1fd9278800301dc0808d5b1abe11bc1fd80c7080a1b2c02080590002002c58a80ff1a9e103c6ac8457012210d415282ad0552171468d8b5b1a8d103e02c8b1500e2390a202c3fb0202356c06f80c90da6127c22b8d5915da390c6ae841d02e22c521fdc1011ab6032420083fb1aba100c62b8d5687fb301c0838d5887f7032457681011ab6355c2028d6087eb32dc7ed8c5a820f066c0cf8cb702262c02080c101020e09ba1f9c4a102d63c6460343e9894205ac78e8c06867f0cfc7a643d3837609cc83a43b3830e0a441d943cf801e24421d3c5a30b4e123c7ca4387843243b216dc565214d090e1c382db04850e1e636865d1f250d461e08bb885f726dc5279061124108061008b790102342c0898229115908067a58201006200bc00e854f10350806007854f0452080401680a508ce0f3c7c182fb090e122424583cb078207c40398bdb23ee060c2a681bb022210ec3758a21028a1e1c71e4201814a119c1e78f8305f610f41e582011d0e46cc3ee875703750bee0f881ef0dde151c74184a504023ce2138ca0b06a1049e093838502122ada093c3a71386049c17d8ab704e23d8c54b42fb824e0e1c1d389c307a62ac4027829107d20bec2af80c7231e22c21f4c20d1546003c1ee893687a72acc55b8e2f102d06ae55381aa8767204c80c438787660e1a1e1c28d053200921d9c9f1074e270c1d98a97030e2acc6cb88d10732078c7f383eb024a129418f86190a5e195c55b43b39ec62ada1d6c399072e078c1758d0b207631b20f5c1eb07310eae77d820d072e42a435743a7870e3bec357820d074e0bac13982a7057a23421d3c39713e107ae0f181ea87230e5c1758e7f18d90bee14882fa871b41042e64387801e24da1a1c27916be0b9c1a1437390d600fc35e436d96522dda0d0c521245d04360d0803d021a01e402f847b059a1a047898ed70ce605e4047851108aa11321b4c4e323650d8e15189308037006c929435f84820d921aec29d0a4904e609c880686b748345154359900a28ba1a9ce490c990d462af83cf04e20a445dd81c3197e211446d9281198a1c441298e5104cd030e2af8a0b0522030c0a6804e869736fc5124345845205d20a2ca11141a283c0a2905b14110d068638efa828b05145088a0d140e3ecc5074145828a16a4106895f001e3d3447f433f841a05d219cc2ff071e428c0444039802e00e2199c34106c9080611a82210065046e100811a840718bc101811f15950cc641e88fb215e224a010c81d09ca1324010422b969e08aa196cb3b0a2a2bd2195c2411f5d0c9600783648647059c0b48b08847307fc00782388623331431581c284af187412b8480861b17a488986590a2a3c1206dc2f301b6379a185c211001e239a072c0e50b190c1e7ed81b4857704b4490406f80de0c1c12382b905750c1e40382ba8573189415c413d851a04f2182c3d1100d0c0e06391da85f7157c64142f58abe3ffa174d18f18f103ae2b58b7b01d50b861878b5f198a0e1c17081d905f21eaa170c56b03061ef4360809f069d0b16094883a858734b446a42bb88521392125c31104950ae6314862d24c90aae1dc83cd14350a8e49e85ad126d0a861878b5e84eb2e94351424b84321bc2115c30f161d054e5bb85dc8247027c0a9403f96de13dc5008027024600fc013812316de28042b8822b095e142c23b422b9ece003c85b843f045607bc150422b814a342c12581b88247048c2b88b6f08ee16f41c7816482470efc5b7857102462dbc0078571045500fe1dc82750a9e42dc1e68085088a286c10c856d007d09d61dc8ed31a1609d40998a1b0d820a3c3ee42a1902a2d0c1458f92853f060c1c1429d8162176a14dc44300650a0e0c18c7484173a0c10542758272462a125c1132365090e71d80af20ae42da0f5c6a922b63c1200ac187192e0fac00a4027801e009a070cdfd0b1635aa013c7f5004e28042e2824301c209d412581eb21560a0a0f5c5b911ae16bc2dc829b21761c6c38e81ea853742ec41c424b81c21fd42dc85af0496280213ac7f50ae216e401380131402090c4728a29235a032c45140e18fea009c2d785b90026280412188f712aa27bc85d88a901970a441418253043e0a6a013c0cb053a1fd42dc8a010b8a090c14f80270aca03848f785af0b7227243bb877903d503864d280e113ce48a40a64027853a1fd42d785b91402090c4e0802704e90a763fa85b9053a239214fc0cb0fea0a7431c85b91402090c4478859004e21ec8438874853b16e442a91ef128d032e12187f50b7223944238a010b72032a14dc3170d81032e475802701963c22141c29116a20d3c10f807f0146236c4228835040909fe106825e84f30a445f342758b7216bc35a4271888a070c3e8862902a9090e2b8824284a70a4490685f717cd090e00780530486091610683dc8487091450082430b722bbc125c5c504a6211a122c24304e216e44aa8245049509c612185b911ed090e48c8053801e05d40298243048209c48878241123604a482a42718482443c439424384ea090c1388f3b00a6))))) (q (q (q (ReplayFast.packedGroup 6 0x226c085884f207203cc4ae83cb12b5042e0838967011208a410e822f09be25a4319810b12b60f2c3ed895c8217157c106896912ce18cc22a864f09ee042c06d886d0df9042e4b38755064204940a290470a0a0ef44ae410792d20e3c4b340ff81fe11dc50e410185fe41ac7558f4d1d3611f40e28ffc81ff28741188a1e81f315d42a9817a81ef2e9415040f3856609ac85740f18422432a030c0610185039e35b8347145903960d786c681230244452406599020192071c4c50e79037e3628320812b18ec2f780948183003c48240b980aa15fa020c3351bd22cf46f78bd31b0e00042088040812b156c2c740938c76190454640918616264a047c1870bd246147638273085e0ac41c1406f96ee4832035c5231ca101a611480c280c3157c0e18221046a4a1c225803280bf02941e987dc80b7144c1b14059813e0b02022c2290111002e69b81dd001501066f28692807b00049108c22806f49646e9400ba2ee149a004c90700c900161938146800300046ad80050a9e334a000c0010016001466981f3001600240028cd303a2073c1ab80371faa0e741df83c1001e0dcc0a18c06806f001466981cf162a1534645400b8012001466981b3180e002c58a816f006d002e004800519a606cc603800b18b6058c01bc54d1ab9002e0028cd30a9a001466981cf02b6002403f800519a63f540d9806f1aba003c603800b1aae358412085471abe139c15d8a4e80170024005841d1fa9002e58a8009000a334c000800b180e05840b78c5b1aba073c20d900f02b63f6c15c8e431abe32dc2968d590a2a358412084131425002e0d981f301b2073c5768c8a80130014669800903a23552004c00b001200dc8e68d54806f00040028cd306ae07cc0cd833518b60b641b380371aba322c0b18b15180e3a2c3b2841d196e355c2758176806f00142a68cd28017001466981cf1fb640a400085ec8013353c0028cd3000209bc8ed82690012316c0058cbd1aa9002e0028cd31aea35740b18c07083a355c236805f1ac2182c0098bb7035a32dc0e382cf1a8e07fc05c8094801309bc00091db1a9e3584305800519a635d46ae8009078a0252004c00519a6073c00081f3176e0014669826f0002476c6b080132052301c01e81cf083a355c2368d4f0c1600240cd800b08aa055c01680b91ec1002e0738713011d0026000840123b500160008005162a002462d816700163572004c005162a0024603816d1aba0004005c42900922bf413191da8013044478b8005162a0004022807303c639a4030400580d2078c0b88d5d02d6301c250800f02220da2000c001162a00146ae8c8b02de301c0628f1c800300043e08d56800303d45db807701fa334c07f8d4f000a357400081011ab6037c004845508ae35641d1924d0342144465b819f0382002c0bc810b021e3c5c62d400b88da017c34a8ed70d1a1b6c34086970d420bb40f640098202356c23680fd19a603d45db80051aba00041fd80c5157e1b5c36a8ef30d9a19cc0718c07001600241f384eb1e3a316a005c0f5176e03f4669860300b5001601b80fd19a603fc6a78059176e01dc0808d5b0016355c236805f0002037c06480490852001422a84571ab20e8c92681a107aa144465b84e30382301c215810d1dae358c34082cd165d001601b8059176e002c6ab800101fa334c0808d5b08da0fec06f80c52302144424f86d50d1e1b34339805b08e6038c0028d59180e14840838f19196e1e640bc403780b22c545db83fb055a000406080c9018e00dc669882d1a9e1b5c0808d5b0016355c23683fb008100de0f1803680b7037c06280e3011e11cc1fe4059800203d407b803799a60fcc58a400ba01e00066af80011aae01645db805b19a603f401b800b1ab100de07e8b15006e01ac0808d5b08de0fec5f081031a9e03f458a807700be04046ad846f07f6037c06480c508aa0b346a383a30592113c2e280910d863c6c7898fc30392316c3eb8cb681230aa4164805f050a34fc0fa8d1b15960ab407281c9039632dc08c8c5a80b701dc02f81011ab60fec02d80f101e62c5407f80f91a9d016e03581011ab611bc1fd80f3162a03fc6a782c91aaa351c02d86d70daa3bcc3668673012235641cf8457243a0fb421984f1196e144462d83790331024606f80c70bae0b345668d1b03fe2d6c2e182a506f2024404942cd88aa0e8c3bd40f380d2078c06283e880d7358c035807700be04046ad846f07f6037c16680f30da61b8c3b681cb07e903e63058d6080b303e407a826e8003357c00080591ab20ea42028bb701f2353c16682c91ac6351c231877a880b357c0808d5b08de101433c86db00b601ae6a7810301fe334c0358b14880b357c00080591ab20ea40608405162a03fc07e8d4f19a60b341648d631a8e1dec2eb845514762b340718d1b180e49740ff87b0880b04046ad846f080a353c0818cd300d701ac0b58c06880b0fec02d86d7055b3bb43494091833e32da035c069018a024202cc1011ab611bc02c86d71dda01aa048cf1d094101ae1fd8d5500d62edc34987c1162901ae07a80f7162a334c0b584a10946301a02cc3fb0202356c06f849f08ae2edc07c80411a9d00060808d5b1abe11bc1fd8001176e03d407c80f71a9e010458a80590202356c23780df0da61db42508fdb196d016e1fd81010082356a000c1011ab6) (ReplayFast.packedGroup 6 0xecc0478a2a828b03d443289cf03d626ba00bc9cf0fe2005c087c3ab135d005e1ac80f510ca1fc405b8a0b1456043c0538016821f03d443280b70fe2282c0878a0520120512087c187163502de1ac80f510ca273c05b82010fc502de4e7835901ea219407f816d116e043c1088add06420ad40f180b682db03d443283ad139d03d68f789af03ea22dc1ac8a3301ea17942f4835b039503d64d780f501fe07d445b89cf02da28ac122825e82db273c07a80ff146607d41ac87b722fa3b1c0b686590caa0e6417884750c320794575820f063903d679d831b0ae203d20facf3b0636273c1ac80f101e907ce426812f11b9077618a881e83a308bc0ba41a989f2436a070c0e10e69067e0e891cc82c742840b14107820e237a08ec12d024d03be8358eab08fa0bfc1cb83991e9a3a6c07781c5023903862c180e082cb276409689d902ca2534007833f11e105964ea89d913ae16e47ad894c827b0c14110813c825b0904328838f0a3a003c0b28241071e03b431b8923033e2314328812d0c6a2a042b287ed2352092c1e38ba882cb09041c781650ca1067e120838f01da18dc9308a7b02ea040610681a680030004080411d80023ff2020c55d214e191c2d48bc1076e010400983c9130a352c2ae841b023a2f2a020c55d214e44742ae864707e216741898041250a2f42020d11d0b3a0f0420c841b083a09b41a68029056e010208ec11d202e0b420b6c397139d04364618d97151102de0928087037902d69358126815f02bc2d24063a42a09cc5cc820d055d011654f80b500c628540228a93016e09041e2898d14aa04347274045808a23240b69260808b02dc0228a9302db16e454e410d89f629c205bd0ff0c99018e54f80b71c9e018c4c640b78a0229c205ac00f125501f603e8dab0c1637aa03ec6050c0e369203cc88d111617a444840179f2e005a03bc27f2071017e092805e802f47dc093400d802e00341948143078a15c419283350482049c07a85b50f490036374800c802f0ca40a180510036005c4038a4100ed003619481430036005c02888071482003403bcd4b06c900360288329027e050c1e2857d079609942b883e1041a47741928335045200340cf8077210a07dc5d64077853a10bc2a286eb021a0cc2006c14302260cec0928bfb039e049c00680770b6a067c8428f6502d901de190816e801b0d640938a2b014e3e5a000c077044a003400080b503ba3d2c393400d80ee003431c864d0002022410680b500f2077483585e50e523d3403e4001816a000403b800d0c7219342d981a90b7201e40ee8715241a42f440640b583e63304000400d800201e40ee81f3001a1d640348cc10e1d003600080771f661d9a000c75d03ba01dc31c864d105e41ac2f2800d0b0216140fa92150d620c94000400d83e601dc72781dd0b8a003405b80b50be61b9477a8f5314fe0cda0fac0770c7219345778585228a07d203dd0ab011101e603c8781202a01ea03ccc9b00ee07cc3a8838f20d60e5c3038078844b08c407686370fd5018603083b083eb003c39c41f380ee07cc120864d0c6e1e320f9c1f30ea601dc0fa833f0f2507d603b87530c723dc43ce41dd80ee073e26f812d0ca1069e120835280fb003c385407b801e1d3a03cc07900f60dbc3bc40778f4601f4383807900ee07a40d3407d80fa1c8c3d1807700f63014414407d839e07741d9807d104507862868bb480fb01f403d81e1105107760ee87f8839f073c3be41dd80f201f40ee41f3801e1caa0b0c161038507b604c809f014a0ecc0bf818305222d4403781c102c20ba20eec1dd0a35078664f8832839f40540e741dd897e1f920e7c00f0e9507360e6867115960d3a0e6c2910fa20c444d485de824718a426484c5098e07040f081230065033e1848342819b0cac0134017802e1b42041c083010a0334067866681eb043448240739d1601cc07a81b883970d2c51941c98caa45f455d41c1806215b40e041c7810606ba0e0c28f035d06fe01988db24bd06ce042829a835f177437085e0833f2db4191819e835b0b1444c41a19f7213cc546419f95e605c4628419b9df625120b6d1dd0dd5056e07e83cd00e504b6096815b121a0f140b2415b82b6137c112415b89be1f620a7c00f02dd04b6486851c80bb0174093816d029e16b4096414f82da01741cc89f4825b0e644f6405d801e016c096819b033e053c0ad8a290b7201720adcb87001e00d42dc835f14fa14340ad419f834216e40cf8a288343068402e815114e506862d785b300ba067e0a88a7c829f0494007805b048204a443f814f02da003c1af8c4882db003c02d812d033604940b6815f02d600d40f180130f8e0f1c28686250c521324403819f0482091c09381a10e923c5c06b80d90aa23e943008e690de506865788c61083a161c648419f8a1a003c5c6836518f5066e210927324e906662dc812682f704b481640e581ca06bc842417981b605d2080c39707320bc40804061a50a0182072c1cd01c9001608a800482ef15a45c040938c6a024a0b7d131127900462fa801082cf082c8b941639ef206fa0b0c56505ad056e19a85b0828f09cc720410b9e9a0834085410d820e043407f410f939e0bbc45b410d821a28cc0878f550289043e2f2911d06950436120910f0289042e044864c820f03fc08389670112137c10682290abe)) (q (ReplayFast.packedGroup 6 0x32c03880c71f520b7473e80b119ca09bc213841d007a02ec0b3908e817714842a381b91492050c05d40cb8a72062c0ea40bb87f2306a038c55f0bba01c45cc406d9732157c01b85dd05be01b4038cf4b1bcd01b602083b71732157c01b85dd0bb6112494280b911b607fc0b182df2336037429f854300e201b201bc55f01724a1401b90f50f5e4a041ae403780820f141db855f017243d481b8ac519be463c172826f19ca10746e88037149102c62af80b917324a14111823714320d546179034808343d401480e30082157c05c8a5106b9010601480e30abe01042928b990a4e080c3248029005a038c02085250abe02e40b18b990a4e080c058811901aa0d5a058c55f0d6640dc0f340418abe03a400b8b99008209642a18b368083157c05c80411a12316483e404180523a5c017802d0abe03a405c9285186e14fc40e8a1b24a200f408e86488053157c05c8b99250a111417a814d03fe1ebc0588c988017009400591f7003f2e642af80b90052007c1de81d721ea4a145e5804107de390c05d818b0196468c1ca40cb8052007c071928517320ef45e580bb0abe02e40eb90f500820fbc43c8e43002e15246a440bb9732157c05c8029003e0ef40eb90f5250a2f2c02083ef1c86038c0ea80bb202e14fc27240bb83aa150c06a8d49002d010694288db019500a62af80b917324a141dd844507de43d456287af02a9007e2af80b91732038c38083d505e6149429583ef213a2c4429f8d7a801700942af80b917324a141db804121ea40dc54380ef00161694868926b049a032c6f3400b8abe4a145cc80b9078a0edc02090f5206e2a1c07787af01f21654005801f19c60db429c8708803f065400f400b801e0f045cc842919ca00a42a68d83001602ea07cc55f250a2e6405c83b7008243d481b8a8701de047c13b81d50a8614fc21640ef8f5e003c20d841d01de2fa45ff88db02360b42077c7af24d603bc0e988db1cbd03be935826f0e2e37dc065d0a1031e2b148cd873a8167032c3d48bbb016e1802033c5e90be101162da8016804b01140e78024808b009409680250166019c5478aef016601144c489e7001e03bc49340b3808a02cc012824100ce16e44c3800f124a07944f24067801e009403388f302f204040fa4067804a03e4033812d1311041e1de83cb02622f2a033c179004a03e40838345008a18cc08080670c9905e60ba8024820f003c09688e081f3009400780f9067e249a07cc025068a003c19f8d97112d02d61e381e080cb06bc03282951bcd02ce1c7802480cf009402280890b7e083400b83c113a609cc083833f055e227a004c175078205e410e8008804b2a6c0e58045016a2a440078929041a019c05987fb13d200044c5802501f23fac7d88127153208f4170827306d626e207cc025016a332c54840258396011400789e9125208340598a6f0c7a009418089b904be205c54c40258396011405a8a9114de18f42b98025002e003c494831f02f618840928a5309721f1a012c0b515222a6c2dd8025146e3ec407c8a988397003c49480b507ba2a4205aca9b016647dc0938ca1008902ce0598a9a804b2a6c0128a91078202d20d4c30f174a0df41bf829702fe037205ac02515220f2c5298017035229ba012c0250167231c6cb89e8804b019c052802505820bac1cb89e8804b00942dd801701fe011413980b313720a448c28a9881671fec03383670166090c81885a51476106485b40b386ce01140338011051e0a2c05985e50b8641ac85b898b0832191c12780be8167003c494804500ce48ac4c58eab07221a92012c025137202cc0e588c6816700944dc8067213e003c1108928804b019c01280b3014a231c7fc800f125102ce05a8067008a1fec9458467153208947ce80b3052e03740bf82d48167011405a928b15320d3c46380550c1e0bac059422588861fec03380c7044a0f0c2b6831521da320a112ce5b12c63a8a05ac045092a399c8a8860d05962a642f283e3024d01562f285eb0169009602a80670ae21fec11288c7004a08e410f88db0706060c63a85e522ce27a2112c7fb00ce02947d88a9905221e1410f82eb11b6183c66285e50505088602f86a883ef126c00b41f5867e25420f2c0010089019e0fa801703ee019c1e281e480cf07dc87f80670fb621a2033c06703ee455479d812d12e5019e0fb800f1082019c487420f88c2193a0fbc9e90ec621f20fac1f503ee1d8c4f441f790fa07d687f907083cb04b40a28027130d072e0078f0d125105160078335028a009c42e8f3b11e906662b6802d05320c540ee814d212905b68458016828b051419a80271eb622140b68aad0b7e003c00b893314f632d41df8a5c82db0cd4013814500a608340078f4d1265051631c864d072e041c19a8027001e220479d816e821f0a1c4a9407d81120994213807c820f181c75f40ff8b5a066207acc1d14c903064e589c70bd2271205bc28b231e0b02053cf2b0ee2057c1cc408f8132027c150830f174a33143d481830f79005e00b808f025a11da047c017025a0d640478d97002e05d400780a704520cfc44940a78ae2041a047c017001e252c19f88ee802f03044e783590f7603d44328a330fe2005c000896705c2043a000cca10001005e1ac80b7011e005c51980ff1456029c7cd408f86b21fa407a8865002e28cc07f8359028a) (q (ReplayFast.packedGroup 6 0x25ea0b3c0091181058e00488d482b700244554155801223620a9c0090e49053600489f6828b002455e4143801229120a0c009139504f60048a8c826f00244d14135801229aa098c009136104b600488a6825700244e341238012252208fc00913690476004877e823700244a0410f80122292085c009133d0406004885e81e7002442d40ed80122242071c0091185037e004889881b7002455d40d580122122066c00910ed02de004885680cf002443840658012299a029c009138a2ae46cb83ab11a500ae00488d511a617a446c402780122504033816e80170de483c4009804e04b400483c50015009e00480b7025a00ac029820d00ca009c0a280d510a62644450831912d901960968065005603340298229028a083400780270336238a032c1cf00ca00ac0668053044e0864004850d01062a2c5ac87c502263312066c009016f04b406640b19d060092044c0170a9e056c2a686ea80fb020c15584e3016101ee262802480cb01940044037861e18ba015c00900ca073c004850d00560f1c1df803f0f8e020c1da8133176a1b0408e402b804e00ac5c2802b004e003c875802b004e10040968397006e01ec17788ce80f700ac0138991045a393a01bc027006e0e3c7a6906b05fe00042e08e9a80570f14004c009068a00aa004c0db071e00ac06d80b700fa0904004807b026d00260158089041a090407180db0c6602dc03e800f0b7e005c1e0800901be274c13980ed205a0abc08582ef03e503b6044820d04820cfc81c883681bf037c01590f50b7e005c5e280db01da428206fc00900560224106824100fa003c06f40098056038c2df80170782036c004810101db14bc75840e3921a036e015851d02ea0834725807c816f01f40158175041a069c01580b700fa0cfc4be40b7921a00ac942855f0c6601f405b80db002e05d41e0820d01c625e444e896b0c9a03cc77d8851128604ac00440e3805605d410681a700f9036e31980ed20be25e205bc33900f900ae013812d005501f605b834500fa046c029820d021e157c06d8633001e193c28480e28237036c00783c102da44c2087c90d01b501f603e80db825a036c00788e880fb003c89880b7068a01f444a8d9702c900269428345001101f603e80b7068a003c898890d250a043c1c78009848216fc00b8a870012060c18b818919b5043e31980b7001e44c41e0801709fe3aca03ec633016e003c898810f0a5e412c2f8811b0bca03b400780b70abe3ffc64e91310e024a140ba9215068a04ac72f8df7064a14241378ce500fa37ba08dc0b7021e14bc800410f921a04060e8820b043a05d205bc027079e003c01390471235008e2b68795051e02dc01140df9e9a3bec06f40e98c5e1ea40e1918703860a445cf40d78aca2c8406380d70516054a066c3bf0015009e0968026807f13142638629021d009e08080cd098a131c314803f01d22804013810f838e048a066c12d023603a401f80cd00a604042b88d0714020f1c087811d83820a3c0be818116860af208dc0e9195a033610681cf019a004c59085530aed03360748219044e0404066812d021f15c40f08d06820f35441334105824a1f1a080c12d0fb216e458540f98fba025614683b9012903de292802481df340401240e981d209042dc800f02de469c6338a17014e42ec45440e9825a1fd2066c20d019900fe096803e8043143401040e3921220fc079889481b7003c3b440d5804e05144a940cb89f2005a00ac01513d902ee0f481290355005600a8104817318f432b4015802a1d8c4414015955e29e431e80b9137e061c40486570a5e406464b862d06fe0b7c05d867f102a005205dd01b085e40641399045155102e631e865713da003c49883991e0a078c2978e83001e05cc6809178816315346854021827619b42728021173622cc5964095879a04d2038c071025a2aaa038c071012a04b4533409584522d3c03680b1078a005c18283cb02ea290c544812707ca2af488d8095004a2ef40c7814081630a342b14071825a2ae2036cb4f061e04f46a54065825a002a00fc01f13c1017e77d86a9041a017a00fc12d00ca007c4ee4065929e019403688210c9501b60368070803f007c4a783c5041d01c64ef900713c101b62858017078a2774032838f13c501962dc89de808f191419e404192820c044e5403d924204a443b4029969e0a8414880f7092e33a200fc0170a1602e2005cd07007a002c1328de11402157c01c8047043a201c1de8229018e0f2c00f88db0c5e18c48f18bcb115e044c55a864e803f157c66f801f0abe0192005cd07077a0f4403683251a0e280401e80170052036c0058e430a2202ea014cd07007a010450092850abe00a41928071035e1e9c3ba8bca80e34a1446d855f002e07fc4038b590c5e152432480b1166d00a603883251a0e003c500855f24a2005c27180290162477205dce67166d02e601e820d001e005c725911f02dd02c61fb8599090e3272038c32500da341c5009285008200f400783bd07a201c45608a1b0266041c05892151bee379c72f83028163157c00b8c81222a06bc0c2820b0a7a15040cb8b3680e31bec683406d868a341a020c3cb1a0d00f60ba8d06806f043c4c84029988e2d7420484151665002e012800b00820f141db80290abe02e45cc9285006e17742ed81ff0f5e20c40368ac51bee) (ReplayFast.packedGroup 6 0x7940b780130476093c08582ff008d004e00980af172d006e00d83c5000615741de80130072191c128403980360f1419280388037000c00d83a308be1dac16191d707ae19a401e84b500f6004c0248d790b4a348413a80ef10f21a441c3404980f60934124880b10f209d4077401b803600f600a803d0546106400183b50092005415189cd03fa049400784ad077e1254009813f022a0444047808d0c8e099c127836120d1023e24a80fc811b00540c080911e560382024c419076a109421380030026286c0bb82490b4a0c94693401b802a00f4151841900060ed421284270026006c0468a1a80370054007801b041a0f7402a401b8006005401e82a30832006c4e687c68037000c00a803d054612b425a8419001e03ec1da8425084e160400984e1003604fc0898111053201243238267011e026c15f824f20d20bdc05f4049824a01541928171058e1514162832d02d2331c6f68ddb0d52256201ec04900790236124821902ee0902024c00f000610644e681fd024a05bc0a284b5095a004c0e880a70d52042c0958647049e2e945c1403d8006004c046924723aa19a456a90a7021607940ae8e69064a00f4024408d801e05bc00a808d04520f72046c3b9000639a404685690492086413691d9064902367348465096612ac1dc8015002600cc0ab88db011e1524085808d249205420abc15700a636641068bda82af01f410e41518092079207ec3dd0396038606f8d2501a900e601e8038811747bc0a0405b824a003603d84e4800700341e28003002a003c11682ff00ba0c7a001c00d078a10941e383b501fa005407f800f00b60efc51c84b5095a39ac00980e101f606ac001803316b201740898151011e2e94870823504e642c2001c01501fe06ac007805b002600b4123805d027e1394001808b0d5208bc09582190f150386007805b0026261450d824700ba005407f8127096a12b407081518d5204aa070c013174a06a41c580e081fb005407f810a80930aac0a88c9105662bc2006c5491cd6049c01a80450796070401c83bd07a2004c87a8807143600cc5ac800d022607945cc82ab0552014c3b58e1b08620a6201ec0130a96138c7348fe901fa049c924803d02b200541518e691fd23f6c02491d5248e055a0acc3cb065e2fda07ec54b09c639a47f48fdb249201140f2800f036e0aa40ff8c16809311942ac81b5035500f6016817702b100e67348039007a2ce415992491bb500f67348039055a0ac49248b32807300e47348b3d007a37bc15a92491bb900f67348b3d05962b6201ccde9007a2cf415782b71bde377401c91dc807b1bfc07e8cf1001e3f546f482c91bba0ae46f7803909c6049c60f82a902be00f41838c7e8073143c26e84e3183e068c29e84990a8237a46ee8cf1056e057c59e8c7f009200e478b923f005a00bc197826702f200520d1c50f059a37cc2718c1f1aea39a40248fd515f637a4164800f1b5237740de81a303fe00f4076860909de1952164cc5701920b2437f82cd967a1534678850f0597138c0b58c1e859303246f48def055e1bfc59e42c59886145463e41719bc62cd40b8816919d640a463b42c388fe015a104c02704110b060b780d5057707a402a8add01bd005e20b80168573100c00b42b7880e005a15ac40b002d0ace20680168563102400b42af8822005a156c415002d0aae280801685530f9400b42a38b76005a14fc511099d0a762888450804b149c012429b8a52009214cc52b00490a5e2228024852b1124012418d831a0092145c52300490a1e2258024850b1104012427f8a6e009213ac5390049063e0c78024830f061c012427189960092137c4cd0049023e5a7827480ff01fc047406f965201ba0eacb4f05c1062e942827080ab05bc08d805503aa014a02ac285023609fc0ca826f0bca01541398e452456062a142c11b1942049a141d22b024d07568e381d484ff09fc137c26f023509fe2f2920d004d09de719812684df3d540ea40378aba191c01b4209832a014c08d86550c320822135c3bf002e0f2c2dd801484d304d48218136828f08448b385e5028e49aa132c00f01a9097e007811a848b0f8c0934243875603ca120c32504d908f60b3819ba012038a0c2c30105fe048a0c0c1cb042222ea027d0ad009d05f618b829e82f33ec402940db830a0092029c00f0be209040cd818100a605e40be80db047a14bc299900b004909063b18180847b036c05c81788473444400b423786a200520bec00f0be205f4804817881eb47dc0934009801203d200ac00900290106004804080ab002402a40c18012030201ec009007908d6004872e835b00240d6410d8012043203cc00900f1068600481a0839300240e4409180120242093c009024d08c600482fa845f0024161422d80120a8a114c009232d089600482c48447002481e42218012307210ec0090f49083e00487de8417002435e420380120e120ffc00905a507d600490de83e700243f041e78012293a0f2c00915110786004898283af00244db41d5801224820e9c009134d074600489f4839f00244b741cb8012242a0e3c0091469070e00489d08383002452141af8012219a0d5c0091119069e004883a833700244454197801223e20cac00911d9062e00488e68313002448b4181801227ca0bec00914c905e60048a8482eb00244ab416d8012)))) (q (q (ReplayFast.packedGroup 6 0x30e148806d0c5617743d485e10106478c1bb8215187203bc038834f0f0a0954059807784b635e2038c463009d01b6148827916be1c4406391cd05ce22c43c284630bbd002e03b806d00c20054029800f0bd20a941b380551d8e45f440b86190c7a0c7400f81f30cb20e5c1cc81f908ea0bc4005406d83a200243b181aa80c30184034c00f00a90186030806900ed0186004806100a601c403680ec80e342940308053026a01b671980f480d30c6c034805300e201b413b4077801203b43b1814c80e301dc02a807100c3062c0308627018501c600480b700a6051c03881371e41051e032813522d605b203bc00900aa02dc0978f2b063e042c0ba813700ee014a05bc0b7035504fe190831f0c320e341538817072e053205bc0ed016e0004080413b841a08442d48014826f186417f8817026d04e6297829a8253339c598821702d63b3460a403b8226064401d8148819f003c06741179e1a005208ac13b046501c62b885c509a206ac08a80711e76042a08ac1ab03a20674095411182de036606c80de821b01ec34386470aca0f443ff8287175103f6079812f023d030e2af80e922ca030a07dcd9701c503e66cb81c0819f46b40b74085810a0a62003c007019d03861359167028e17ac09340d99b2e065a067c093029a365c0a240bd8bc2122c02b40ab85de0a8c3094007800e0024844810d003d027e8d68014813336640294095801e065a049c00902aa001c84480e280ff2e6400a407380f603bc14c827f2049017602b866680b3003c06f40318bca17ac2178244800f061c0a58059000e0774018805d0c5a09bc1bf838300660b7c609405d80ba00c40ee8009004a0a6429f8547052e06e40db83eb008602ac536803323c6044439b82c680bb18a431585d90531001e00480070c5218ac3118e30800f002400382990c5a0e0c7368009185a09cc312857f074e024a003c0590012001c012918d0a8e06e41f5805d070603ec46d80c7050a02aa02ed0131d460a1441388ae800f0164004862d04e20e0c880844f05263a8c40a80070371016600480d904fe009407086290c5a0a54243848b0706336c736910104e62bdc2bf8092806309c41438298801707145754009801205fc0c180310016017402981d5029647347a8805880bb003c02a805d0012061c0399089029901ce004818700ba12fc0b98e59075a01ca02ec009030e04f400f81e522320eb40e340318012061c0b9814b00ba01fc25f803100a60264187837d04e6025480e81c681330174004818700fe12fc0f2813d0062014c2f480dd002a1304261861f03c20c945958ca122fa3a6c02a81fb04263d32018c009030e01fc25f82a123fa00c40f090ab00a901fe02e80090306052c06e801500fe0df465782fd061e02d40d0808d039a014a046c5570c4101fe00481870296037400a82730522014c2ab809501f901ce0e3814300363fda02ec05d16be0df4139828901ba0054004818700e6014c0bf8173029639642ab85d122fa10bc00d89fd216d01ce02984bd026a4614032405d8012061c184830f00aa017425e813502ca0194000816c80bb0374184805500120dec18782fd030e05cc00a805d00a6155c18e8e59041a1f740a18f59039d0176184805505fa00248518031829607b41a7400981ba005404c800907023bfc1bf827305220a3418b80530aae03f40528b790a9e06ec40d83cd2365002600480310a8e2de2018c0dd0012204c0ef8099002a00c441a8bd48063014c2ab830f070609cc07e400982960374004805d103201fc05e80730062014a039c14b05221cb43f94031813e01740a5881901ba01fc05e81bf006202d4007800901321714067807301f20c3c1998835011a0a74218836902e103e62e280150706336c139822b040645f2067c09f00ba06dc2a684e4817b00b405a91d480ff02945bc80f90a9e06ec74a8133103501760a580dd002a01740528b79001e153c0dd906708ce20648d9842f11b605f46628273164a014a02ec0dd0132005402e830f0706331408a405d80fe07c4004814b01ba005466d88350726189c3158375017a0b8c2ee805310320f6c1d085ab1f620174067407f837206dc09280cf01ba026400a830f00fe0e0c08ac05304e6155c07ec5cd1dd6006a004c0990296031406c81ef07122b8c5bc83eb024a03f402b81bf062204cc00440fd806204945bc814b019e02d409d84b7094e1542067c009198a033c17e831f00a9002604c81f50342037400a80530aae002417e86208013037400a80530aae0e0c139800f00aa17348168008813f0e9404f4093802a049c10180930391027e04c862d029603f406e8383051a045404f81bf100e3d8208ac1bb0272045c14f40fd8c5a0e0c40c821a8133052c04c405980b21fca06ed1f701ba282c0298201024e080c37b8ebb028503ee1c1838103be344206ec14b030e026607d827504fe151c1f581b901320374144817d070618b418a8a51053103ee0c380e10162009404283af103206fa070c1870535032e38883830226492a05fc12b001e07441c8816e815f3274029409b81961c62048c1730535023e10685a9012102360e7814316ca071a024c185063d011e0b380df0d7204b201ec11b025e03b201cc16f03ee072a00dc1c10bd2050a009c11b025203b2001c00300360f1c1e683d1248e0054924800f0546) (ReplayFast.packedGroup 6 0x7ac011403580a20044011802f00ba07ac00f402380a2019c00380110282075c01a806f024e0aa428680710a5e14cc01e80ef00f600340d8823f10f2008c3b5855080e301440038141006a01bc0938ff1025500d60288007006901be028800707be005408e801105b6014c03790a70a1a19aa037c20f1f6101b67d88053049601f2033c015005e46b4033406b8c7a195c297853301dd019e0288007005e004409680e300ba0552032c05b0d51017631e86570a5e14cc07781731e090146028800500ba003c02a806123de050409581d7014e18f409186551942179414180c080c30014121405d800a04040e991ef00d1015e0f48add017605ba026c155009a0052028c015009e056c3b181a6809f033c6cb91ad01290136108825e809747bc0804047827a3aac0f04045852e00f603d80f6806700cc0c78008804b01ec012402b8bca17ac1224029808a1982013c2291df5006e09382031d75004600d814f004e004400d82230d52001409540278022006c0d5814f02c602ec0e8401b8036009c0088101214a059200dc011004e006c0158005005100ae008801b004e00ac81c8d97034d006e0158027007a006c00a82110335006e068801a807b009c00880050486009c852802b872e00ac177800502cd00ae013831b008e047a013c01104ca025400782ba803701340258011009a006c0138011001e0b02013d0a500a603b407980791e0a0c34889865902e610bc09c401b809a0044007801b019a402406a401b801e013402980050056009c00d88bb039604bc09f4027801e00440028053004e0054160803d238e03c4071403d81e20552013c00f002201340298027078200441608005025e026c09f80e2804f003c02985e9004e00f4816404d80a604d41108f5503cd00ae029801100560884026800502ce003c0c4820b027d013608f800f008f05940088067033a0622015c011008e00ac079800f214a0652015c04b002200ac0298005102e18f407d404b802204047bf801e808f0044015801100a60d9c40b863d019a003c118402b80a60534076802b028201d40aa906100d100ae0a68005008d00460258011029a04d401580479b2e0552015c0050282003c35c811a8023003c0158011012605ec02a8046805700ac0088093031207ac08f402b8022024c0b281d3001e1ae40cb4011800e00ac00881c30096074c02680530bd209f472e85cd0b9e347c30e842f0a5e02441b8404d8056025400cc1d300323bea01dc045015900ae6cb804a8023012c007803b01b200ac026855f06820042026c03b002a0134108823c809b3bec008403b801e00ec008402b801e0044015803b80be0152015c053001e0044003804b005609f4104804d0076053409d8e40807700ec0278557046d013e008804b0bd209ea026c0530502049a015c05302aa00ac084801102ce055400780df060200ec1a880e3002a12ec31e808c8023003c00381d3009600446cb812c8023001c0a0804b04020054008812701fe17ac813820d1f1631b2008c201002a001c0ca811d009a026406b8011102a4034685404d814a001c0ca81d3007608343ee91bf18da0bac3fe839b024a078c5bc8c8f1645012e0a78065000e1ae4095403b800e00d4017803b03a205d40a6863f0caa17942f485eb0d5e014c3678126807700d40f5802e806b00bc09581d3024600040a0402f801e015408840299df603f419040258076002200ec4310326452200cc20d042201fa005c1730a5e03ba004c29922ba0092002c009001600141878cc500320d3c00e811300a200a200ec00b00321e141a78261001600643c28291000a43a41a78263061e020c00e8fe90206076412a9202803b002c00c834f000a0c3c66280090232089c01440198016002400c80a3012e013a00cc0090016001400e8019061e331414890e9010600a40908119020e320c901802f01ca3fa2017c25d04b22d42014c30f198a0a44874909901061ef40b08c8300d6041a00ec30f198a0a448748083022603ac02580330f7a0664641864701d100660058005061e33141508291010600241a480190226032c02587cb0516058200cc00b000a0c3c662829121d2020c004801d003200bc0c780290152032402e40298016020c002801d005e0c3c662812100320a841488061001202745d28029087e177c242848f0106099c02683d9006a02247ea80e6809b0d1c00a80e50aa210a435b80ff043900761488009003a066410f8c72803b00241878cc50522426492582a1069203a431487bd012e2e94014829501ed00160d08005003a478c0048061001601b41488083002a015c5a888b1041a01340cc821f11b600cc66282530226049c1928c0100aa409c0d5810b2086019202bc005003a20d4004800b00da0a44007820500aa18ac2ee85e5016e19541344005803a0024005806d05220d3c3c2819f239a1c440ed826304c200147f4401d8012002c14887d123f60df41c085d3091601dc148837d062a0c5c8fd87d109160e04041807100de063400e80a303650076054801d00ad01be148837d062e47ec3e8848b070201bc9258e6f052e22c2038c29106fa0c5c1c080f50fa101b6148808300da18ac18b85e101860e04059807101eb031404b924b050e236a059c2910c5617743d4807781060d3c3c282551cde0be4059862b0522178403780770319)) (q (ReplayFast.packedGroup 5 0x49c00780df0002043c343826700650086001801100f6005c3e38125004e1aa402c4003802201ec00b8003020a0082001c02b0006003c0f580548007004400b807b076a14345ce87c7003a00140058015004a020c0118003040e01ac07781e50a5e03fc1338046804300ac00e8015000a004403d801700160474095850d0f8e2e741da9053024e008401282670246003c05380548043004400b807b076a14345ce8005001600843358055158e012200ec01d01da009c0aa8005001e05048f7811a803b00bc0038011002e002c00780410236050400a8143063e3bec092804d0f8e00fc02981450aae00747d8402f800e004400b800f0236143403281408047095c2ba4017802e0014003800f004e037c1128022804f013c00a4023802a058c1518fa2802f003c01780170056002c00a80df007202ac0b74017805e00ac0058031002e03e445d4017802a009c00a802b00460a8c0fb8e4701c60aac00b4031802a04b41078ff8805f002c011801500aa00bc01881d70262083c09582ab007900c602a81eb005500be0158061011600ac0058015033a04c4107812b1f6207dc029860d00621162015c02b000a074c0078197009600ac00281d30022002c017800f032e0c0428681c3029a007c02280531a26016c18f4045805600140e98011001600bc0078197060200fc77c87c6805f002c0e1801f00460aac01781d1007b07dc00b402f802a0a8c0e8402b801e056c04f81968017002c015802e801701a4005402b8056002c01ac00500a201840ce81412112075a017c00b0022003c02a802f0056001400a8045007a014c2178ec7018247bc03c402f8056002c00280110a7e147c1df8015001e0154017807b001a0a64092829700a63ec4354820e805f00ac0058005002a14bc02a821d00a200441df82a3090608340178273057a0bac01a4051803e04040a6851903a500d64018060805f002c002802b00aa00bc0309063028202e40eb402f8202418c0e9400b801e00ac00883bf004600d401781a701be056c07181ad05560c7c0d2900307fe002a01ac155005f00bc0158011077e00541088ff906420a8c0ff402f805603540cb805701bd00ae015802f001e0442017c069005700d4017802b009a3bea015c02f006a045c071863d0056014c40b8162805700bc01a811701c618f40b18efb0caa17942f5802b024e0a5c9158b65011d00be01a8007025a001c0a0802f00220efc00a812b041e459c07080c0806b001c00a805f00220efc1078fb100a601f4147909f0fb900be0038011002a007c0e9802f0bfa05d405f826b00d900be00381d3060200548bd815a8047014401a814d005e) (q (ReplayFast.packedGroup 4 0x65c003800d00a5001e000815b001204040e88011003e053431e819722be344c297800701de298c0e9400d800e0062004c1d1000600441e282388003000c0088009078a007400081f7002a058a000c0090016000c0068011002e01ec1e2801d007222ec0e081af23de000409881cf006e00ec093401d803a003400481a703560bbc0108610803b00340018011002e01ec1e2805701be058c8f78001025a043c01b8029024d0036004801d02a9002600180091732004400b807b004a000c00680db158600242bf400d802e002c03980108013004400183bd0022000c00b807b004a002c011800d0afa001c013802d01b602c40048541036a010c05080c7018a1aac66f810d064a04a2013c0110006005c03d80251795008e008801700f6008c012c0810109008e00881331796000a00ec05701d9005e005801d1b2e005a010c0030bca17a40318052802f000c0f28145002e070200ec00301c622ec0aa8017897e14cc31e86530a2e398c2f2842f015d005602b81aa801700441e58003803a000c844800b004e038a005c069001600d4001400b800a000c00b800b0022003c02a8015010602d41da856d0f2a0a3c05e4015800600ac00e81eb03ae03047fb4003804200ac00e8003002a004403d8017001614345ce83b5004e054c0b1812d20a6) (ReplayFast.packedGroup 2 0x7800500023d2c00140058002001c002800903ae03047aa4009800e000402a80031cfe16a400d4007801e000402a80050282001c00986a8800f000400180dd0402050c0a081450022000c00083c503ee045402a80dd0d52049422e808701a62d02000c00f0002001c00581c2800f00040ad80090202)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32854 : (runProg 6 (evenMask 217) (s32854,get4 s32854 0) p32854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h54 h58 h61 h64 h76 h84 h96 h98 h107 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u128 (R u126 (R u112 Z3293 112) 126) 128)
  have u124 := (R u128 (R u126 (R u112 Z3302 112) 126) 128)
  have u120 := (R u128 (R u126 (R u112 Z3304 112) 126) 128)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32854 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5667,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z7078,Z1818,Z1818⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7782 u31 31),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5044 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1041,(R (R Z5810 u107 107) u127 127),Z1041,Z1041⟩,⟨(R u71 Z2010 71),(R Z7256 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3386⟩,⟨⟨(R u71 Z367 71),Z5358,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1242 57),Z6786,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2251 12),Z7469,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z4103⟩,⟨⟨Z629,(R (R Z5478 u107 107) u120 120),Z629,Z629⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6891 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2613,Z7642,Z2613,Z2613⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4714 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z5698,Z897,Z897⟩,⟨Z1851,(R Z7138 u31 31),Z1851,Z1851⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7825 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z291,Z5216,Z291,Z291⟩,⟨Z1074,(R Z5854 u120 120),Z1074,Z1074⟩,⟨Z2053,Z7284,Z2053,Z2053⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R (R Z5388 u107 107) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6819 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,(R Z7502 u28 28),Z2336,Z2336⟩,(R Z4246 u124 124)⟩,⟨⟨Z657,(R (R Z5507 u120 120) u127 127),Z657,Z657⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6923 u31 31),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2660 u116 116),(R (R Z7688 u28 28) u31 31),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4944,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z941 u20 20),(R Z5745 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,Z7175,Z1902,Z1902⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z318 71),(R Z5275 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6717,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u57 Z2100 57),Z7347,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3644⟩,⟨⟨(R Z488 u76 76),(R (R Z5417 u124 124) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1368,(R Z6849 u31 31),Z1368,Z1368⟩,⟨(R u112 Z2487 112),Z7553,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4300⟩,⟨⟨(R u7 Z707 7),(R Z5578 u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1750 98),Z6976,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R Z2689 u20 20),(R Z7721 u116 116),(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z4536⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4997,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1007 84),(R Z5781 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1954,Z7223,Z1954,Z1954⟩,Z3322⟩,⟨⟨(R u7 Z335 7),Z5319,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z6746 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u98 Z2171 98),Z7439,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3800⟩,⟨⟨(R u12 Z548 12),Z5448,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1393,(R Z6872 u116 116),Z1393,Z1393⟩,⟨(R u121 Z2541 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4362 u124 124)⟩,⟨⟨Z754,(R (R (R Z5623 u96 96) u107 107) u124 124),Z754,Z754⟩,⟨Z1766,(R Z7025 u116 116),Z1766,Z1766⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7754 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R Z4613 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4688 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5675 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1826,Z7101,Z1826,Z1826⟩,⟨Z2888,(R Z7786 u31 31),Z2888,Z2888⟩⟩,⟨⟨Z265,(R Z5049 u124 124),Z265,Z265⟩,⟨Z1051,(R (R (R Z5814 u107 107) u120 120) u124 124),Z1051,Z1051⟩,⟨(R u71 Z2018 71),(R Z7261 u31 31),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3427⟩,⟨⟨Z386,Z5363,Z386,Z386⟩,⟨(R u121 Z1268 121),(R Z6791 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2258 12),Z7474,(R u12 Z2258 12),(R u12 Z2258 12)⟩,(R Z4116 u124 124)⟩,⟨⟨Z637,(R Z5485 u120 120),Z637,Z637⟩,⟨Z1591,Z6896,Z1591,Z1591⟩,⟨Z2629,(R Z7654 u31 31),Z2629,Z2629⟩,(R Z4432 u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4723 u120 120) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z5702 u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u98 Z1859 98),(R (R Z7143 u31 31) u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2961 121),(R Z7830 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z295,(R (R Z5244 u96 96) u120 120),Z295,Z295⟩,⟨Z1079,(R Z5858 u124 124),Z1079,Z1079⟩,⟨Z2057,(R Z7292 u116 116),Z2057,Z2057⟩,Z3517⟩,⟨⟨(R u12 Z452 12),(R Z5395 u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1328,Z6833,Z1328,Z1328⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7512 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4260⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5520 u96 96) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R Z6937 u31 31),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2664 u116 116),(R (R Z7695 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4476⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4950 u124 124),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u84 Z947 84),(R Z5756 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1911,(R Z7192 u28 28),Z1911,Z1911⟩,(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨⟨(R u71 Z322 71),(R Z5291 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z6725,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z7364 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3651⟩,⟨⟨(R Z492 u76 76),(R Z5429 u124 124),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1374,(R Z6853 u31 31),Z1374,Z1374⟩,⟨(R u128 (R u112 Z2497 112) 128),(R Z7569 u31 31),(R u128 (R u112 Z2497 112) 128),(R u128 (R u112 Z2497 112) 128)⟩,(R Z4306 u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5585 u120 120) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1754 98),(R Z6990 u116 116),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2738,Z7729,Z2738,Z2738⟩,Z4568⟩⟩,⟨⟨⟨Z141,Z5013,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5787 u120 120) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,(R Z7238 u28 28),Z1977,Z1977⟩,Z3353⟩,⟨⟨(R u7 Z339 7),(R Z5326 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1177,(R Z6755 u31 31),Z1177,Z1177⟩,⟨Z2196,(R Z7446 u28 28),Z2196,Z2196⟩,Z3824⟩,⟨⟨(R u12 Z555 12),(R Z5453 u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1464,(R Z6876 u116 116),Z1464,Z1464⟩,⟨(R u121 Z2548 121),(R Z7601 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4372 u96 96)⟩,⟨⟨(R u12 Z770 12),(R (R Z5630 u96 96) u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1788,Z7047,Z1788,Z1788⟩,⟨Z2827,(R (R Z7761 u28 28) u116 116),Z2827,Z2827⟩,(R (R Z4618 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4698 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R Z5679 u107 107) u127 127),Z882,Z882⟩,⟨Z1836,Z7122,Z1836,Z1836⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7792 u31 31) u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z270,(R (R Z5056 u124 124) u127 127),Z270,Z270⟩,⟨Z1058,(R Z5826 u124 124),Z1058,Z1058⟩,⟨(R u71 Z2023 71),Z7274,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3445⟩,⟨⟨(R u65 Z415 65),Z5376,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z6800,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z7478,Z2295,Z2295⟩,(R Z4204 u96 96)⟩,⟨⟨Z646,(R Z5496 u120 120),Z646,Z646⟩,⟨(R (R Z1603 u96 96) u127 127),Z6900,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2635 u179 179),(R Z7659 u31 31),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4446 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4730 u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,(R (R Z5706 u120 120) u127 127),Z907,Z907⟩,⟨Z1879,Z7158,Z1879,Z1879⟩,⟨Z3018,Z7836,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),Z5250,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5864 u124 124),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2069,(R Z7298 u31 31),Z2069,Z2069⟩,Z3524⟩,⟨⟨Z472,(R Z5406 u124 124),Z472,Z472⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z6839 u28 28) u31 31),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2412,(R (R Z7522 u28 28) u31 31),Z2412,Z2412⟩,Z4272⟩,⟨⟨Z683,(R Z5540 u124 124),Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z6950 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,(R Z7701 u31 31),Z2669,Z2669⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4956,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z5760 u107 107) u127 127),Z958,Z958⟩,⟨Z1921,(R Z7200 u116 116),Z1921,Z1921⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z327 71),(R Z5305 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),Z6735,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z7407,Z2136,Z2136⟩,Z3670⟩,⟨⟨(R u12 Z503 12),(R Z5435 u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1384,Z6864,Z1384,Z1384⟩,⟨(R u112 (R Z2502 u110 110) 112),Z7582,(R u112 (R Z2502 u110 110) 112),(R u112 (R Z2502 u110 110) 112)⟩,Z4315⟩,⟨⟨(R u71 Z739 71),(R (R Z5606 u96 96) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1758 98),(R Z6997 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7737 u28 28) u31 31),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5019 u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5795 u107 107) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1987 7),Z7247,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3372⟩,⟨⟨(R u7 Z343 7),(R Z5342 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1202,Z6760,Z1202,Z1202⟩,⟨Z2207,(R (R Z7451 u28 28) u116 116),Z2207,Z2207⟩,Z3868⟩,⟨⟨(R u12 Z564 12),(R Z5464 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6883 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2560,Z7619,Z2560,Z2560⟩,Z4403⟩,⟨⟨(R u112 Z799 112),(R (R Z5645 u96 96) u124 124),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1794,Z7056,Z1794,Z1794⟩,⟨Z2847,(R Z7765 u28 28),Z2847,Z2847⟩,Z4630⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4704 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z5694,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u98 Z1845 98),(R Z7131 u28 28),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2941 57),Z7818,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,(R Z5206 u124 124),Z287,Z287⟩,⟨Z1067,(R Z5833 u124 124),Z1067,Z1067⟩,⟨Z2036,Z7279,Z2036,Z2036⟩,Z3489⟩,⟨⟨(R u65 Z424 65),(R Z5381 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,Z6811,Z1282,Z1282⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7488 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4240⟩,⟨⟨Z651,(R Z5501 u124 124),Z651,Z651⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z6911,(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2656,Z7674,Z2656,Z2656⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4934 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z915,Z5738,Z915,Z915⟩,⟨Z1897,Z7162,Z1897,Z1897⟩,⟨(R u57 Z3022 57),(R Z7848 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5257 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R (R Z5869 u120 120) u124 124),Z1105,Z1105⟩,⟨Z2083,(R Z7323 u31 31),Z2083,Z2083⟩,Z3550⟩,⟨⟨Z484,(R Z5411 u127 127),Z484,Z484⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z6844 u28 28),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨(R u112 Z2431 112),(R Z7535 u31 31),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4291⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5564 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1743 98),(R Z6962 u31 31),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2677,Z7717,Z2677,Z2677⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4976 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),(R Z5776 u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z7211,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3235 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z331 71),(R (R Z5312 u124 124) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z6741,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7425 u31 31),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3694⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5442 u96 96) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1389,Z6868,Z1389,Z1389⟩,⟨(R u57 Z2515 57),(R Z7591 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4347⟩,⟨⟨(R u71 Z746 71),(R (R Z5615 u96 96) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1762 98),(R (R Z7007 u31 31) u116 116),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2764,(R Z7749 u28 28),Z2764,Z2764⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5031,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1028,(R (R Z5805 u107 107) u124 124),Z1028,Z1028⟩,⟨(R u7 Z1995 7),(R Z7252 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3380⟩,⟨⟨(R u71 Z363 71),(R (R Z5350 u96 96) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),Z6772,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2244,(R Z7457 u31 31),Z2244,Z2244⟩,(R Z4072 u96 96)⟩,⟨⟨Z621,(R Z5470 u120 120),Z621,Z621⟩,⟨Z1487,Z6887,Z1487,Z1487⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z7633 u28 28),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4411 u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z5660 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z7070,Z1814,Z1814⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7778 u31 31),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4643 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4682 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z5669 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z7080 u116 116),Z1823,Z1823⟩,⟨(R Z2877 u127 127),(R Z7783 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5045 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R (R Z5811 u107 107) u120 120),Z1044,Z1044⟩,⟨(R u71 Z2012 71),(R Z7258 u31 31),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3388⟩,⟨⟨(R u71 Z368 71),(R Z5360 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),Z6787,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2252 12),Z7470,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z4104⟩,⟨⟨Z631,(R (R Z5479 u107 107) u124 124),Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6892 u31 31),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2619,(R Z7646 u28 28),Z2619,Z2619⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4715 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,(R Z5699 u120 120),Z899,Z899⟩,⟨Z1853,(R Z7139 u31 31),Z1853,Z1853⟩,⟨(R u121 Z2955 121),Z7827,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z292,(R Z5219 u120 120),Z292,Z292⟩,⟨Z1075,(R Z5855 u124 124),Z1075,Z1075⟩,⟨(R Z2054 u48 48),(R Z7285 u116 116),(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3503⟩,⟨⟨Z436,(R (R Z5389 u107 107) u127 127),Z436,Z436⟩,⟨Z1316,(R Z6820 u31 31),Z1316,Z1316⟩,⟨Z2339,(R Z7503 u31 31),Z2339,Z2339⟩,(R Z4247 u124 124)⟩,⟨⟨Z663,(R (R Z5508 u124 124) u127 127),Z663,Z663⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6926,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2661 u116 116),(R Z7691 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4946,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R (R Z5750 u120 120) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1903,(R Z7178 u28 28),Z1903,Z1903⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z5283 u107 107) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z6719,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u57 Z2102 57),Z7352,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3645⟩,⟨⟨(R Z489 u76 76),Z5421,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1370,(R Z6850 u31 31),Z1370,Z1370⟩,⟨(R u128 (R u112 Z2488 112) 128),(R Z7555 u116 116),(R u128 (R u112 Z2488 112) 128),(R u128 (R u112 Z2488 112) 128)⟩,(R Z4301 u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z5579 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1751 98),(R Z6980 u116 116),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R Z2691 u20 20),Z7722,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4999 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5782 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u98 Z1957 98),Z7227,(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3326⟩,⟨⟨(R u7 Z336 7),Z5321,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),Z6747,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u98 Z2177 98),Z7440,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3818⟩,⟨⟨(R u12 Z550 12),Z5449,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u84 Z1422 84),Z6873,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2542 121),(R Z7596 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4364 u124 124)⟩,⟨⟨Z758,(R (R (R Z5624 u96 96) u107 107) u127 127),Z758,Z758⟩,⟨Z1768,Z7042,Z1768,Z1768⟩,⟨(R Z2771 u125 125),(R Z7755 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R (R Z4614 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4690 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z859,(R Z5676 u107 107),Z859,Z859⟩,⟨Z1827,(R Z7109 u31 31),Z1827,Z1827⟩,⟨Z2897,(R Z7787 u31 31),Z2897,Z2897⟩⟩,⟨⟨Z267,(R Z5052 u124 124),Z267,Z267⟩,⟨Z1053,(R (R (R Z5815 u107 107) u120 120) u127 127),Z1053,Z1053⟩,⟨(R u71 Z2019 71),(R Z7262 u31 31),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3430⟩,⟨⟨Z387,(R Z5371 u124 124),Z387,Z387⟩,⟨(R u121 Z1270 121),Z6794,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2262 12),Z7475,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z4191⟩,⟨⟨Z638,(R Z5486 u124 124),Z638,Z638⟩,⟨(R Z1600 u96 96),Z6897,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2632,(R Z7656 u31 31),Z2632,Z2632⟩,(R (R Z4434 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4724 u120 120) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z5703 u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1862,Z7152,Z1862,Z1862⟩,⟨(R u121 Z2962 121),(R Z7832 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z296,(R (R Z5245 u96 96) u124 124),Z296,Z296⟩,⟨Z1082,(R (R Z5860 u120 120) u124 124),Z1082,Z1082⟩,⟨(R u112 Z2058 112),Z7294,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3519⟩,⟨⟨(R u12 Z453 12),(R Z5396 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6834,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7513 u31 31),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R Z4263 u96 96)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5527,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),Z6940,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,(R Z7696 u28 28),Z2665,Z2665⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4952,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z948 84),(R Z5757 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1914,(R Z7193 u31 31),Z1914,Z1914⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z324 71),Z5298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z6727,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),Z7383,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3661⟩,⟨⟨(R u12 Z496 12),(R Z5431 u96 96),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1375,(R (R Z6854 u31 31) u116 116),Z1375,Z1375⟩,⟨(R u112 Z2498 112),Z7572,(R u112 Z2498 112),(R u112 Z2498 112)⟩,(R Z4307 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5586 u124 124) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 Z1755 98),Z6991,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7734 u28 28) u31 31),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4570⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5015,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5788 u124 124) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z7239 u31 31),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3355⟩,⟨⟨(R u7 Z340 7),(R Z5337 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z6757,Z1182,Z1182⟩,⟨Z2198,(R Z7447 u28 28),Z2198,Z2198⟩,Z3825⟩,⟨⟨(R u12 Z557 12),Z5454,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z6878,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u121 Z2550 121),(R (R Z7603 u31 31) u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4384⟩,⟨⟨Z772,(R Z5638 u96 96),Z772,Z772⟩,⟨Z1790,Z7048,Z1790,Z1790⟩,⟨Z2830,(R Z7762 u28 28),Z2830,Z2830⟩,(R (R Z4619 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4700 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,(R Z5685 u124 124),Z884,Z884⟩,⟨Z1837,Z7124,Z1837,Z1837⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7793 u31 31),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z271,Z5196,Z271,Z271⟩,⟨Z1060,(R Z5827 u127 127),Z1060,Z1060⟩,⟨Z2024,Z7275,Z2024,Z2024⟩,Z3446⟩,⟨⟨(R u65 Z418 65),Z5377,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z6802,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2306,Z7480,Z2306,Z2306⟩,Z4224⟩,⟨⟨Z647,(R Z5497 u124 124),Z647,Z647⟩,⟨(R (R Z1604 u96 96) u127 127),Z6903,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2651,Z7667,Z2651,Z2651⟩,(R Z4447 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4731 u124 124) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z908,(R (R Z5707 u124 124) u127 127),Z908,Z908⟩,⟨Z1893,Z7159,Z1893,Z1893⟩,⟨(R u57 Z3019 57),(R Z7838 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),Z5254,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5866 u120 120) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u112 Z2071 112),Z7301,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3545⟩,⟨⟨Z473,(R Z5407 u127 127),Z473,Z473⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6841 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2413,(R Z7525 u28 28),Z2413,Z2413⟩,Z4276⟩,⟨⟨Z689,(R Z5542 u107 107),Z689,Z689⟩,⟨(R u98 Z1739 98),Z6953,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2671,(R (R Z7703 u31 31) u116 116),Z2671,Z2671⟩,Z4494⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4960,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z969,(R Z5766 u124 124),Z969,Z969⟩,⟨Z1923,Z7203,Z1923,Z1923⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),(R Z5308 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z6737,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2140,(R Z7413 u28 28),Z2140,Z2140⟩,Z3689⟩,⟨⟨Z519,(R Z5437 u96 96),Z519,Z519⟩,⟨Z1385,Z6865,Z1385,Z1385⟩,⟨Z2507,Z7587,Z2507,Z2507⟩,(R Z4319 u96 96)⟩,⟨⟨(R u71 Z740 71),(R (R Z5608 u96 96) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1759 98),(R (R Z6999 u28 28) u116 116),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2757,(R (R (R Z7739 u28 28) u31 31) u116 116),Z2757,Z2757⟩,(R Z4586 u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5023 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1023,(R Z5802 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1990 7),(R (R Z7248 u28 28) u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373⟩,⟨⟨(R u7 Z344 7),(R Z5344 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),(R Z6762 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2210 u171 171),(R Z7452 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,(R Z3966 u124 124)⟩,⟨⟨Z599,Z5465,Z599,Z599⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z6884,(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z1473 u31 31) u61 61) u157 157)⟩,⟨Z2564,(R Z7621 u116 116),Z2564,Z2564⟩,Z4404⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5648 u96 96) u124 124),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1797,(R Z7058 u28 28),Z1797,Z1797⟩,⟨Z2848,(R (R Z7766 u28 28) u116 116),Z2848,Z2848⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4706 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R Z5695 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u98 Z1846 98),(R Z7133 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2945 57),Z7819,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z288,Z5210,Z288,Z288⟩,⟨Z1070,(R (R Z5835 u120 120) u124 124),Z1070,Z1070⟩,⟨Z2042,Z7280,Z2042,Z2042⟩,Z3491⟩,⟨⟨(R u65 Z427 65),(R Z5384 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z6812,Z1288,Z1288⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7491 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z4241 u120 120)⟩,⟨⟨Z652,(R Z5502 u127 127),Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6913,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z7675,Z2657,Z2657⟩,(R (R Z4458 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4935 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z917,(R Z5740 u120 120),Z917,Z917⟩,⟨Z1898,Z7163,Z1898,Z1898⟩,⟨(R u57 Z3029 57),(R Z7849 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5259 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,(R (R Z5871 u124 124) u127 127),Z1114,Z1114⟩,⟨(R u57 Z2086 57),Z7326,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3551⟩,⟨⟨Z485,(R Z5413 u124 124),Z485,Z485⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),(R Z6845 u28 28),(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7537 u31 31) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4292⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5572,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),Z6965,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2678,Z7718,Z2678,Z2678⟩,(R Z4508 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4977 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5777 u124 124),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R Z7217 u28 28),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,Z3318⟩,⟨⟨(R u71 Z332 71),Z5313,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),Z6742,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z7428,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3696⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5443,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1390,Z6869,Z1390,Z1390⟩,⟨(R u57 Z2518 57),(R Z7592 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4356⟩,⟨⟨(R u71 Z748 71),(R (R Z5616 u96 96) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1763 98),Z7022,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7750 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5033 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1030,(R (R Z5806 u107 107) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1996 7),(R Z7253 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382⟩,⟨⟨(R u71 Z364 71),Z5352,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6773,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2245,(R (R Z7459 u31 31) u116 116),Z2245,Z2245⟩,Z4076⟩,⟨⟨Z625,(R Z5471 u124 124),Z625,Z625⟩,⟨Z1490,Z6888,Z1490,Z1490⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z7634 u31 31),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4412 u120 120)⟩,⟨⟨(R u1 Z823 1),(R Z5661 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),(R Z7072 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7779 u31 31),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R Z4644 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4684 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5670 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z7089,Z1824,Z1824⟩,⟨Z2884,(R Z7784 u31 31),Z2884,Z2884⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5046 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R (R Z5812 u107 107) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z7259 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3390⟩,⟨⟨(R u71 Z369 71),(R Z5361 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z6788,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z7471,Z2256,Z2256⟩,(R Z4112 u120 120)⟩,⟨⟨Z632,(R (R Z5480 u107 107) u127 127),Z632,Z632⟩,⟨(R Z1499 u125 125),Z6894,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2620,(R Z7648 u28 28),Z2620,Z2620⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4716 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z5700 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u98 Z1855 98),(R Z7140 u31 31),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u121 Z2956 121),(R Z7828 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z293,(R Z5220 u124 124),Z293,Z293⟩,⟨Z1076,(R Z5856 u127 127),Z1076,Z1076⟩,⟨(R Z2055 u48 48),(R Z7288 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3505⟩,⟨⟨Z440,Z5391,Z440,Z440⟩,⟨Z1317,Z6823,Z1317,Z1317⟩,⟨(R (R Z2342 u110 110) u125 125),Z7506,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z4248 u124 124)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5518 u96 96) u120 120),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6934,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2662 u116 116),(R Z7692 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4464 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4947,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z944 84),(R (R Z5752 u124 124) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1905,Z7182,Z1905,Z1905⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z5284 u107 107) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6720,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2115 121),(R Z7356 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3647⟩,⟨⟨(R Z490 u76 76),Z5425,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1372,(R Z6851 u31 31),Z1372,Z1372⟩,⟨(R u112 Z2489 112),Z7556,(R u112 Z2489 112),(R u112 Z2489 112)⟩,(R Z4303 u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z5582 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1752 98),(R Z6983 u31 31),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2719,Z7723,Z2719,Z2719⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5000 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5784 u124 124),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u98 Z1963 98),(R Z7229 u31 31),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3351⟩,⟨⟨(R u7 Z337 7),(R Z5324 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),Z6753,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7443,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3821⟩,⟨⟨(R u12 Z551 12),(R Z5451 u120 120),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z6874,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u121 Z2544 121),(R Z7598 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z4366 u127 127)⟩,⟨⟨Z761,(R Z5626 u96 96),Z761,Z761⟩,⟨Z1773,(R Z7043 u28 28),Z1773,Z1773⟩,⟨Z2825,(R (R Z7757 u28 28) u116 116),Z2825,Z2825⟩,(R (R Z4615 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4691 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5677 u107 107) u120 120),Z864,Z864⟩,⟨Z1828,Z7112,Z1828,Z1828⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7788 u31 31),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z268,(R (R Z5054 u120 120) u124 124),Z268,Z268⟩,⟨Z1054,(R (R (R Z5816 u107 107) u124 124) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2021 71),(R (R Z7263 u31 31) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3441⟩,⟨⟨(R u1 Z392 1),(R Z5373 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z6795,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2279 112),Z7476,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z4192⟩,⟨⟨Z641,(R Z5487 u127 127),Z641,Z641⟩,⟨(R (R Z1601 u96 96) u127 127),Z6898,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2633,(R Z7657 u31 31),Z2633,Z2633⟩,(R (R Z4435 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4726 u120 120) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z5704 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1869 u116 116),Z7153,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2963 121),Z7833,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,Z5247,Z298,Z298⟩,⟨Z1088,(R (R Z5861 u120 120) u127 127),Z1088,Z1088⟩,⟨(R u112 Z2061 112),Z7295,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3521⟩,⟨⟨(R u12 Z456 12),Z5403,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6835,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2347 u125 125),Z7516,(R Z2347 u125 125),(R Z2347 u125 125)⟩,(R Z4264 u96 96)⟩,⟨⟨Z679,(R Z5529 u120 120),Z679,Z679⟩,⟨(R u65 Z1701 65),Z6942,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2667,(R Z7698 u31 31),Z2667,Z2667⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4953 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R (R Z5758 u107 107) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1919,Z7196,Z1919,Z1919⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z325 71),(R Z5301 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),Z6731,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),(R Z7386 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3663⟩,⟨⟨(R u12 Z499 12),(R Z5433 u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1377,(R Z6855 u31 31),Z1377,Z1377⟩,⟨(R u128 (R u112 Z2499 112) 128),Z7577,(R u128 (R u112 Z2499 112) 128),(R u128 (R u112 Z2499 112) 128)⟩,(R Z4308 u124 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z5595 u96 96) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u98 Z1756 98),(R (R Z6992 u28 28) u31 31),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7735 u28 28) u31 31),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4571⟩⟩,⟨⟨⟨(R u84 Z179 84),Z5016,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5791 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1984 7),Z7242,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3357⟩,⟨⟨(R u7 Z341 7),(R Z5338 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,Z6758,Z1191,Z1191⟩,⟨Z2200,(R Z7449 u28 28),Z2200,Z2200⟩,Z3854⟩,⟨⟨(R u12 Z559 12),Z5458,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R Z6879 u116 116),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u121 Z2551 121),(R Z7604 u31 31),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4392⟩,⟨⟨(R Z782 u48 48),(R (R Z5641 u96 96) u124 124),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1791,Z7049,Z1791,Z1791⟩,⟨Z2831,(R Z7763 u28 28),Z2831,Z2831⟩,(R (R Z4620 u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4702 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z5686 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1838,(R (R Z7128 u28 28) u31 31),Z1838,Z1838⟩,⟨(R u57 Z2939 57),(R (R Z7794 u31 31) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z272,Z5198,Z272,Z272⟩,⟨Z1062,(R Z5829 u120 120),Z1062,Z1062⟩,⟨Z2030,(R Z7276 u116 116),Z2030,Z2030⟩,Z3449⟩,⟨⟨(R u65 Z421 65),(R Z5379 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R Z6808 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,Z7482,Z2310,Z2310⟩,Z4231⟩,⟨⟨Z649,(R Z5498 u127 127),Z649,Z649⟩,⟨(R Z1605 u127 127),Z6905,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2652,Z7672,Z2652,Z2652⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z4732 u124 124) u127 127),Z35,Z35⟩,⟨Z909,(R (R Z5723 u107 107) u124 124),Z909,Z909⟩,⟨Z1894,Z7160,Z1894,Z1894⟩,⟨(R u57 Z3020 57),(R Z7844 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5255 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5867 u120 120) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u112 Z2074 112),Z7314,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3546⟩,⟨⟨Z476,(R Z5409 u120 120),Z476,Z476⟩,⟨Z1341,(R Z6842 u28 28),Z1341,Z1341⟩,⟨(R Z2423 u48 48),(R Z7527 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,(R Z4278 u107 107)⟩,⟨⟨(R Z700 u110 110),(R Z5549 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1740 98),(R Z6957 u116 116),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2672,(R Z7704 u31 31),Z2672,Z2672⟩,(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4963 u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u84 Z997 84),(R Z5767 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z7204,Z1924,Z1924⟩,(R (R (R (R Z3233 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z329 71),(R (R Z5310 u120 120) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R Z6738 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z7417,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3690⟩,⟨⟨(R Z540 u76 76),(R (R Z5440 u96 96) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1386,Z6866,Z1386,Z1386⟩,⟨(R u57 Z2509 57),(R (R Z7588 u28 28) u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4324⟩,⟨⟨(R u71 Z742 71),(R Z5611 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1760 98),(R Z7003 u31 31),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2758,(R (R Z7740 u28 28) u31 31),Z2758,Z2758⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z5026 u107 107) u120 120),Z194,Z194⟩,⟨Z1025,(R Z5803 u107 107),Z1025,Z1025⟩,⟨(R u7 Z1992 7),(R Z7250 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3375⟩,⟨⟨(R u71 Z361 71),(R Z5346 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),(R Z6769 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u171 171),(R Z7455 u31 31),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z4060⟩,⟨⟨Z609,Z5467,Z609,Z609⟩,⟨Z1484,Z6885,Z1484,Z1484⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z7622,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,Z4408⟩,⟨⟨Z811,(R (R (R Z5650 u96 96) u120 120) u124 124),Z811,Z811⟩,⟨Z1803,(R Z7059 u31 31),Z1803,Z1803⟩,⟨Z2863,(R (R Z7768 u28 28) u116 116),Z2863,Z2863⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4707 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R Z5696 u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u98 Z1848 98),(R Z7134 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2946 57),Z7823,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z289,Z5212,Z289,Z289⟩,⟨Z1072,(R (R Z5836 u120 120) u127 127),Z1072,Z1072⟩,⟨(R Z2051 u48 48),(R Z7281 u116 116),(R Z2051 u48 48),(R Z2051 u48 48)⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R Z5386 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6817,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2332,(R Z7492 u31 31),Z2332,Z2332⟩,(R Z4243 u120 120)⟩,⟨⟨Z653,(R Z5504 u124 124),Z653,Z653⟩,⟨Z1659,Z6920,Z1659,Z1659⟩,⟨Z2658,(R Z7676 u116 116),Z2658,Z2658⟩,(R (R Z4459 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4940,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z5741 u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,(R Z7165 u116 116),Z1899,Z1899⟩,⟨(R u57 Z3030 57),Z7850,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5266 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R Z5872 u120 120) u124 124) u127 127),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u57 Z2089 57),Z7337,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3613⟩,⟨⟨Z486,(R (R Z5415 u120 120) u124 124),Z486,Z486⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6846 u28 28) u116 116),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u112 Z2485 112),Z7546,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4295⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5574 u120 120),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),(R Z6972 u28 28),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2680,Z7719,Z2680,Z2680⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4985 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5778 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R Z7218 u31 31),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,Z3319⟩,⟨⟨(R u71 Z333 71),(R Z5314 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),Z6743,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u98 Z2164 98),(R Z7435 u31 31),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3756⟩,⟨⟨(R Z545 u107 107),Z5444,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1391,Z6870,Z1391,Z1391⟩,⟨(R u121 Z2535 121),(R Z7593 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4359 u120 120)⟩,⟨⟨(R u71 Z749 71),(R (R Z5619 u96 96) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1764 98),Z7023,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z7752 u28 28) u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4610 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5034 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1032,(R (R Z5808 u107 107) u120 120),Z1032,Z1032⟩,⟨(R u7 Z1997 7),(R Z7254 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3384⟩,⟨⟨(R u71 Z365 71),Z5353,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R Z6783 u28 28),Z1235,Z1235⟩,⟨(R u12 Z2246 12),(R Z7460 u31 31),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z4084⟩,⟨⟨Z626,(R Z5472 u127 127),Z626,Z626⟩,⟨(R (R Z1495 u94 94) u125 125),Z6889,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u98 Z2596 98),Z7637,(R u98 Z2596 98),(R u98 Z2596 98)⟩,(R Z4415 u124 124)⟩,⟨⟨(R u65 Z840 65),(R Z5663 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),(R Z7073 u31 31),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2874 u120 120),(R (R Z7780 u31 31) u116 116),(R Z2874 u120 120),(R Z2874 u120 120)⟩,Z4674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4686 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5674 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z7097 u28 28),Z1825,Z1825⟩,⟨Z2885,(R (R Z7785 u31 31) u116 116),Z2885,Z2885⟩⟩,⟨⟨Z247,(R Z5048 u120 120),Z247,Z247⟩,⟨Z1049,(R (R Z5813 u107 107) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2016 71),(R Z7260 u31 31),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3425⟩,⟨⟨(R u71 Z370 71),(R Z5362 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z6789,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2257 12),(R Z7472 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,(R Z4115 u124 124)⟩,⟨⟨Z635,Z5482,Z635,Z635⟩,⟨Z1590,Z6895,Z1590,Z1590⟩,⟨Z2623,(R (R Z7650 u28 28) u116 116),Z2623,Z2623⟩,(R Z4430 u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4722 u120 120) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z5701 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u98 Z1857 98),(R Z7141 u31 31),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2957 121),Z7829,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z294,(R Z5233 u124 124),Z294,Z294⟩,⟨Z1077,(R Z5857 u120 120),Z1077,Z1077⟩,⟨(R Z2056 u48 48),Z7289,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3506⟩,⟨⟨Z446,(R Z5394 u120 120),Z446,Z446⟩,⟨Z1322,(R Z6830 u31 31),Z1322,Z1322⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7510 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z4251 u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5519 u96 96) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6936 u28 28),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2663 u116 116),(R Z7693 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4949 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z5755 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1909,Z7189,Z1909,Z1909⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z321 71),(R Z5290 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,(R Z6722 u31 31),Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R Z7358 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3649⟩,⟨⟨Z491,(R Z5428 u120 120),Z491,Z491⟩,⟨Z1373,(R Z6852 u31 31),Z1373,Z1373⟩,⟨(R u128 (R u112 Z2490 112) 128),(R Z7568 u28 28),(R u128 (R u112 Z2490 112) 128),(R u128 (R u112 Z2490 112) 128)⟩,(R Z4304 u120 120)⟩,⟨⟨(R u7 Z716 7),(R (R Z5584 u120 120) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1753 98),Z6986,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2735,(R Z7728 u116 116),Z2735,Z2735⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5010 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1013 84),(R (R Z5786 u120 120) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7232,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3352⟩,⟨⟨(R u7 Z338 7),(R Z5325 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1175 71),(R Z6754 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2194,(R (R Z7444 u28 28) u31 31),Z2194,Z2194⟩,Z3823⟩,⟨⟨(R u12 Z553 12),(R Z5452 u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1447,Z6875,Z1447,Z1447⟩,⟨(R u121 Z2547 121),(R Z7599 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4367 u127 127)⟩,⟨⟨(R u12 Z769 12),(R (R Z5629 u96 96) u120 120),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1787,(R Z7044 u31 31),Z1787,Z1787⟩,⟨Z2826,(R Z7758 u28 28),Z2826,Z2826⟩,(R (R Z4616 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4696,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z873,(R (R Z5678 u107 107) u124 124),Z873,Z873⟩,⟨Z1835,(R Z7119 u31 31),Z1835,Z1835⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7789 u31 31) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z269,(R (R Z5055 u120 120) u127 127),Z269,Z269⟩,⟨Z1056,(R Z5825 u120 120),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z7272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3443⟩,⟨⟨(R u1 Z398 1),Z5374,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R Z6797 u31 31),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7477 u116 116),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z4195⟩,⟨⟨Z644,Z5494,Z644,Z644⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z6899 u116 116),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2634 u179 179),(R (R Z7658 u31 31) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4727 u120 120) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R Z5705 u120 120) u124 124),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1871,(R Z7156 u116 116),Z1871,Z1871⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7835 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5249 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5862 u124 124) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u112 Z2067 112),(R Z7297 u28 28),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3522⟩,⟨⟨Z459,(R Z5405 u120 120),Z459,Z459⟩,⟨(R Z1338 u122 122),(R Z6837 u116 116),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2401,(R Z7520 u116 116),Z2401,Z2401⟩,Z4268⟩,⟨⟨Z680,(R Z5530 u124 124),Z680,Z680⟩,⟨(R u65 Z1703 65),(R Z6949 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R Z7699 u31 31),Z2668,Z2668⟩,Z4484⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4954,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z952 84),(R (R Z5759 u107 107) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1920,Z7198,Z1920,Z1920⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z326 71),(R Z5302 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z6733,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),Z7405,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3665⟩,⟨⟨(R u12 Z500 12),(R (R Z5434 u96 96) u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1379,Z6863,Z1379,Z1379⟩,⟨(R u128 (R u112 Z2500 112) 128),(R Z7578 u28 28),(R u128 (R u112 Z2500 112) 128),(R u128 (R u112 Z2500 112) 128)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z736 71),(R (R Z5596 u96 96) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1757 98),(R Z6995 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7736 u28 28) u31 31),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4578 u120 120)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5018 u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5794 u107 107) u124 124),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1986 7),Z7244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3359⟩,⟨⟨(R u7 Z342 7),(R Z5340 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1197,Z6759,Z1197,Z1197⟩,⟨Z2206,(R Z7450 u28 28),Z2206,Z2206⟩,Z3866⟩,⟨⟨(R u12 Z561 12),(R Z5462 u124 124),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z6881 u116 116),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2556,Z7618,Z2556,Z2556⟩,Z4400⟩,⟨⟨(R u112 Z788 112),(R (R Z5644 u96 96) u120 120),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1792,(R Z7051 u116 116),Z1792,Z1792⟩,⟨Z2836,(R (R Z7764 u28 28) u116 116),Z2836,Z2836⟩,Z4628⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4703 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z5693,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1839 u34 34) u164 164),(R Z7130 u28 28),(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨(R u57 Z2940 57),(R (R Z7796 u31 31) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z285,Z5200,Z285,Z285⟩,⟨Z1064,(R Z5830 u124 124),Z1064,Z1064⟩,⟨Z2033,Z7278,Z2033,Z2033⟩,Z3469⟩,⟨⟨(R u65 Z422 65),(R Z5380 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R Z6809 u31 31),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7484 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4236⟩,⟨⟨Z650,(R Z5500 u120 120),Z650,Z650⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z6906,(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2655,Z7673,Z2655,Z2655⟩,(R Z4452 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4922,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z910,(R Z5730 u124 124),Z910,Z910⟩,⟨Z1895,(R Z7161 u116 116),Z1895,Z1895⟩,⟨(R u57 Z3021 57),Z7845,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z5256 u124 124),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R (R Z5868 u124 124) u127 127),Z1103,Z1103⟩,⟨(R Z2079 u120 120),(R Z7322 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3547⟩,⟨⟨Z483,(R Z5410 u124 124),Z483,Z483⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),(R Z6843 u28 28),(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R u112 Z2429 112),(R Z7533 u31 31),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4284⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5557 u107 107) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1741 98),(R Z6961 u28 28),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2674,Z7712,Z2674,Z2674⟩,(R Z4505 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4964 u124 124),Z88,Z88⟩,⟨(R u84 Z998 84),Z5774,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,Z7209,Z1928,Z1928⟩,(R (R (R (R Z3234 u31 31) u61 61) u64 64) u191 191)⟩,⟨⟨(R u71 Z330 71),(R (R Z5311 u120 120) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R Z6739 u31 31),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7423,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3691⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5441 u96 96) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1388,(R Z6867 u116 116),Z1388,Z1388⟩,⟨(R u57 Z2512 57),(R Z7590 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4334 u107 107)⟩,⟨⟨(R u71 Z745 71),(R (R Z5614 u96 96) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1761 98),(R Z7005 u31 31),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2761,(R Z7748 u28 28),Z2761,Z2761⟩,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5027 u107 107) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,(R (R Z5804 u107 107) u120 120),Z1027,Z1027⟩,⟨(R u7 Z1993 7),(R Z7251 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3378⟩,⟨⟨(R u71 Z362 71),(R (R Z5349 u96 96) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1209 84),(R Z6770 u31 31),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,(R Z7456 u31 31),Z2242,Z2242⟩,Z4068⟩,⟨⟨Z620,Z5468,Z620,Z620⟩,⟨Z1485,Z6886,Z1485,Z1485⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7628 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4409 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5652 u96 96) u124 124) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z7062,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2864,(R Z7776 u31 31),Z2864,Z2864⟩,(R Z4640 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4712 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z895,(R Z5697 u127 127),Z895,Z895⟩,⟨Z1849,(R (R Z7135 u28 28) u116 116),Z1849,Z1849⟩,⟨(R u57 Z2947 57),Z7824,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z290,Z5214,Z290,Z290⟩,⟨Z1073,(R (R Z5837 u124 124) u127 127),Z1073,Z1073⟩,⟨(R Z2052 u48 48),Z7282,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3500⟩,⟨⟨(R u65 Z430 65),(R (R Z5387 u107 107) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6818,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2334,Z7495,Z2334,Z2334⟩,(R Z4244 u120 120)⟩,⟨⟨Z654,(R (R Z5506 u120 120) u124 124),Z654,Z654⟩,⟨(R u1 Z1672 1),(R Z6922 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2659,Z7677,Z2659,Z2659⟩,(R (R Z4460 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4942,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R Z5744 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1900,(R Z7172 u116 116),Z1900,Z1900⟩,⟨(R u57 Z3031 57),(R Z7851 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5268 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),Z6713,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),(R Z7344 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3642⟩,⟨⟨(R Z487 u76 76),(R (R Z5416 u120 120) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),(R Z6847 u28 28),(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R u128 (R u112 Z2486 112) 128),Z7552,(R u128 (R u112 Z2486 112) 128),(R u128 (R u112 Z2486 112) 128)⟩,Z4296⟩,⟨⟨Z705,(R Z5575 u124 124),Z705,Z705⟩,⟨(R u98 Z1749 98),(R Z6973 u31 31),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2683,Z7720,Z2683,Z2683⟩,Z4532⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4989 u96 96) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5780 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u98 Z1951 98),Z7221,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3321⟩,⟨⟨Z334,Z5315,Z334,Z334⟩,⟨(R u71 Z1169 71),Z6744,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z7438,Z2166,Z2166⟩,Z3757⟩,⟨⟨(R u12 Z547 12),(R Z5445 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1392,Z6871,Z1392,Z1392⟩,⟨(R u121 Z2538 121),(R Z7594 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4360 u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5622 u96 96) u107 107) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1765,Z7024,Z1765,Z1765⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7753 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4612 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5042,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1038,(R (R Z5809 u107 107) u124 124),Z1038,Z1038⟩,⟨(R u71 Z2007 71),(R (R Z7255 u28 28) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3385⟩,⟨⟨(R u71 Z366 71),(R Z5354 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z6784 u31 31),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,Z7468,Z2250,Z2250⟩,Z4100⟩,⟨⟨Z628,(R Z5475 u107 107),Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),Z6890,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7641 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4416 u124 124)⟩,⟨⟨(R u65 Z843 65),Z5666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z7076,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7781 u31 31),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z4676⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32854 ok32854)
